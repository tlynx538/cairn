-- Cairn schema (idempotent). PostgreSQL 15+ with pgvector.
-- public: API keys, text (append-only fact revisions, episodes) and the call log. kg: the graph. mon: numbers for monitoring.
CREATE EXTENSION IF NOT EXISTS vector;

-- Per-user API keys. Only a SHA-256 hash of the token is stored.
CREATE TABLE IF NOT EXISTS api_keys (
    id          bigserial PRIMARY KEY,
    user_name   text        NOT NULL,
    key_hash    text        NOT NULL UNIQUE,
    scopes      text[]      NOT NULL DEFAULT ARRAY['read','write'],
    created_at  timestamptz NOT NULL DEFAULT now(),
    revoked_at  timestamptz
);

-- Facts: append-only revisions. A change inserts a row whose supersedes_id points at the
-- previous head. The chain per (entity, key) is a linked list, ordered by recorded_at.
CREATE TABLE IF NOT EXISTS facts (
    id             bigserial PRIMARY KEY,
    entity         text        NOT NULL,              -- type:name, e.g. project:<slug>, person:<slug>, topic:<name>
    key            text        NOT NULL,              -- e.g. status, open_asks, contact, decision
    value          text        NOT NULL,              -- human-readable (markdown)
    data           jsonb,                             -- optional structured payload
    supersedes_id  bigint      REFERENCES facts(id),
    recorded_at    timestamptz NOT NULL DEFAULT now(),
    recorded_by    text        NOT NULL,              -- from the API key, never from the caller
    sources        jsonb       NOT NULL DEFAULT '[]'::jsonb,  -- [{kind, ref, note}]
    CONSTRAINT facts_one_successor UNIQUE (supersedes_id) -- no forks: a revision has at most one successor
);
-- Exactly one chain root per (entity, key).
CREATE UNIQUE INDEX IF NOT EXISTS facts_one_root ON facts (entity, key) WHERE supersedes_id IS NULL;
CREATE INDEX IF NOT EXISTS facts_entity_key ON facts (entity, key, recorded_at DESC);

-- Current heads = facts that nothing supersedes.
CREATE OR REPLACE VIEW fact_heads AS
SELECT f.* FROM facts f
WHERE NOT EXISTS (SELECT 1 FROM facts g WHERE g.supersedes_id = f.id);

-- Episodes: what an agent did in a task.
CREATE TABLE IF NOT EXISTS episodes (
    id           bigserial PRIMARY KEY,
    task         text        NOT NULL,
    summary      text        NOT NULL,
    entities     text[]      NOT NULL DEFAULT '{}',
    refs         jsonb       NOT NULL DEFAULT '[]'::jsonb,
    recorded_at  timestamptz NOT NULL DEFAULT now(),
    recorded_by  text        NOT NULL
);

-- Activity log for monitoring: one row per MCP tool call. No arguments or content are stored.
CREATE TABLE IF NOT EXISTS tool_calls (
    id           bigserial PRIMARY KEY,
    called_at    timestamptz NOT NULL DEFAULT now(),
    user_name    text        NOT NULL,
    tool         text        NOT NULL,
    duration_ms  integer     NOT NULL,
    ok           boolean     NOT NULL,
    error        text,
    result_chars integer
);
CREATE INDEX IF NOT EXISTS tool_calls_at ON tool_calls (called_at DESC);

-- Temporal knowledge graph (G), event history (L) and vector index (V). Text is stored once, in public.facts,
-- public.episodes and kg.document; everything else refers to it.
CREATE SCHEMA IF NOT EXISTS kg;

-- ---------- G: nodes, current facts, relationships ----------
-- Stable identity of anything that can be related. ref: entity 'project:atlas', fact 'project:atlas/deadline',
-- evidence 'email:<message-id>', document '<ref>', episode '<id>'.
CREATE TABLE IF NOT EXISTS kg.node (
    id    bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    kind  text NOT NULL CHECK (kind IN ('entity','fact','evidence','document','episode')),
    ref   text NOT NULL,
    UNIQUE (kind, ref)
);

-- L: one row per committed change set. id is gapless and prev_id links to the event before it.
CREATE TABLE IF NOT EXISTS kg.event (
    id           bigint PRIMARY KEY,
    prev_id      bigint UNIQUE REFERENCES kg.event(id),
    type         text        NOT NULL,
    task         text,
    idem_key     text UNIQUE,
    request_hash text,
    occurred_at  timestamptz,                            -- when it happened in the world, if known
    recorded_at  timestamptz NOT NULL DEFAULT clock_timestamp(),
    recorded_by  text        NOT NULL,
    CHECK (prev_id = id - 1 OR (id = 1 AND prev_id IS NULL))
);
CREATE INDEX IF NOT EXISTS event_task ON kg.event (task) WHERE task IS NOT NULL;
CREATE INDEX IF NOT EXISTS event_recorded ON kg.event (recorded_at);

-- HEAD: a pointer, never a snapshot. Writers lock this row, which orders events deterministically.
CREATE TABLE IF NOT EXISTS kg.head (
    one       boolean PRIMARY KEY DEFAULT true CHECK (one),
    event_id  bigint REFERENCES kg.event(id)
);
INSERT INTO kg.head VALUES (true, NULL) ON CONFLICT DO NOTHING;

-- Current truth: one row per fact identity, updated in place. History is in public.facts (text) and kg.change (state).
CREATE TABLE IF NOT EXISTS kg.fact (
    node_id     bigint PRIMARY KEY REFERENCES kg.node(id),
    entity_id   bigint NOT NULL REFERENCES kg.node(id),  -- BELONGS_TO
    key         text   NOT NULL,
    rev_id      bigint NOT NULL UNIQUE REFERENCES public.facts(id),
    type        text   NOT NULL DEFAULT 'note' CHECK (type IN ('note','attribute','action','blocker','hold','decision','conclusion')),
    truth       text   NOT NULL DEFAULT 'recorded' CHECK (truth IN ('recorded','needs_verification','contradicted')),
    invalid     text   CHECK (invalid IN ('retracted','expired','late')),
    state       text   CHECK (state IN ('open','done','cancelled')),
    waiting_on  text,                                    -- who must act next: any lower-case name, e.g. us | them | alice
    owner       text,
    topic       text,                                    -- what it is about: review, budget, access, ...
    due_on      date,
    rule        text   CHECK (rule IN ('all_closed','any_open')),
    occurred_at timestamptz,
    valid_from  timestamptz,
    valid_to    timestamptz,
    waiting     boolean CHECK (waiting),                 -- starts in the future; cleared by the event that puts it into effect
    verified_at timestamptz,                             -- last check against the outside world; recording is not verification
    verified_by text,
    event_id    bigint NOT NULL REFERENCES kg.event(id), -- last event that touched it: the concurrency token
    UNIQUE (entity_id, key),
    CHECK ((type IN ('action','blocker','hold')) = (state IS NOT NULL)),
    CHECK (rule IS NULL OR type = 'conclusion')
);
CREATE INDEX IF NOT EXISTS fact_open ON kg.fact (type, waiting_on, topic) WHERE state = 'open' AND invalid IS NULL;
CREATE INDEX IF NOT EXISTS fact_expiry ON kg.fact (valid_to) WHERE valid_to IS NOT NULL AND invalid IS NULL;
CREATE INDEX IF NOT EXISTS fact_start ON kg.fact (valid_from) WHERE waiting;

CREATE OR REPLACE VIEW kg.current AS
SELECT f.*, e.ref AS entity FROM kg.fact f JOIN kg.node e ON e.id = f.entity_id
WHERE f.invalid IS NULL AND (f.valid_from IS NULL OR f.valid_from <= now()) AND (f.valid_to IS NULL OR f.valid_to > now());

-- Relationship types. dependency = a change of dst puts src's validity in question.
CREATE TABLE IF NOT EXISTS kg.rel (
    name text PRIMARY KEY, dependency boolean NOT NULL, src_kinds text[] NOT NULL, dst_kinds text[] NOT NULL, meaning text NOT NULL
);
INSERT INTO kg.rel VALUES
 ('RELATED_TO',  false, '{entity,fact,evidence,document,episode}', '{entity,fact,evidence,document,episode}', 'context only; says nothing about truth'),
 ('DEPENDS_ON',  true,  '{fact}', '{fact}', 'src is only valid while dst holds'),
 ('BLOCKS',      false, '{fact}', '{fact,entity}', 'src (a blocker or open action) stops dst from progressing'),
 ('RESOLVES',    false, '{evidence,fact}', '{fact}', 'src is why dst was closed'),
 ('CONTRADICTS', false, '{fact}', '{fact}', 'src and dst cannot both be true; unresolved'),
 ('RESPONDS_TO', false, '{evidence}', '{evidence}', 'src answers dst (mail thread)'),
 ('APPLIES_TO',  false, '{fact,episode,document}', '{entity}', 'src also concerns dst')
ON CONFLICT (name) DO UPDATE SET dependency = EXCLUDED.dependency, src_kinds = EXCLUDED.src_kinds,
  dst_kinds = EXCLUDED.dst_kinds, meaning = EXCLUDED.meaning;

CREATE TABLE IF NOT EXISTS kg.edge (
    id         bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    src        bigint NOT NULL REFERENCES kg.node(id),
    rel        text   NOT NULL REFERENCES kg.rel(name),
    dst        bigint NOT NULL REFERENCES kg.node(id),
    note       text,
    opened_by  bigint NOT NULL REFERENCES kg.event(id),
    closed_by  bigint REFERENCES kg.event(id),           -- NULL = not withdrawn
    valid_from timestamptz, valid_to timestamptz,        -- when it holds in the world; NULL = no known bound
    waiting    boolean CHECK (waiting),                  -- as in kg.fact
    CHECK (src <> dst), CHECK (valid_to IS NULL OR valid_from IS NULL OR valid_to > valid_from)
);
CREATE UNIQUE INDEX IF NOT EXISTS edge_current ON kg.edge (src, rel, dst) WHERE closed_by IS NULL;
-- Who made the link: 'manual' (a person or agent, through link) or a server rule such as 'rule:idlink' (linking.py), which may
-- re-derive it when the fact's text changes. Never set by an operation.
ALTER TABLE kg.edge ADD COLUMN IF NOT EXISTS origin text NOT NULL DEFAULT 'manual';
CREATE INDEX IF NOT EXISTS edge_time ON kg.edge (valid_to) WHERE closed_by IS NULL AND (waiting OR valid_to IS NOT NULL);
CREATE INDEX IF NOT EXISTS edge_out ON kg.edge (src, rel, dst);
CREATE INDEX IF NOT EXISTS edge_in  ON kg.edge (dst, rel, src);

-- SUPPORTED_BY: evidence belongs to one revision, so old support stays with the old revision.
CREATE TABLE IF NOT EXISTS kg.support (
    rev_id      bigint NOT NULL REFERENCES public.facts(id),
    evidence_id bigint NOT NULL REFERENCES kg.node(id),
    event_id    bigint NOT NULL REFERENCES kg.event(id),
    PRIMARY KEY (rev_id, evidence_id)
);
CREATE INDEX IF NOT EXISTS support_evidence ON kg.support (evidence_id);

CREATE TABLE IF NOT EXISTS kg.document (
    node_id     bigint PRIMARY KEY REFERENCES kg.node(id),
    kind        text NOT NULL, entity text, title text, content text NOT NULL,
    sources     jsonb NOT NULL DEFAULT '[]', recorded_by text, created_at timestamptz NOT NULL DEFAULT now()
);

CREATE INDEX IF NOT EXISTS fact_entity ON kg.fact (entity_id);

-- Every relationship in one shape, including those that foreign keys already express (so they are stored once).
-- current = holds now. Traversal reads only this view, which keeps the physical layout replaceable.
CREATE OR REPLACE VIEW kg.link AS
SELECT src, rel, dst, closed_by IS NULL AND coalesce(valid_from, '-infinity') <= now() AND coalesce(valid_to, 'infinity') > now() AS current, note FROM kg.edge
UNION ALL
SELECT node_id, 'BELONGS_TO', entity_id, invalid IS NULL AND coalesce(valid_from, '-infinity') <= now() AND coalesce(valid_to, 'infinity') > now(), NULL FROM kg.fact
UNION ALL
SELECT f.node_id, 'SUPPORTED_BY', s.evidence_id, s.rev_id = f.rev_id AND f.invalid IS NULL AND coalesce(f.valid_from, '-infinity') <= now() AND coalesce(f.valid_to, 'infinity') > now(), NULL
FROM kg.support s JOIN public.facts r ON r.id = s.rev_id JOIN kg.node n ON n.kind = 'fact' AND n.ref = r.entity||'/'||r.key JOIN kg.fact f ON f.node_id = n.id;

-- What each event changed: references and field deltas only, never copies of fact text.
CREATE TABLE IF NOT EXISTS kg.change (
    event_id bigint NOT NULL REFERENCES kg.event(id),
    ord      int    NOT NULL,
    op       text   NOT NULL,
    node_id  bigint REFERENCES kg.node(id),
    edge_id  bigint REFERENCES kg.edge(id),
    delta    jsonb  NOT NULL DEFAULT '{}',               -- {"state": ["open","done"], "rev_id": [11, 12]}
    reason   text,
    PRIMARY KEY (event_id, ord)
);
CREATE INDEX IF NOT EXISTS change_node ON kg.change (node_id, event_id);

-- History is append-only, enforced by the database.
CREATE OR REPLACE FUNCTION kg.append_only() RETURNS trigger LANGUAGE plpgsql AS
$$ BEGIN RAISE EXCEPTION '% is append-only', TG_TABLE_NAME; END $$;
CREATE OR REPLACE TRIGGER append_only BEFORE UPDATE OR DELETE ON kg.event  FOR EACH ROW EXECUTE FUNCTION kg.append_only();
CREATE OR REPLACE TRIGGER append_only BEFORE UPDATE OR DELETE ON kg.change FOR EACH ROW EXECUTE FUNCTION kg.append_only();
CREATE OR REPLACE TRIGGER append_only BEFORE UPDATE OR DELETE ON public.facts FOR EACH ROW EXECUTE FUNCTION kg.append_only();

-- ---------- V: versioned, content-addressed vectors ----------
-- One row per exact embedding setup (model file, tokenizer, prefixes, limits, splitter). Vectors of different setups never mix.
CREATE TABLE IF NOT EXISTS kg.embed_config (
    id text PRIMARY KEY, spec jsonb NOT NULL, active boolean NOT NULL DEFAULT false, created_at timestamptz NOT NULL DEFAULT now()
);
CREATE UNIQUE INDEX IF NOT EXISTS embed_one_active ON kg.embed_config (active) WHERE active;
CREATE TABLE IF NOT EXISTS kg.vector (
    config_id text NOT NULL REFERENCES kg.embed_config(id), input_hash bytea NOT NULL, tokens int NOT NULL,
    v vector(384) NOT NULL, PRIMARY KEY (config_id, input_hash)
);
-- A searchable span of a fact revision, episode or document: offsets, not text. input_hash NULL = waiting for the
-- embedding service (the durable outbox); such a passage is still found by words, codes and filters.
CREATE TABLE IF NOT EXISTS kg.passage (
    id         bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    node_id    bigint NOT NULL REFERENCES kg.node(id),
    rev_id     bigint REFERENCES public.facts(id),
    ord        int NOT NULL, start_at int NOT NULL, end_at int NOT NULL,
    config_id  text REFERENCES kg.embed_config(id), input_hash bytea,
    tsv        tsvector NOT NULL,
    FOREIGN KEY (config_id, input_hash) REFERENCES kg.vector(config_id, input_hash),
    CHECK ((config_id IS NULL) = (input_hash IS NULL)),
    UNIQUE NULLS NOT DISTINCT (node_id, rev_id, config_id, ord)
);
CREATE INDEX IF NOT EXISTS passage_tsv ON kg.passage USING gin (tsv);
CREATE INDEX IF NOT EXISTS passage_rev ON kg.passage (rev_id);
CREATE INDEX IF NOT EXISTS passage_pending ON kg.passage (id) WHERE input_hash IS NULL;

-- ---------- source sync ----------
CREATE TABLE IF NOT EXISTS kg.sync_cursor (
    source text NOT NULL, user_name text NOT NULL, cursor jsonb NOT NULL, updated_at timestamptz NOT NULL DEFAULT now(),
    PRIMARY KEY (source, user_name)
);
CREATE TABLE IF NOT EXISTS kg.counter (name text PRIMARY KEY, n bigint NOT NULL DEFAULT 0);  -- monitoring only

-- ---------- monitoring: numbers only ----------
-- The monitoring role reads schema mon and nothing else: no entity names, keys, texts, message-ids, task names or error messages.
CREATE TABLE IF NOT EXISTS kg.metric (name text PRIMARY KEY, n double precision NOT NULL, at timestamptz NOT NULL DEFAULT now());  -- last result of slow checks, backup time
CREATE SCHEMA IF NOT EXISTS mon;
-- 'fact exists': assert used where revise was meant (the second pattern is the wording of version 0.1.0). Only 'conflict' is two writers meeting.
CREATE OR REPLACE VIEW mon.calls AS SELECT called_at, user_name, tool, duration_ms, ok, result_chars,
  CASE WHEN ok THEN NULL WHEN error LIKE '%conflict: % already exists, at version %' OR error LIKE '%conflict: head of % is %, not None%' THEN 'fact exists, use revise'
       WHEN error LIKE '%conflict:%' THEN 'conflict' WHEN error LIKE '%invalid:%' THEN 'invalid input' WHEN error LIKE '%scope%' THEN 'no permission' ELSE 'other' END AS error_type
  FROM public.tool_calls;
CREATE OR REPLACE VIEW mon.writes AS
  SELECT recorded_at AS at, recorded_by AS user_name, 'fact revision' AS what FROM public.facts
  UNION ALL SELECT recorded_at, recorded_by, 'episode' FROM public.episodes
  UNION ALL SELECT created_at, recorded_by, 'document' FROM kg.document
  UNION ALL SELECT e.recorded_at, e.recorded_by, 'state change' FROM kg.change x JOIN kg.event e ON e.id = x.event_id WHERE x.op = 'set'
  UNION ALL SELECT e.recorded_at, e.recorded_by, 'event' FROM kg.event e;
CREATE OR REPLACE VIEW mon.facts AS
  SELECT split_part(e.ref, ':', 1) AS entity_type, f.type, f.state, f.waiting_on IS NOT NULL AS waits_for_someone,
         CASE WHEN f.valid_to <= now() THEN 'expired' WHEN f.invalid IS NULL AND f.valid_from > now() THEN 'scheduled' ELSE f.invalid END AS invalid, f.truth, r.recorded_at, f.verified_at, f.due_on < current_date AND f.state = 'open' AS overdue, length(r.value) AS chars
  FROM kg.fact f JOIN kg.node e ON e.id = f.entity_id JOIN public.facts r ON r.id = f.rev_id;
CREATE OR REPLACE VIEW mon.documents AS SELECT kind, created_at, length(content) AS chars FROM kg.document;
CREATE OR REPLACE VIEW mon.relations AS SELECT rel, count(*) FILTER (WHERE current) AS current, count(*) AS total FROM kg.link GROUP BY rel;
CREATE OR REPLACE VIEW mon.embedding AS
  SELECT c.id AS setup, c.active, (SELECT count(*) FROM kg.vector v WHERE v.config_id = c.id) AS vectors, (SELECT count(*) FROM kg.passage p WHERE p.config_id = c.id) AS passages,
         (SELECT max(tokens) FROM kg.vector v WHERE v.config_id = c.id) AS longest_input_tokens, c.created_at FROM kg.embed_config c;
CREATE OR REPLACE VIEW mon.sync AS SELECT source, user_name, updated_at FROM kg.sync_cursor;
CREATE OR REPLACE VIEW mon.keys AS SELECT user_name, scopes, created_at, revoked_at FROM public.api_keys;
CREATE OR REPLACE VIEW mon.metric AS
  SELECT name, n, at FROM kg.metric UNION ALL SELECT 'count.' || name, n, now() FROM kg.counter
  UNION ALL SELECT 'head', event_id, now() FROM kg.head
  UNION ALL SELECT 'passages_waiting_for_index', count(*), now() FROM kg.passage WHERE input_hash IS NULL;

-- ---------- usage: what reads returned (telemetry for evaluation and later offline learning) ----------
-- Kept apart from knowledge (kg) and from monitoring (mon, which the monitor role reads; it gets no grant here). Never an input to a
-- commit. No fact text and no question text: facts are referenced by revision and fact node. Rows expire after CAIRN_USAGE_RETENTION_DAYS.
-- observation_source: who produced it. Only 'agent' and 'human' count as genuine; NULL is unclassified. A label, not a proof.
CREATE SCHEMA IF NOT EXISTS usage;
CREATE TABLE IF NOT EXISTS usage.retrieval (
    id              uuid PRIMARY KEY,
    at              timestamptz NOT NULL,                -- when the read started, taken by the caller, not insertion time
    user_name       text NOT NULL,
    tool            text NOT NULL,
    query_id        uuid,                                -- find_facts paging: the first page's id, verified to be the same user's
    historical      boolean NOT NULL,                    -- valid_at, include_history, message-id search, or a non-current row returned
    intent          text,
    scope_requested text[],
    scope_routed    text,                                -- search: entity named in the question, a preference only
    scope_resolved  text[],                              -- entities represented in the reply
    config_version  text NOT NULL,
    embed_config    text,
    vectors_used    boolean,
    weights_version text,
    as_of_event     bigint,                              -- the knowledge snapshot read, when the tool knows it
    budget          int,
    reply_chars     int,
    latency_ms      int NOT NULL,
    ok              boolean NOT NULL,
    error           text,
    observation_source text CHECK (observation_source IN ('agent', 'human', 'generated_test', 'synthetic_benchmark'))
);
CREATE INDEX IF NOT EXISTS retrieval_at ON usage.retrieval (at);
CREATE TABLE IF NOT EXISTS usage.retrieval_fact (    -- one row per revision returned; a historical search can return two revisions of a fact
    retrieval_id uuid NOT NULL REFERENCES usage.retrieval(id) ON DELETE CASCADE,
    rev_id       bigint NOT NULL,
    fact_id      bigint,                                 -- kg.node of entity/key
    rank         int NOT NULL,
    current      boolean,                                -- current, valid and unretracted when read; NULL if unknown
    mandatory    boolean NOT NULL DEFAULT false,
    PRIMARY KEY (retrieval_id, rev_id)
);
CREATE TABLE IF NOT EXISTS usage.retrieval_task (    -- "this read preceded this task" (commit_task retrieval_ids); never "was needed"
    retrieval_id uuid NOT NULL REFERENCES usage.retrieval(id) ON DELETE CASCADE,
    event_id     bigint NOT NULL,
    at           timestamptz NOT NULL DEFAULT now(),
    PRIMARY KEY (retrieval_id, event_id)
);
CREATE TABLE IF NOT EXISTS usage.retrieval_feedback (  -- explicit feedback only; returned but unused is never recorded as negative
    retrieval_id uuid NOT NULL REFERENCES usage.retrieval(id) ON DELETE CASCADE,
    rev_id       bigint,
    fact_id      bigint,
    kind         text NOT NULL CHECK (kind IN ('needed', 'fetched_after', 'corrected_needed', 'corrected_irrelevant')),
    user_name    text NOT NULL,
    via          text NOT NULL CHECK (via IN ('tool', 'review')),  -- tool: what an agent (or its key) reported; review: a person's correction
    event_id     bigint,                                 -- the task that reported it (commit_task cited)
    at           timestamptz NOT NULL DEFAULT now(),
    later_rev_id bigint,                                 -- fetched_after: the revision the later read returned (rev_id: the one left out)
    observation_source text CHECK (observation_source IN ('agent', 'human', 'generated_test', 'synthetic_benchmark'))
);
CREATE UNIQUE INDEX IF NOT EXISTS retrieval_feedback_once ON usage.retrieval_feedback (retrieval_id, rev_id, kind, via, coalesce(event_id, -1));
-- Candidates a brief left out (optional, or finished and only counted): internal only, never returned to agents. Kept apart from
-- retrieval_fact so showings and needed-from-citation stay about what was returned.
CREATE TABLE IF NOT EXISTS usage.retrieval_omitted (
    retrieval_id uuid NOT NULL REFERENCES usage.retrieval(id) ON DELETE CASCADE,
    fact_id      bigint NOT NULL,                        -- kg.node of the fact
    rev_id       bigint NOT NULL,                        -- the revision it had in the read's snapshot
    PRIMARY KEY (retrieval_id, fact_id)
);
-- Learned weights (learn.py): computed offline from the tables above, published as numbered versions, used only through the one-row
-- pointer below. Nothing sets the pointer automatically: activation is a person's decision (cairn-admin learn activate).
-- Versions are never changed or deleted, so a rollback is one pointer change. A version from synthetic observations can never be active.
CREATE TABLE IF NOT EXISTS usage.weights (
    version    int PRIMARY KEY CHECK (version > 0),
    created_at timestamptz NOT NULL DEFAULT now(),
    created_by text NOT NULL,
    synthetic  boolean NOT NULL,                         -- computed from test or benchmark observations: kept, never activated
    params     jsonb NOT NULL,                           -- prior, cap, window, the observations' time range
    counts     jsonb NOT NULL,                           -- [[type, topic, intent, n, u, nI, uI], ...]
    weights    jsonb NOT NULL,                           -- [[type, topic, intent, [num, den]], ...]
    provenance jsonb,                                    -- what it was computed from (learn.provenance)
    benchmark_ref text                                   -- the benchmark result a person reviewed before activating it
);
CREATE TABLE IF NOT EXISTS usage.weights_active (
    one        boolean PRIMARY KEY DEFAULT true CHECK (one),
    version    int REFERENCES usage.weights(version),   -- NULL: learning off (L = 0)
    revision   bigint NOT NULL DEFAULT 0,                -- compare-and-set: every change names the revision it saw
    changed_at timestamptz, changed_by text
);
INSERT INTO usage.weights_active (one) VALUES (true) ON CONFLICT DO NOTHING;
