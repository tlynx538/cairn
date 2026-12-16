# Cairn: mathematical and technical foundations

An incrementally maintained temporal knowledge graph for agentic retrieval.

This report formalizes the data model, update semantics, retrieval algorithms and computational costs of the implemented system. All worked examples are fictional. For a shorter description, see [design.md](design.md).

## Abstract

Cairn is a shared memory service for AI assistants. It combines a typed relational graph, an incrementally maintained current-state projection, an append-only event sequence and a versioned vector index within PostgreSQL. The current-state projection decouples everyday reads from historical reconstruction; temporal validity and three-valued dependency evaluation prevent certain classes of stale or unsupported conclusions. Hybrid retrieval combines exact cosine distance, lexical relevance and identifier evidence using weighted reciprocal rank fusion. Deterministic filters answer questions that need a complete list. The engine gives no meaning to entity types, keys, topics or parties: each installation defines them in its own vocabulary.

**Keywords:** temporal knowledge graph, event sourcing, incremental view maintenance, three-valued logic, structural sharing, information retrieval, reciprocal rank fusion, vector embeddings, MCP.

## 1. Introduction

The central problem is not merely finding similar text. An agent must identify which obligations are currently applicable, what evidence supports them, whether an earlier conclusion still holds and what changed since another agent last read the state.

A common design stores notes as text and retrieves the most similar ones. Its weakness is that several independent assertions occupy one note. Updating one assertion requires rewriting unrelated text; relationships and task-wide atomicity are absent. Semantic ranking can discover relevant notes but cannot reliably enumerate everything that satisfies a condition.

The engineering questions are:

1. Can a current-state projection preserve unrelated facts while retaining an auditable history?
2. Can explicit, temporally valid dependencies maintain conclusions incrementally without mistaking unknown evidence for false or satisfied evidence?
3. Can deterministic queries and hybrid semantic discovery coexist without confusing relevance with truth?
4. Can this reduce agent calls and context consumption while preserving transactional integrity and recoverability?

Cairn answers these questions using native PostgreSQL structures rather than a separate graph database. Apache AGE was evaluated and rejected for the restore and concurrency failures documented in [ADR 0001](adr/0001-relational-graph-not-apache-age.md).

## 2. Background and design principles

The design combines four established ideas: adjacency-list graph representation, event sourcing, materialized current-state projection and information retrieval. It also borrows the principle of structural sharing: unchanged facts and passages refer to existing canonical text or vectors rather than replicating the accumulated history. It is not a persistent tree implementation, a formal ontology reasoner or a guarantee of real-world truth.

> [!IMPORTANT]
> The distinction between recorded knowledge and verified knowledge is fundamental. An absent reply in the store is not evidence that no reply exists. Mailboxes, files, ticket systems and code repositories remain authoritative for their respective domains. Cairn stores knowledge and references to evidence; an agent must reconcile external changes.

## 3. Formal data model

### 3.1 Hybrid representation

Represent the system at committed event $n$ as

```math
\mathcal{K}_n = \left( G_n,\; L_n,\; V_n \right)
```

Here $G_n$ is the relational graph and maintained current state, $L_n$ is ordered event history plus immutable text revisions, and $V_n$ is the derived retrieval index. The semantic index can lag behind committed knowledge when inference is unavailable.

```mermaid
flowchart TD
    A["Agent / MCP"] --> R["Read tools"]
    A --> W["commit_task"]
    W --> H["kg.head"]
    H --> E["kg.event"]
    E --> P["Previous event"]
    E --> D["kg.change"]
    W --> F["kg.fact: maintained state"]
    F --> T["public.facts: immutable text"]
    F --> N["kg.node / kg.edge"]
    T --> S["kg.support: evidence"]
    T --> I["kg.passage: offsets"]
    I --> V["kg.vector"]
    R --> F
    R --> N
    R --> I
    R --> E
```

| Physical structure | Function |
| --- | --- |
| `public.facts` | Immutable text, JSON data, sources and `supersedes_id` |
| `kg.node` | Stable identity of entity, fact, evidence, document or episode |
| `kg.fact` | Maintained row per fact identity: revision pointer, state, truth, validity and version |
| `kg.current` | View of applicable fact rows |
| `kg.edge` / `kg.rel` | Typed directed adjacency and relationship definitions |
| `kg.support` | Evidence linked to a specific revision |
| `kg.event` / `kg.change` / `kg.head` | Ordered change sets, field deltas and latest event pointer |
| `public.episodes` / `kg.document` | Task summaries and long-form material |
| `kg.embed_config` / `kg.vector` / `kg.passage` | Embedding setup, reusable vector and text span reference |
| `kg.sync_cursor` | Progress of each user's source scans |

### 3.2 Identity and revision chains

A fact has stable identity $f=(e,k)$, where $e$ is an entity reference and $k$ is a fact key. Independent requests use different keys. A typed fact represents one statement; the implementation limits typed text to 600 characters, while long reports belong in documents and free text can be kept as a note.

Let the text revision sequence for a fact be

```math
R_f = \left( r_{f,1},\; r_{f,2},\; \ldots,\; r_{f,m} \right)
```

Each noninitial revision points to its predecessor through `supersedes_id`. The stored current row points directly to the latest revision. Unique keys and foreign keys constrain identity; append-only triggers refuse UPDATE and DELETE on `public.facts`, `kg.event` and `kg.change`. Episodes, documents and edges have no such trigger; an edge row is updated once when it is closed.

### 3.3 The graph

Define the directed labelled multigraph

```math
G = (N, E, \lambda), \qquad \lambda : E \to N \times \mathcal{R} \times N
```

Edges have their own identity, because the same relationship can be closed and opened again later. At most one unclosed edge exists per (source, type, target).

The relationship vocabulary includes `BELONGS_TO`, `SUPPORTED_BY`, `DEPENDS_ON`, BLOCKS, RESOLVES, CONTRADICTS, `RESPONDS_TO`, `APPLIES_TO` and `RELATED_TO`. `BELONGS_TO` and `SUPPORTED_BY` are represented through foreign keys/support rows and exposed through the unified link view. Explicit edges are indexed in both directions. Only `DEPENDS_ON` triggers automatic propagation. Opening a CONTRADICTS edge marks the two facts it joins as contradicted, and their dependents are then reached through `DEPENDS_ON`; BLOCKS records a fact about the work and enforces nothing.

### 3.4 HEAD and the maintained state

The following are distinct identifiers:

- Global HEAD: `kg.head.event_id`, the most recent committed event.
- Text revision head: `kg.fact.rev_id`, the latest text of one fact.
- Fact version: `kg.fact.event_id`, the last event that changed its maintained fields.

Let $L_n=(E_1,\ldots,E_n)$ with $\mathrm{prev}(E_i)=i-1$ for $i>1$. Then $\mathrm{HEAD}=n$. HEAD stores an event pointer, not a snapshot of all knowledge.

Define the maintained map $M_n:f\mapsto(r_f,m_f)$, where $r_f$ is a revision reference and $m_f$ is mutable metadata. For affected identities $U_n$,

```math
M_{n+1}(f) =
\begin{cases}
\mathrm{apply}\left( M_n(f),\, \Delta_f \right), & f \in U_n \\[4pt]
M_n(f), & f \notin U_n
\end{cases}
```

$U_n$ includes both explicit updates and affected dependents. A metadata-only update can retain the same revision pointer and vector. A text change creates a new immutable revision. Independent facts remain untouched.

```mermaid
flowchart LR
    H[HEAD] --> E3[Event 3]
    E3 --> E2[Event 2]
    E2 --> E1[Event 1]
    subgraph Current rows
      A[Budget done]
      B[Access open]
      C[Review open]
    end
    A --> R1[Budget text]
    B --> R2[Access text]
    C --> R3[Review text]
    R2 --> R0[Older access text]
    E3 -. state delta .-> A
```

### 3.5 Storage complexity and structural sharing

If one statement of length $b$ is added at each of $n$ operations and each operation copies the entire growing note, the illustrative accumulated text cost is

```math
S_{\mathrm{copy}} = b \sum_{i=1}^{n} i = \frac{b\,n(n+1)}{2} = \Theta\left( b\,n^2 \right)
```

With independent statements stored once and bounded event metadata of size $c$,

```math
S_{\mathrm{incremental}} = nb + nc = \Theta\left( n(b+c) \right)
```

Cairn still stores a complete new text when an individual fact is revised. More generally storage grows with total retained text bytes, nodes, edges, deltas, passage references and distinct vectors. For $N_v$ distinct float32 vectors of dimension $d$, raw vector coordinates require $4N_vd$ bytes, excluding PostgreSQL overhead and indexes.

> [!NOTE]
> The $\Theta(bn^2)$ copying cost is a worst case for cumulative notes, not an empirical claim about every workload.

## 4. Temporal semantics and truth maintenance

### 4.1 Applicability

Let a fact's effective interval be $[a_f,b_f)$, interpreting missing bounds as infinities:

```math
\mathrm{current}(f,t) =
\begin{cases}
1, & \mathrm{invalid}(f) = \varnothing \;\text{ and }\; a_f \le t < b_f \\[4pt]
0, & \text{otherwise}
\end{cases}
```

The applicable state is

```math
T_n(t) = \left\{\, \left( f, M_n(f) \right) \;\middle|\; \mathrm{current}(f,t) = 1 \,\right\}
```

Explicit edges also require `closed_by` to be null. For revision support, the current link additionally depends on whether that revision is the fact's current revision.

The implementation distinguishes `occurred_at`, `recorded_at`, `valid_from`, `valid_to` and `verified_at`. A late observation (`occurred_at` earlier than that of the stored fact, both known) is kept as a separate closed fact with its own key and does not replace the newer one. Current applicability does not mean independent verification: the truth label may be recorded, `needs_verification` or contradicted. A recorded fact may have no `verified_at` timestamp.

Future-dated facts and edges are tracked for activation. `settle()` checks due transitions before `get_state`, `find_facts`, context, search and every write; housekeeping also checks every 30 seconds. Activation/expiry events trigger incremental recomputation even without a new agent task. This is scheduled/on-access processing, not continuous inference.

### 4.2 Dependency closure

`DEPENDS_ON` is directed from dependent to prerequisite. Given initially changed nodes $D$ and currently effective dependency edges $E_t$, the conceptual affected closure is

```math
\begin{aligned}
A_0 &= D \\
A_{j+1} &= A_j \cup \left\{\, x \;\middle|\; \exists\, y \in A_j : \left( x,\ \text{DEPENDS-ON},\ y \right) \in E_t \,\right\}
\end{aligned}
```

This closure is an upper bound on what changes. Propagation follows incoming dependency edges but stops at a fact that does not change: a rule whose result stays the same, or a fact already flagged or restated in the same task. Rule conclusions are recomputed; any other dependent is flagged `needs_verification`. Good news alone, such as an input being verified, recomputes rules but does not flag what people wrote.

The implementation rejects dependency cycles, counting links that have not started yet. A task that could affect more than 2,000 facts or 50 levels fails atomically; events caused only by the passing of time are exempt, since time cannot be refused. Explicit dependencies are necessary; the system cannot infer every relationship concealed in free text.

### 4.3 Three-valued evaluation

For each currently effective dependency edge, classify the prerequisite as open ($O$), closed ($C$), or unknown ($U$). The rule considers a prerequisite trustworthy when it is applicable, not invalid, has recorded truth and has an action state. This is the implementation's predicate, not a guarantee of independent verification. Done and cancelled both count as closed.

A retracted or expired prerequisite behind a live dependency is unknown; a deliberately unlinked or temporally inactive dependency is absent from the input set. Let $o,c,u$ be the counts and $m=o+c+u$. The rules are stored as `any_open` and `all_closed`:

```math
\mathrm{anyOpen}(o,c,u) =
\begin{cases}
\text{true}, & o > 0 \\[4pt]
\text{unknown}, & o = 0 \;\text{ and }\; (u > 0 \;\text{ or }\; m = 0) \\[4pt]
\text{false}, & \text{otherwise}
\end{cases}
```

```math
\mathrm{allClosed}(o,c,u) =
\begin{cases}
\text{false}, & o > 0 \\[4pt]
\text{unknown}, & o = 0 \;\text{ and }\; (u > 0 \;\text{ or }\; m = 0) \\[4pt]
\text{true}, & \text{otherwise}
\end{cases}
```

| Inputs | `any_open` | `all_closed` |
| --- | --- | --- |
| Open, closed | True | False |
| Open, unknown | True | False |
| Closed, closed | False | True |
| Closed, unknown | Unknown | Unknown |
| No inputs | Unknown | Unknown |

Unknown is represented by JSON null in the result and normally `needs_verification` in the truth field; an existing contradiction retains its contradicted label. A derived true result does not replace human approval.

> [!IMPORTANT]
> Empty inputs intentionally do not produce vacuous truth.

## 5. Transactional implementation

### 5.1 Atomic task commit

A `commit_task` request contains 1–500 operations. The graph implementation performs the following:

1. Check idempotency and settle due temporal transitions.
2. Prepare embeddings before acquiring the writer lock where possible.
3. Lock the singleton HEAD row with SELECT FOR UPDATE and recheck idempotency.
4. Insert the next event and validate the expected versions of affected facts.
5. Apply operations, propagate dependencies, record ordered field deltas and store passages.
6. Advance HEAD and commit. A failed transaction leaves no partial task changes.

Formally, for accepted operation set $\Delta$,

```math
\begin{aligned}
M_{n+1} &= \mathrm{apply}\left( M_n, \Delta \right) \\
L_{n+1} &= L_n \,\Vert\, E_{n+1}
\end{aligned}
```

The maintained graph, event and associated passage records commit together. Embeddings can be populated later via a durable pending queue. A preceding settlement event or auxiliary metrics may occur separately even if the requested task fails.

### 5.2 Optimistic concurrency and idempotency

If an agent reads version $v$ and another agent changes that fact before its write, the stale write is rejected when

```math
v_{\mathrm{expected}} \neq v_{\mathrm{stored}}
```

The whole task is rejected, not only the stale operation. The event-based version detects state-only changes, unlike the `expected_head` argument of `record`, which checks the text revision. Global HEAD serialization establishes a total order but introduces writer contention under sustained concurrent writes.

> [!WARNING]
> The agent must reread and reconcile rather than blindly retry.

An idempotency key maps to an event and SHA-256 hash of the serialized request (including actor, task, type, operations and `occurred_at`). Repeating the same request/key returns the recorded event rather than appending a duplicate; different content with that key conflicts.

### 5.3 Historical reconstruction

For ordered event deltas $\Delta_1,\ldots,\Delta_j$,

```math
M_j = \mathrm{fold}\left( \mathrm{apply},\; M_0,\; \Delta_1, \ldots, \Delta_j \right)
```

`state_at` replays tracked fact deltas in event/ordinal order, resolves revision pointers and applies validity at the requested time. It reconstructs recorded fact state, not perfect hindsight about the external world or a complete historical graph snapshot. history follows the per-fact revision chain; events exposes change sets; `task_outcome` supplies before/after text for task changes.

The consistency checker compares maintained tracked fields with replay:

```math
M_n^{\mathrm{maintained}} = M_n^{\mathrm{replayed}}
```

It also checks HEAD, event gaps, revision heads and indexing backlog. The check runs hourly and its counts are exposed for monitoring. These are operational invariants, not a formal proof of every execution path.

## 6. Information retrieval methodology

### 6.1 Embedding model and passage representation

The default model is IBM granite-embedding-107m-multilingual, pinned in `embedder/app.py`. The implementation uses ONNX Runtime CPU inference, CLS pooling, normalized 384-dimensional vectors and a maximum of 512 tokens.

For tokenized input $x$ and encoder hidden states $H_\theta(x)$,

```math
z = H_\theta(x)_{0,:}\,, \qquad v = \frac{z}{\lVert z \rVert_2} \in \mathbb{R}^{384}
```

Each fact passage includes an entity/key header; episodes use a task header and documents a title. Granite's configured query and passage prefixes are empty. Other models may use different prefixes or pooling.

The splitter emits contiguous character spans covering the canonical text, preferring paragraph, line, sentence or word boundaries:

```math
0 = a_1 < b_1 = a_2 < b_2 = \cdots < b_p = m
```

For nonempty text of length $m$, accepted passages satisfy the tokenizer budget

```math
\left| \mathrm{tokens}\left( \mathrm{prefix} + h + s[a_i : b_i] \right) \right| \le 512
```

Empty text uses a zero-length span. No fixed overlap is used. Oversized passages are rejected by the embedding endpoint; oversized queries can be truncated by that endpoint with a cut flag (not exposed by MCP search). The agent should use focused queries.

Passages reference canonical text offsets. Vector reuse is keyed by

```math
\left( \mathrm{config},\; \mathrm{SHA256}\left( h + s[a_i : b_i] \right) \right)
```

The configuration fingerprint includes model/tokenizer hashes, revision, pooling, prefixes, normalization, maximum tokens and splitter. Different setups are isolated; a new index is built beside the existing one and explicitly activated. Exact repeated inputs can reuse vectors; merely similar inputs cannot. Pending passages retain lexical searchability when the embedding service is unavailable.

### 6.2 Exact cosine distance

For query $q$ and passage vector $v$, pgvector's cosine distance is

```math
d_{\cos}(q,v) = 1 - \frac{q^{\top} v}{\lVert q \rVert_2 \, \lVert v \rVert_2}
```

For normalized vectors, this reduces to $1-q^\top v$. Semantic ranking uses exact comparison rather than an approximate HNSW index. For a text owner (fact revision, document or episode), the best passage determines its semantic distance:

```math
d(o,q) = \min_{p \in P(o)} d_{\cos}(q, v_p)
```

Eligibility is restricted by setup, current/history selection, entity, kind and date. Documents of kind archive are excluded unless history or that kind is requested. Entity filters are exact unless the supplied namespace ends with a colon. Episodes can match any of their associated entities.

### 6.3 Lexical and identifier evidence

The lexical arm uses PostgreSQL's simple text-search configuration, OR-combined query terms (longer than two characters, without common stop words) and `ts_rank`. The best matching passage represents each owner. The code arm extracts identifiers that mix letters and digits and uses case-insensitive bounded matches against titles/passage text, ranked by how many of the query's distinct codes were found and by current status. Message-ID matching uses normalized revision-level evidence, so it finds facts, not episodes or documents. A recognized message ID enables history to locate earlier revisions.

### 6.4 Weighted reciprocal rank fusion

Let $r_v,r_t$ be row-number ranks for semantic and lexical matches, and $r_c$ the code arm's SQL rank (ties can share rank). Each of these arms contributes from its candidate pool of 50 rows. Message matches receive rank 1. With $I_j$ indicating inclusion, the default score is

```math
S(o) = \frac{I_v}{60 + r_v} + \frac{I_t}{60 + r_t} + \frac{2\,I_c}{60 + r_c} + \frac{4\,I_m}{61}
```

Absent terms are omitted. This combines ranks without treating incomparable raw scores as calibrated probabilities. An owner ranked second semantically and fifth lexically scores $1/62+1/65\approx0.03151$; a first-place code-only match scores $2/61\approx0.03279$. A message match contributes approximately 0.06557 before other arms.

Scores aggregate by owner, avoiding long documents occupying many ranks. The output contains a snippet from the strongest contributing passage, matched arms and source metadata, ordered by score, recency and ID.

> [!NOTE]
> Scores indicate retrieval relevance, not truth confidence.

### 6.5 Named-entity routing

If one entity is unambiguously named in the query, the service performs a scoped search, reduces local lexical weight to 0.5, and removes recognized name words from the local query when meaningful words remain. Scoped results precede nonduplicate global matches. The two lists are scored separately, so scores are not comparable across that boundary, and a routed query costs a second embedding and a second search. Explicit entity scope or recognized message IDs bypass automatic routing.

```mermaid
flowchart TD
    Q[Search query] --> F[Eligible passages]
    F --> V[Exact cosine distance]
    F --> T[Lexical ranking]
    F --> C[Code matching]
    F --> M[Message-ID evidence]
    V --> R[Weighted rank fusion]
    T --> R
    C --> R
    M --> R
    R --> O[Group by owner and choose snippet]
    O --> N[Named-entity routing when applicable]
    N --> A[Ranked response]
```

> [!IMPORTANT]
> Semantic search is not exhaustive, despite exact vector comparison. Its result is ranked evidence for agent interpretation.

## 7. Deterministic queries and contextual traversal

### 7.1 Predicate-based retrieval

For "Which projects are waiting for others to grant access?", the required set is as follows; every condition must hold, and the stored name is `waiting_on`. The values `them` and `access` come from the vocabulary:

```math
R(n,t) = \left\{\, f \in T_n(t) \;\middle|\;
\begin{aligned}
\mathrm{type}(f) &= \text{action} \\
\mathrm{state}(f) &= \text{open} \\
\mathrm{waitingOn}(f) &= \text{them} \\
\mathrm{topic}(f) &= \text{access}
\end{aligned}
\,\right\}
```

The distinct project projection is $\pi_e(R)$ restricted to project identities. Its cardinality is $|\pi_e(R)|$. `find_facts` applies bound SQL predicates and can group results by entity. The agent must interpret truth labels, include `entity_prefix="project:"` when appropriate, and mention entities with unstructured notes.

Each page uses repeatable-read isolation for rows, total and HEAD. Keyset pagination orders by entity/key, or entity alone for grouped results. Paging is not one transaction across several requests.

> [!WARNING]
> If HEAD changes between pages, restart is returned; the agent discards all earlier pages and begins again.

`valid_at` filters retained latest rows by their validity interval (including scheduled/expired rows); it does not replay superseded revisions. Use `state_at` for recorded historical reconstruction.

### 7.2 Graph context

For a starting node $s$, define a bounded neighbourhood conceptually by

```math
\begin{aligned}
B_0 &= \{ s \} \\
B_{i+1} &= B_i \cup \left\{\, v \;\middle|\; \exists\, u \in B_i : u \leftrightarrow v \,\right\}
\end{aligned}
```

context performs a recursive SQL traversal in both directions over selected eligible relationships, deduplicates nodes, returns nearest depth, does not expand intermediate nodes with more than 40 links, caps depth at five, and applies node/text budgets. Omitted nodes, unexpanded hubs and truncated text are reported. This is a bounded explanation neighbourhood, not necessarily the complete connected component.

## 8. Agent interaction protocol

Cairn exposes authenticated MCP tools. The conversational agent chooses the read or write operation; the service does not run an independent LLM planner for each request.

| Agent intent | MCP operation | Mechanism |
| --- | --- | --- |
| Current knowledge for one project | `get_state(entity)` | Exact entity/current revision join |
| Complete list or count | `find_facts` | SQL predicates and grouping |
| Why is something blocked? | context | Typed dependency/evidence neighbourhood |
| Find a code or message | search / context | Hybrid ranking / direct evidence traversal |
| What changed? | history / events / `state_at` / `task_outcome` | Revision chains and event replay |
| Process a new external observation | `check_sources` / `get_state` / `commit_task` | Deduplication, versions, atomic changes |

### 8.1 Worked example

At fictional HEAD 40, a project has independent requests for budget, access and review. Event 40 added the review request and the conclusion below:

| Fact | Revision | Version | State |
| --- | ---: | ---: | --- |
| ask.budget | 101 | 36 | open |
| ask.access | 102 | 38 | open |
| ask.review | 103 | 40 | open |

A conclusion can-start uses `all_closed` over all three, hence false. The budget approval arrives. The agent reads the original source, checks whether the source is already known, retrieves the current version and submits this task:

```json
{
  "task": "Process budget approval",
  "idempotency_key": "budget-approval-001",
  "ops": [
    {
      "op": "set",
      "fact": "project:sample/ask.budget",
      "expected_version": 36,
      "state": "done",
      "sources": [{"kind": "file", "ref": "budget-approval.pdf"}]
    },
    {
      "op": "episode",
      "task": "Process budget approval",
      "summary": "Budget approved; access and review remain open.",
      "entities": ["project:sample"]
    }
  ]
}
```

Assuming no intervening event, HEAD becomes 41; budget revision 101 remains unchanged but its state and version change. Access and review keep their previous pointers and versions. The conclusion stays false, but its list of open inputs changes, so the rule writes a new derived revision of the conclusion. If all three become closed, the rule returns true; if the budget fact is subsequently retracted while the others stay closed, it returns unknown.

```mermaid
sequenceDiagram
    participant A as Agent
    participant S as Original source
    participant M as Cairn MCP
    participant P as PostgreSQL
    A->>S: Read original evidence
    A->>M: check_sources / get_state
    M->>P: Retrieve evidence and current versions
    P-->>M: Recorded state
    M-->>A: Facts and versions
    A->>M: commit_task with expected_version
    M->>P: Lock HEAD, apply and propagate
    P-->>M: Commit event and new HEAD
    M-->>A: Results and affected facts
```

For a subsequent list question the agent calls `find_facts` with `type="action"`, `state="open"`, `waiting_on="them"`, `topic="access"` and `entity_prefix="project:"`. No semantic embedding is required. For a why-question it calls context on the conclusion, reads evidence/dependencies, and qualifies uncertainty.

## 9. Computational analysis

Let $F$ be the number of maintained fact rows, $P$ eligible passages, $d=384$ vector dimensions, $C$ historical delta records, and $A,E_A$ affected nodes/edges.

| Operation | Abstract computational cost | Caveat |
| --- | --- | --- |
| Global event append | Constant logical pointer update plus task changes | Database writes, indexes and lock wait are not constant-time guarantees |
| Current state of one entity | Indexed lookup plus output of matching facts | No history replay; actual join and sort cost depends on plan |
| State-only change | Update one row plus deltas and affected dependents | No new text/vector needed for that row |
| Dependency closure | Ideal adjacency walk $O(A+E_A)$ | Actual recursive SQL and recomputation can revisit nodes; bounds apply |
| Exact vector comparison | $O(Pd)$ coordinate work | Owner grouping, ranking, model inference and SQL overhead additional |
| Historical reconstruction | $O(C)$ delta processing for scanned changes | Plus text lookups and output sorting |
| Deterministic filter | Predicate evaluation plus result materialization | Index selectivity and grouping determine actual cost |
| Context traversal | Scan of all links, $O(\lvert E\rvert)$, then a bounded walk | Only the output is bounded: the query first materializes the eligible links of the whole graph to find hubs |

Superseded revisions are excluded from ordinary searches. With 4,000 eligible passages and 384 dimensions, exact comparison involves approximately 1.54 million coordinate pairs per query, before ranking and inference. At this scale exact comparison avoids approximate-neighbour recall loss. This is an illustrative operation count, not a latency prediction. GPU inference could accelerate encoding but would not automatically accelerate SQL transactions, dependency traversal or exact pgvector comparisons.

## 10. Verification and evaluation

**Tested.** The test suite checks independent updates, rollback of failed tasks, idempotent replay, 200 concurrent increments of one fact, concurrent creation, temporal activation and expiry, the three-valued rules, complete paging and append-only enforcement. After almost every graph test it replays the event history and compares it with the maintained state. `validation/graph.py` repeats reads and races on a dumped and restored database. Continuous integration also builds the containers, searches by meaning, backs up and restores.

**Not yet measured.** There is no public benchmark of retrieval quality or of assistants' work with and without Cairn. Useful measures would be, for an expected relevant set $G$ and retrieved set $R_k$,

```math
\mathrm{Recall@}k = \frac{\left| R_k \cap G \right|}{\left| G \right|}, \qquad
\mathrm{Precision@}k = \frac{\left| R_k \cap G \right|}{\left| R_k \right|}
```

and hit@k, the fraction of questions with at least one accepted result among the first $k$. These must not be confused: a high hit@3 does not imply that lists are complete.

## 11. Limitations and threats to validity

- External facts may be stale, incomplete or contradicted. Deterministic retrieval is complete only relative to applicable structured records and query predicates; free-text notes must be read separately.
- The three-valued rules cover explicitly recorded dependencies and two simple operations, not arbitrary logical inference. Cancelling an action counts as closing it; your process may require a separate decision.
- A source reference is not proof that a source is correct. Recorded truth and independent verification are distinct.
- Query embeddings and ranking may fail; lexical fallback does not guarantee equivalent semantic results.
- Writer serialization trades throughput for simple event ordering and consistency; contention must be monitored.
- History and current projection remain in one database; recoverability depends on tested backups and operational discipline.
- Retrieval weights are reasonable defaults, not values tuned on a public benchmark.
- A conceptual decomposition into graph, log and index does not imply a formally verified distributed transaction protocol; the actual guarantee comes from PostgreSQL transactions and tested application invariants.

## 12. Conclusion

Cairn replaces the need to assemble current truth from growing notes with a maintained, typed and temporally applicable fact projection. The append-only event sequence preserves provenance and enables historical replay; explicit dependencies allow incremental reconsideration of conclusions; vector and lexical search provide discovery; deterministic filtering provides enumeration of stored facts. The agent is responsible for selecting the appropriate retrieval mechanism, reconciling authoritative external evidence and respecting human approval.

The principal benefit is not merely faster individual queries. It is the potential to perform fewer queries, retrieve less irrelevant context and maintain independent facts without rewriting unrelated knowledge. Whether it delivers that in practice depends on what is recorded, and remains to be measured.

## References

### Implementation

1. [Design](design.md), [guide for assistants](agent-guide.md), [operations](operations.md).
2. [Schema](../server/cairn/schema.sql), [graph transactions and rules](../server/cairn/graph.py), [retrieval](../server/cairn/retrieval.py), [vector lifecycle](../server/cairn/vectors.py), [embedder](../embedder/app.py), [MCP server](../server/cairn/server.py).
3. [Tests](../tests), [graph validation](../validation/graph.py), [Apache AGE validation](../validation/age.py).

### External technical background

4. PostgreSQL documentation: [transaction isolation](https://www.postgresql.org/docs/18/transaction-iso.html), [recursive queries](https://www.postgresql.org/docs/18/queries-with.html), [full-text ranking](https://www.postgresql.org/docs/18/textsearch-controls.html).
5. [pgvector documentation](https://github.com/pgvector/pgvector): exact search and cosine distance.
6. IBM Granite: [granite-embedding-107m-multilingual model card](https://huggingface.co/ibm-granite/granite-embedding-107m-multilingual).
7. Cormack, Clarke and Büttcher (2009), *Reciprocal Rank Fusion Outperforms Condorcet and Individual Rank Learning Methods*, SIGIR, DOI: 10.1145/1571941.1572114. Background for RRF; Cairn uses its own weighted adaptation.

