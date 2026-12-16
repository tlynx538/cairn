"""Generate the Grafana dashboard for Cairn.

usage: python3 -I ops/grafana/build_dashboard.py > ops/grafana/cairn-dashboard.json

The dashboard uses a datasource variable `ds` (PostgreSQL datasources whose name contains "cairn" or "postgres", any case),
so it works with whatever datasource UID Grafana assigned. Datasource settings:
host db:5432 (connect Grafana to the Compose network), database cairn, user cairn_monitor (read-only), SSL disabled.
The role reads only schema mon (numbers, no names or texts) and Postgres statistics.
"""
import json

DS = {"type": "grafana-postgresql-datasource", "uid": "${ds}"}
panels, y = [], 0


def q(sql, fmt="table", ref="A"):
    return {"refId": ref, "datasource": DS, "editorMode": "code", "format": fmt, "rawQuery": True, "rawSql": sql.strip()}


def add(p, w, h, x=None):
    global y
    p.setdefault("datasource", DS)
    p["id"] = len(panels) + 1
    row_x = sum(pp["gridPos"]["w"] for pp in panels if pp["gridPos"]["y"] == y)
    if x is None:
        x = row_x
    if x + w > 24:
        y += max((pp["gridPos"]["h"] for pp in panels if pp["gridPos"]["y"] == y), default=0); x = 0
    p["gridPos"] = {"h": h, "w": w, "x": x, "y": y}
    panels.append(p)


def row(title):
    global y
    if panels:
        y += max(pp["gridPos"]["h"] for pp in panels if pp["gridPos"]["y"] == y)
    panels.append({"type": "row", "title": title, "collapsed": False, "id": len(panels) + 1,
                   "gridPos": {"h": 1, "w": 24, "x": 0, "y": y}, "panels": []})
    y += 1


def stat(title, sql, unit="short", w=4, desc="", color="blue", thresholds=None):
    add({"type": "stat", "title": title, "description": desc, "targets": [q(sql)],
         "fieldConfig": {"defaults": {"unit": unit, "color": {"mode": "fixed", "fixedColor": color},
                                      **({"thresholds": thresholds, "color": {"mode": "thresholds"}} if thresholds else {})},
                         "overrides": []},
         "options": {"reduceOptions": {"calcs": ["lastNotNull"], "fields": "", "values": False},
                     "colorMode": "value", "graphMode": "none", "textMode": "value", "justifyMode": "center"}}, w, 4)


def ts(title, sql, unit="short", w=12, h=8, desc="", bars=False, stack=False):
    add({"type": "timeseries", "title": title, "description": desc, "targets": [q(sql, "time_series")],
         "fieldConfig": {"defaults": {"unit": unit, "custom": {
             "drawStyle": "bars" if bars else "line", "lineWidth": 2, "fillOpacity": 25 if bars else 10,
             "showPoints": "never", "stacking": {"mode": "normal" if stack else "none"}}}, "overrides": []},
         "options": {"legend": {"displayMode": "list", "placement": "bottom", "showLegend": True},
                     "tooltip": {"mode": "multi", "sort": "desc"}}}, w, h)


def table(title, sql, w=12, h=8, desc="", units=None):
    over = [{"matcher": {"id": "byName", "options": k}, "properties": [{"id": "unit", "value": v}]} for k, v in (units or {}).items()]
    add({"type": "table", "title": title, "description": desc, "targets": [q(sql)],
         "fieldConfig": {"defaults": {"custom": {"align": "auto"}}, "overrides": over},
         "options": {"showHeader": True, "cellHeight": "sm"}}, w, h)


def pie(title, sql, w=6, h=8):
    add({"type": "piechart", "title": title, "targets": [q(sql)],
         "options": {"reduceOptions": {"calcs": ["lastNotNull"], "fields": "", "values": True},
                     "legend": {"displayMode": "table", "placement": "right", "values": ["value"]},
                     "pieType": "donut"}}, w, h)


GREEN0 = {"mode": "absolute", "steps": [{"color": "green", "value": None}, {"color": "red", "value": 1}]}
WARN1 = {"mode": "absolute", "steps": [{"color": "green", "value": None}, {"color": "orange", "value": 1}]}
CUR = "from mon.facts where invalid is null"
metric = lambda n: f"select n from mon.metric where name='{n}'"

# ---------------------------------------------------------------- overview
row("Is it healthy?")
stat("History and current state differ", "select coalesce(sum(n), -1) from mon.metric where name like 'check.%' and name <> 'check.texts_waiting_for_index'", thresholds=GREEN0,
     desc="Defects found by the hourly check: replaying the event history must give the current state. -1 = not checked yet")
stat("Last check", "select extract(epoch from min(at))*1000 from mon.metric where name like 'check.%'", "dateTimeFromNow")
stat("Last good backup", "select extract(epoch from at)*1000 from mon.metric where name='backup.ok'", "dateTimeFromNow", desc="Written by backup.sh after a complete dump")
stat("Waiting for index", metric("passages_waiting_for_index"), thresholds=WARN1, desc="Text that is stored and found by words, but not yet by meaning. Should fall to 0 within a minute")
stat("Error rate (range)", "select coalesce(avg(case when ok then 0 else 1 end),0) as err from mon.calls where $__timeFilter(called_at)",
     "percentunit", thresholds={"mode": "absolute", "steps": [{"color": "green", "value": None}, {"color": "orange", "value": 0.02}, {"color": "red", "value": 0.1}]})
stat("p95 latency (range)", "select coalesce(percentile_cont(0.95) within group (order by duration_ms),0) from mon.calls where $__timeFilter(called_at)",
     "ms", thresholds={"mode": "absolute", "steps": [{"color": "green", "value": None}, {"color": "orange", "value": 1000}, {"color": "red", "value": 3000}]})

# ---------------------------------------------------------------- knowledge state
row("What needs attention")
stat("Open", f"select count(*) {CUR} and state='open'", w=4)
stat("Open, waiting on someone", f"select count(*) {CUR} and state='open' and waits_for_someone", w=4)
stat("Overdue", f"select count(*) {CUR} and overdue", w=4, thresholds=WARN1)
stat("Needs verification", f"select count(*) {CUR} and truth='needs_verification'", w=4, thresholds=WARN1, desc="Something these facts rest on has changed")
stat("Contradictions", f"select count(*) {CUR} and truth='contradicted'", w=4, thresholds=WARN1, desc="Two sources disagree and nobody has resolved it")
table("Current facts by type and state", f"select case when type='note' and chars > 600 then 'note, over 600 characters' else type end as type, coalesce(state,'-') as state, count(*) as facts, round(avg(chars)) as avg_characters, max(chars) as longest {CUR} group by 1, 2 order by 3 desc", w=10,
      desc="Filters cannot see into notes. Long ones usually hold several statements: split them when someone works on them")
table("Age of current facts", f"""select bucket as "recorded", count(*) as facts, count(verified_at) as checked_against_source from (
 select *, case when age(now(), recorded_at) < '7 days' then '1. last week' when age(now(), recorded_at) < '30 days' then '2. last month' when age(now(), recorded_at) < '90 days' then '3. last quarter' else '4. older' end as bucket {CUR}) s
 group by 1 order by 1""", w=8, desc="Recording is not verification: the second number counts facts checked against the real source")
table("Source scans", "select source, user_name as \"user\", updated_at as last_run from mon.sync order by 3 desc", w=6)

# ---------------------------------------------------------------- activity
row("Activity (MCP tool calls)")
ts("Tool calls by tool", """
select $__timeGroupAlias(called_at, $__interval), tool as metric, count(*) as value
from mon.calls where $__timeFilter(called_at) group by 1, 2 order by 1""", bars=True, stack=True)
ts("Tool calls by user", """
select $__timeGroupAlias(called_at, $__interval), user_name as metric, count(*) as value
from mon.calls where $__timeFilter(called_at) group by 1, 2 order by 1""", bars=True, stack=True, desc="One API key per person/agent")
ts("Latency p50 / p95", """
select $__timeGroupAlias(called_at, $__interval), percentile_cont(0.5) within group (order by duration_ms) as p50, percentile_cont(0.95) within group (order by duration_ms) as p95
from mon.calls where $__timeFilter(called_at) group by 1 order by 1""", "ms")
ts("Errors by type", """
select $__timeGroupAlias(called_at, $__interval), error_type as metric, count(*) as value
from mon.calls where $__timeFilter(called_at) and not ok group by 1, 2 order by 1""", bars=True, stack=True, desc="conflict: two writers met and the second was told to re-read, expected in small numbers. fact exists: an assistant used assert where revise was meant, so its instructions need a look")
table("Per tool", """
select tool, count(*) as calls, percentile_cont(0.5) within group (order by duration_ms) as p50, percentile_cont(0.95) within group (order by duration_ms) as p95,
       round(avg(result_chars)/4) as avg_tokens, round(max(result_chars)/4) as max_tokens, count(*) filter (where not ok) as errors
from mon.calls where $__timeFilter(called_at) group by 1 order by 2 desc""", w=24, h=9, units={"p50": "ms", "p95": "ms"}, desc="Tokens returned to agents, estimated as characters / 4")

table("How assistants use it", """
select tool, count(*) as calls, count(*) filter (where error_type='conflict') as real_conflicts, count(*) filter (where error_type='fact exists, use revise') as wrong_operation,
       count(*) filter (where error_type='invalid input') as refused_input, max(called_at) as last_call
from mon.calls where $__timeFilter(called_at) group by 1 order by 2 desc""", w=24, h=8, desc="Real conflicts are normal. Wrong operations and refused input mean the instructions are unclear")

# ---------------------------------------------------------------- growth
row("Knowledge growth")
ts("Writes per period", """
select $__timeGroupAlias(at, $__interval), what as metric, count(*) as value from mon.writes where $__timeFilter(at) group by 1, 2 order by 1""", bars=True, stack=True, w=16,
   desc="State changes close or reopen work without rewriting text")
table("Who writes", """select user_name as "user", what, count(*) as writes, max(at) as last_write from mon.writes where $__timeFilter(at) group by 1, 2 order by 3 desc""", w=8)
stat("Events (HEAD)", metric("head"), w=3); stat("Fact revisions", "select count(*) from mon.writes where what='fact revision'", w=3)
stat("Current facts", f"select count(*) {CUR}", w=3); stat("Documents", "select count(*) from mon.documents", w=3)
stat("Retracted or expired", "select count(*) from mon.facts where invalid is not null", w=3)
stat("Duplicates prevented", "select coalesce(sum(n),0) from mon.metric where name='count.duplicate_prevented'", w=3, desc="Writes that repeated what was already stored")
stat("Database size", "select pg_database_size(current_database()) as size", "bytes", w=3, color="purple")
stat("Active API keys", "select count(*) from mon.keys where revoked_at is null", w=3)
table("Relationships", "select rel as relationship, current, total from mon.relations order by 2 desc", w=8)
pie("Current facts by entity type", f"select entity_type as metric, count(*) as value {CUR} group by 1 order by 2 desc", w=8)
pie("Documents by kind", "select kind as metric, count(*) as value from mon.documents group by 1 order by 2 desc", w=8)

# ---------------------------------------------------------------- pgvector + postgres
row("pgvector and PostgreSQL")
stat("pgvector version", "select extversion from pg_extension where extname='vector'", w=3, color="purple")
stat("Vectors reused", "select (sum(n) filter (where name='count.embed_reused')) / nullif(sum(n),0) from mon.metric where name in ('count.embed_reused','count.embed_computed')", "percentunit", w=3, color="purple", desc="Texts that did not need embedding again")
stat("Cache hit ratio", """select sum(blks_hit)::float / nullif(sum(blks_hit)+sum(blks_read),0) from pg_stat_database where datname=current_database()""",
     "percentunit", w=3, thresholds={"mode": "absolute", "steps": [{"color": "red", "value": None}, {"color": "orange", "value": 0.9}, {"color": "green", "value": 0.99}]})
stat("Connections", "select count(*) from pg_stat_activity where datname=current_database()", w=3)
stat("Commits", "select xact_commit from pg_stat_database where datname=current_database()", w=3, desc="Since the stats reset")
stat("Rollbacks", "select xact_rollback from pg_stat_database where datname=current_database()", w=3)
stat("Deadlocks", "select deadlocks from pg_stat_database where datname=current_database()", w=3,
     thresholds={"mode": "absolute", "steps": [{"color": "green", "value": None}, {"color": "red", "value": 1}]})
stat("Wait for HEAD, average", "select coalesce(sum(n) filter (where name='count.head_wait_ms') / nullif(sum(n) filter (where name='count.commits'),0),0) from mon.metric", "ms", w=3,
     desc="Writers take turns on one row. Reconsider that design only if this grows", thresholds={"mode": "absolute", "steps": [{"color": "green", "value": None}, {"color": "orange", "value": 50}, {"color": "red", "value": 250}]})
stat("Writes that waited over 100 ms", "select coalesce(sum(n),0) from mon.metric where name='count.head_wait_over_100ms'", w=3)
stat("Stats since", "select extract(epoch from stats_reset)*1000 from pg_stat_database where datname=current_database()", "dateTimeFromNow", w=3)
table("Embedding setups", "select setup, active, vectors, passages, longest_input_tokens, created_at from mon.embedding order by active desc, created_at desc", w=8, h=7,
      desc="Exactly one is active. Vectors of different setups are never compared")
table("Tables", """
select relname as "table", pg_total_relation_size(relid) as total_size, pg_relation_size(relid) as table_size,
       n_live_tup as live_rows, n_dead_tup as dead_rows, greatest(last_vacuum, last_autovacuum) as last_vacuum,
       greatest(last_analyze, last_autoanalyze) as last_analyze
from pg_stat_user_tables order by pg_total_relation_size(relid) desc""", w=16, h=7,
      units={"total_size": "bytes", "table_size": "bytes"})
table("Indexes", """
select s.indexrelname as "index", s.relname as "table", am.amname as "type", pg_relation_size(s.indexrelid) as size,
       s.idx_scan as scans, s.last_idx_scan as last_used
from pg_stat_user_indexes s join pg_class c on c.oid = s.indexrelid join pg_am am on am.oid = c.relam
order by size desc""", w=24, h=8, units={"size": "bytes"})

dashboard = {
    "uid": "cairn", "title": "Cairn", "tags": ["cairn", "pgvector", "postgres"],
    "description": "Health, open work, MCP activity and growth. Numbers only: no names or texts (role cairn_monitor reads schema mon).",
    "timezone": "browser", "editable": False, "graphTooltip": 1, "refresh": "1m",
    "time": {"from": "now-7d", "to": "now"}, "schemaVersion": 39, "version": 1,
    "templating": {"list": [{"name": "ds", "label": "Datasource", "type": "datasource",
                             "query": "grafana-postgresql-datasource", "regex": "/cairn|postgres/i", "hide": 0,
                             "current": {}, "refresh": 1}]},
    "panels": panels,
}
print(json.dumps(dashboard, indent=1))
