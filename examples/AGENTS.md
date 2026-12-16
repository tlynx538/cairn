# Shared memory (Cairn)

Copy this section into your AGENTS.md or CLAUDE.md and adapt the entity names.

- **Start** work on a project with `get_state("project:<slug>")`. For "which" or "how many" questions use `find_facts`, not `search`.
- **Finish** a task with one `commit_task` that records everything it changed, including an `episode` with a short summary.
- `assert` is for a new fact, `revise` for new text, `set` for state only. If a write is refused, nothing was saved: read the error and correct it.
- One fact says one thing. Close an action with `set state=done`; do not rewrite its text. Never paste older text into a new value.
- Give every fact a source (a message-id, file, URL or ticket). Use `verify` only after checking the real source.
- Long reports go into `add_document`. Never store passwords, keys or tokens.
- If Cairn cannot be reached, say so. Do not guess what it would have said.
