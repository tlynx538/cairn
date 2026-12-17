# Cairn as a mathematical model: reading within a token budget

**Status: proposed. Nothing here is built, and no weight has been measured.** This page states what Cairn's reads must do as a
mathematical problem, precisely enough to test each claim, prove it later, and build it in batches (section 8). [MATH.md](../MATH.md) models how
knowledge is stored and changed; this page models which part of it to return. The claims C1 to C13 are stated in Lean in [`formal/`](../formal/README.md).
That directory is source only: Cairn does not download Lean or Mathlib. "Checked" means the formula held in 40,000 random cases with exact fractions; that is a test, not a proof.

## 1. The problem

Given an entity, a question and a token budget, return the facts that are needed. Today `get_state` returns everything about one entity, and
`search` ranks by rank fusion. Neither has a budget, and neither uses links to decide what is relevant.

**As a mathematical problem.** At one moment Cairn is a graph of facts F with typed links. Each fact f has a type, a state, a truth label and a size
`tokens(f) > 0`. A read gives entities, a question q, an intent and a budget B. Rules pick the candidates C ⊆ F and the facts that must be shown, M ⊆ C.
Let Q ⊆ C be the facts the task really needs. Choose the reply R:

```
minimise    |Q \ R|                                        needed facts that are missing
subject to  M ⊆ R ⊆ C                                      nothing that stops work is hidden
            tokens(R \ M) <= max(0, B - tokens(M))         the rest fits in what is left of the budget
```

The two constraints are exact: they can be tested, and proven. The objective is not, because **Q is unknown when the read happens**. The model therefore
replaces it with a score S(f), a ranking signal and not a probability, and fills the budget in the order of S. That splits every claim into two kinds:

| Kind | Question | Settled by |
|---|---|---|
| Guarantee | does the reply always satisfy the constraints, for any weights? | proof and property tests (sections 3 to 5) |
| Assumption | does S put the needed facts first? | measurement (section 7) |

Two promises come before ranking quality:

1. **Nothing that stops work is hidden.** Recorded, typed holds, blockers and contradictions in scope are always returned.
2. **Usefulness never changes truth.** What is learned about ranking cannot alter a fact, its state or its links.

The first promise is only as good as what was recorded. A hold written inside a free-text note has no type, so no rule can see it. Every reply
therefore counts the notes in scope, as `find_facts` already does.

## 2. The read, step by step

```
brief(entities, question, intent, budget)
  1. settle(); embed the question                    # before the snapshot: one writes, the other is a network call
  2. open one REPEATABLE READ snapshot               # facts, links and the weights version describe one moment
  3. E = scope(entities, question)                   # rules
  4. C = candidates(E);  M = must_show(E), M ⊆ C     # rules
  5. S(f) for every f in C but not in M              # scores
  6. reply = M + greedy(C - M, budget - tokens(M)) + what was left out
```

Steps 3 and 4 never look at a score. Step 5 never decides what must be shown. This split is what makes promise 1 testable.

## 3. Scope, candidates and must-show

All facts below are read from `kg.current`, and all links are current ones. Expired, retracted and not yet valid facts are never candidates and
support nothing.

**Scope E** = the entities passed by the caller, plus every entity named in the question. (`named_entity` in the search code returns nothing when
two are named, so it cannot be reused as it is.) If E is empty, the reply is ranked search and says that **no holds were checked**. The reply always lists E.

**Touches.** A fact *touches* E if one of these holds:

| Path | Example |
|---|---|
| it belongs to an entity in E | `project:atlas/hold.budget` |
| `APPLIES_TO` an entity in E | a hold filed under `org:acme` that also concerns `project:atlas` |
| `BLOCKS` an entity in E, or a fact that belongs to one | `project:infra/ask.access` blocks `release:2.0` |

**Must-show M** = facts that touch E and are

- a `hold` or `blocker` with state `open`, or
- `contradicted`, together with the other side of each open `CONTRADICTS` link, wherever it is filed, or
- an open `action` with a `BLOCKS` link into E (proposed, decision 2).

Looking only at facts that belong to the entity would miss the second and third rows of the table: exactly the holds nobody thinks to look for.
Blocking is followed for one step. In a chain of blockers the reply shows the nearest one; a read on that one shows the next.

**Candidates C** = M, all other facts that touch E, and facts joined by one fact-to-fact link to a fact that belongs to E.
C holds facts only. Documents and episodes stay with `search`.

## 4. Score

For f in C but not in M:

```
S(f) = D(f) + a*N(f) + P(kind(f), intent) + L(kind(f), intent)          kind = (type, topic); topic may be empty
```

| Term | Meaning | Range |
|---|---|---|
| D | the fact's own relevance to the question | [0, 1] |
| N | support from linked facts | [0, 1] |
| P | prior set by hand | [-Pmax, Pmax] |
| L | learned adjustment; 0 until there is data | (-Lmax, Lmax), or 0 when Lmax = 0 |

Conditions on a configuration, checked when it is published: `0 <= a`, `0 <= b <= 1`, `0 <= Pmax`, `0 <= Lmax`, `c0 < c1`, every `w` in [0, 1]. One that fails is refused.

### Own relevance D

```
V = clip((cos - c0) / (c1 - c0), 0, 1)        cos = the fact's best passage
X = weight of distinctive question words found / weight of all of them;  1 for an exact code or message-id
D = b*V + (1 - b)*X                           rounded to 1/10000
```

- `c0` and `c1` are typical cosines of unrelated and matching pairs. They belong to one embedding setup and are stored with its `config_id`.
- **A missing part is replaced by the other one.** No vector (service down, or this passage is still waiting for the index): `D = X`. No distinctive
  word in the question: X would be 0/0, so `D = V`. Neither: `D = 0`, and the order comes from the other terms. The reply says when meaning was not used.
- The present search score is built from ranks and is about 0.02 to 0.03. It is not on this scale and is never added to it.

### Support N

```
x(f, g) = w(relation, direction, intent) * D(g)        for each link between f and another fact g
N(f)    = 1 - (1 - x1)(1 - x2)(1 - x3)                 the three largest x, after keeping the largest per source key
```

Which links count:

| Link | Counts | Why |
|---|---|---|
| fact to fact: `DEPENDS_ON`, `BLOCKS`, `RESOLVES`, `RELATED_TO` | yes | someone stated the connection |
| two facts that `APPLIES_TO` the same entity | yes, small w | a weak but real connection |
| same entity (`BELONGS_TO`) | **no** | it joins every fact of the entity to every other, so all get nearly the same N and the order is unchanged |
| same source (`SUPPORTED_BY`) | no | one long email would connect everything it mentions |
| `CONTRADICTS` | no | both sides are already in M |

- **Direction matters.** "What this depends on" and "what depends on this" answer different questions, so they have separate weights.
- The **source key** of g is the first entry of its revision's `sources`, or g itself if it has none. One key per fact is required: with several, adding
  a link can lower N.
- N uses `D(g)`, never `S(g)`. Circular links cannot raise each other, and one pass is enough.
- g needs a D even when it is not a candidate. g that is contradicted or needs verification gives no support (decision 4).

Checked: N stays in [0, 1], does not depend on the order of links, and never falls when a link is added or an x rises.

### Learned adjustment L

Per (kind, intent): shown `n`, needed `u`. Per intent: `nI` and `uI`, the sums over all kinds, **including this one**. So `u <= n <= nI` and `u <= uI <= nI`.

```
mean = (uI + s0*r0) / (nI + s0)          s0 > 0, 0 < r0 < 1
rate = (u + s*mean) / (n + s)            s > 0
L    = Lmax * (rate - mean) / (rate + mean)
```

- Example with s = s0 = 20, r0 = 0.2, Lmax = 0.05: a kind shown 40 times and needed 20 times, with no other kind seen yet, gets L = 0.0038.
  Leaving its own counts out of the totals would give 0.0167.
- L compares a kind with the average. A plain running average of positive feedback would push every kind to the maximum.
- Checked: one more *needed* among the same showings always raises L, and one more showing that was not needed always lowers it.
  **A showing that was needed can still lower L**, because the average rises too. Don't write a test that says otherwise.
- Facts in M are not counted: they are shown whatever their score. Facts fetched after being left out are recorded apart, since they count as needed by construction.
- Computed offline and published as a numbered version. Switching or rolling back moves one pointer.

### How far weights can move a fact

f ranks above g whenever `D(f) - D(g) >= a + 2*(Pmax + Lmax)` (strictly more if Lmax = 0). Learning alone cannot reverse a difference above `2*Lmax`
in the rest of the score. With a = 0.2, Pmax = 0.10 and Lmax = 0.05 the reach is 0.5. With 0.3, 0.15 and 0.15 it would be 0.9, which makes
relevance nearly irrelevant. The limits add up, so they are chosen together.

## 5. Selection

```
M      sorted by fact id
room = max(0, budget - tokens(M))
for f in C - M, by (-S, id):
    if tokens(f) <= room: take f; room -= tokens(f)
```

- `tokens(f)` is a fixed estimate of the fact **as it is rendered**, labels included, so that sizes add up. Counts and the scope list have their own small limit.
- A text longer than a fixed cap is replaced by its best passages and marked `text_cut`. The cap does not depend on the budget. Facts in M are never cut.
- If `tokens(M) > budget`, all of M is returned, with `over_budget: true` and nothing optional.
- Only identical texts are shown once, with all their keys, and never inside M. "Do this" and "do not do this" are close in meaning.
- The reply lists: E, facts left out per topic, doubtful facts, notes in scope, and the weights version. `needs_verification` is always labelled.

Checked: M is returned for any scores and budget; the optional part fits in `room`; if everything fits, everything is returned; returned and left-out facts
together are exactly C; the order of the input changes nothing (this is why M needs its own sort).

**Not promised:** that a larger budget keeps every earlier fact. With scores 0.9 (10 tokens) and 0.8 (5 tokens), a budget of 5 returns the second and 10 returns only
the first. Nor that the choice is optimal, nor that raising one score leaves other facts in the reply.

## 6. Edge cases

| Case | Behaviour |
|---|---|
| No scope and no question | refused: there is nothing to ask |
| Scope, no question | D = 0 and N = 0; order by P + L, then id |
| Unknown entity | said so; not the same as "no facts" |
| Unknown intent | balanced profile, and the reply says so |
| Budget 0 or negative | M only |
| Equal scores | smaller id first |
| Setup without `c0` and `c1` | meaning is not used, as if the service were down |
| A value that is not a number | treated as missing |
| Text revised | links made by a rule are derived again; links made by `link` stay |

## 7. What is assumed, and how it is tested

| Assumption | Dropped if |
|---|---|
| D reflects relevance | plain `search` finds as much at the same budget |
| Links help | adding N does not reduce missed facts once real links exist |
| Priors help | adding P does not |
| Being used is a fair sign of being needed | adding L does not, on held-out questions |

Same questions and same budget for every variant, compared in pairs: `get_state`, `search`, then M + D, then + P, + N, + L. Each step must beat the one before it or it
is removed. Measured: needed facts missed, must-show facts missed (must be 0), tokens returned. Questions come from public data sets or invented
examples, never from someone's private store.

## 8. Batches

Each batch is one pull request, useful alone, and leaves the existing tools unchanged.

| # | Batch | Needs | Done when |
|---|---|---|---|
| 0 | **Decisions** in section 9 | - | each has an answer written here |
| 1 | **Must-show read:** scope, *touches* and M, in SQL, without any score | 0 (1, 2) | tests cover every row of the tables in section 3, a hold filed under another entity, and both sides of a contradiction |
| 2 | **Scoring and selection as pure functions:** no database, exact fractions | 0 (3, 4) | a property test for each "Checked" line and a fixed test for each example and edge case |
| 3 | **Benchmark** and the numbers of today's reads | - | `get_state` and `search` run on the same questions and report the measures of section 7 |
| 4 | **Relevance D:** `c0` and `c1` per setup, word weights, missing parts | 2, 3 | D beats the present order on tuning questions, with the service up and down |
| 5 | **`brief` with M + D** | 1, 2, 4 | beats `get_state` and `search` on held-out questions; no must-show fact missed |
| 6 | **Priors P** per intent | 5 | beats batch 5, or is dropped |
| 7 | **Links by identifier**, then **support N** | 5 | beats the best variant so far, or is dropped |
| 8 | **Erasing data**, then a **usage log:** off by default, outside `mon`, deleted on a schedule | 5 | erasure is tested end to end; the log holds shown, needed and fetched-later apart |
| 9 | **Learned L:** off by default | 8, enough logged use | beats the best variant on held-out questions; the role that learns can write only weights |

Batches 1, 2 and 3 do not depend on each other. Batch 1 is worth having even if all ranking is dropped.

## 9. Open decisions

| # | Question | Suggestion |
|---|---|---|
| 1 | What happens when the question names no known entity? | search, and say that no holds were checked; don't guess the scope from scores |
| 2 | Is an open action that blocks something in scope must-show? | yes, it stops work just like a blocker |
| 3 | Which relevance gap must always win? | 0.5: a = 0.2, Pmax = 0.10, Lmax = 0.05 |
| 4 | Does a doubtful neighbour lend support? | no |
| 5 | Which intents come first? | answer a question, plan the next step, write a reply, check the evidence |
| 6 | Very connected entities: is there a cutoff in scoring? | no: only three links count, and a cutoff would make an extra link remove support |
