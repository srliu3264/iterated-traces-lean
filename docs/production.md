# How the formalization was produced

The Lean code in this repository was written by AI agents. No Lean was written by a person. This
page says who did what, how the work was organised, and what the records show. It is written
from the project's own records: its settings file, its log, its state file and its statement
reviews.

## Roles

**The person who directed the project** chose the paper and the list of results to formalize,
decided what was out of scope, answered the agents' questions about how to read the paper,
provided or declined to provide documents the agents asked for, and restarted the run after
machine outages. That person wrote none of the Lean and did not review the proofs.

**The agents** were Claude Code sessions, organised by a set of written role contracts and
scripts called SHEAF:

- one *launcher*, which started the other sessions, watched that they kept running, and passed
  questions to the person and answers back. It was barred from doing any of the mathematics.
- one *maintainer*, the only session that built the whole library and merged work into it.
- four *leads*, each of which claimed pieces of work, handed them to up to eight *worker* agents,
  and reviewed what came back before passing it to the maintainer.

All sessions ran the same model at reasoning effort "xhigh": Claude Fable 5.1 from 2026-10-24,
and Claude Fable 5.2 from 2026-12-02. They used the Lean language server and Mathlib search.

## Method

The work went through three stages, which overlapped.

1. **A dependency graph of statements.** Starting from the target statements, the agents wrote
   one node for each definition and each statement that a proof needs: the statement in words,
   its place in the source, what it depends on, and its proof as a list of steps, each naming
   the nodes it uses. Proofs were taken from the paper or from the literature it cites where
   they exist, and written by the agents otherwise; each node records which. A node was split
   until its proof was elementary or it was found in Mathlib. This graph is
   [`blueprint/dag.json`](../blueprint/dag.json).
2. **Lean statements.** Each node was stated in Lean in a module of its own, with `sorry` for
   proofs. The target statements were then copied into `Challenge.lean` and locked, and each
   was compared with the paper by an agent that had not written it
   ([`statement-review.md`](statement-review.md)).
3. **Lean proofs.** The agents proved the modules. The maintainer built the library after each
   batch and published only builds without errors. The project counted itself finished when
   Comparator accepted the library against `Challenge.lean` and the reviews still described the
   definitions as they stood.

Much of the Lean for Theorem 6.18 is the output of programs the agents wrote for the purpose.
A long composite of structural 2-cells is described as a word in a small vocabulary of moves,
and a program turns each step of the word into a Lean definition or lemma, spread over many
modules, which Lean then checks. Nothing is proved by search when the modules are generated.
This is why the library has thousands of files with similar names. The generators themselves
are in the working repository, not here.

## Timeline

All times are UTC, from the project's log.

| Date | Event |
|---|---|
| 2026-10-17 | The project is created. |
| 2026-10-23 | The Lean project is set up (Lean and Mathlib `v4.35.0`). |
| 2026-10-24 | Seven targets are fixed: Lemma 5.2, Theorem 5.5, Proposition 6.11, Theorem 6.18, Theorem 1.1, Lemma 4.11, Theorem 4.16. Thirty-two workers. |
| 2026-10-25 | Lemma 5.2 and Theorem 5.5 are proved, about an hour and a half after the agents start. Proposition 6.11 and Theorem 6.18 are stated. |
| 2026-10-29 to 30 | The machine reboots; the sessions are restarted. |
| 2026-10-30 | Ruling: the symmetric monoidal bicategories of Section 6 are taken quasistrict. Ruling: the right-hand side of Theorem 4.16 is read with the second shadow, as the paper's proof gives it. |
| 2026-11-03 | With three targets proved (Lemma 5.2, Theorem 5.5, Proposition 6.11) and the methods tried for Theorem 6.18 exhausted, the scope is cut to those three and the run is ended. The person later said that this cut was not what they had intended. |
| 2026-11-11 | The cut is reversed: Theorem 1.1 is the goal. Two targets are added: the Morita bicategory is a symmetric monoidal bicategory in the fully weak sense, and Theorem 1.1 holds in the fully weak setting. The methods that had failed are ruled out; the agents are told to re-plan the proof of Theorem 6.18 from the paper. |
| 2026-11-13 | The Morita target is proved. |
| 2026-11-14 | All nine targets are stated, locked and reviewed. |
| 2026-11-17 | Ruling on the route: the remaining equations of Theorem 6.18 are closed through a coherence theorem for rearrangements of "necklaces" of 1-cells, proved with Matsumoto's theorem for the symmetric group; the fully weak Theorem 1.1 is proved directly, not by strictification. |
| 2026-11-18 to 12-02 | The machine is down. Nothing runs for thirteen days. |
| 2026-12-02 | Restart, with the newer model. Theorem 6.18, Theorem 1.1, Lemma 4.11 and Theorem 4.16 are proved in the quasistrict setting. |
| 2026-12-03 | Theorem 1.1 is proved in the fully weak setting at 02:09. Comparator accepts all nine targets at 07:31. The run ends. |

The working repository has 9,035 commits.

## Decisions made by the person, and what they mean for the result

- **Scope.** Sections 3, 7 and 8 of the paper, its examples, and the applications of Section 4
  to dg-categories and spectra are out of scope. The results the paper cites from Ponto and
  Shulman are not targets; they are proved where a target needs them.
- **Quasistrict first.** The paper cites Stay's fully weak definitions but writes its proofs
  with associativity and units suppressed. The first seven targets use the quasistrict model.
  No coherence theorem relating the two models is formalized.
- **The fully weak form was added later** so that the main theorem applies to bicategories such
  as the Morita bicategory, which is not quasistrict.
- **Theorem 4.16.** The paper writes the right-hand side with the first shadow; its proof gives
  the second. The Lean statement follows the proof.
- **Three books or papers the agents asked for were not available** (a monograph on coherence in
  three-dimensional category theory, a text on Coxeter groups, and a memoir on tricategories).
  The nodes that wanted them carry proofs written by the agents.

## Review

- Every target statement was reviewed against the paper by an agent that had not written it,
  and reviewed again when a definition under it changed.
- The Lean proofs were checked by Lean, and by Comparator against the locked statements
  ([`VERIFICATION.md`](../VERIFICATION.md)).
- The proofs in words in the dependency graph were reviewed by the lead that received them.
  They were not checked by a person, and the Lean proofs do not always follow them step by step.
- No mathematician has reviewed the statements, the definitions or the proofs in words. The
  authors of the paper were not involved.

## What is not recorded

The cost of the run in money, tokens or compute hours was not tracked in the project's records.

## Preparing this repository

On 2026-12-08 a single Claude Code session (Claude Fable 5.2) prepared this repository from the
working repository: it selected the modules the targets import, copied them unchanged, verified
the copies against the project's last library commit, and wrote the README, the verification
notes, the blueprint generator, the paper and this page. It changed no Lean file.
