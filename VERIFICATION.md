# What was checked, where, and what was not

This file separates three things: what the project that produced the library checked, what was
checked again when this repository was prepared, and what nobody has checked.

## 1. The check of record

The library was written in a working repository that is not public. Its last library commit is
`bd0ec112ad81639b77dc46f5dade5d9892635d8d` (2026-12-03). On that commit, on the project's build
machine (96 cores, about 1.1 TB of memory), the project recorded the following.

**Build.** The whole library built without error (the project's "global build", closed at
02:25:32 UTC).

**Statements and axioms.** Each of the ten declarations of `Challenge.lean` has the same type in
the library, and depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only. The
ten declarations are the nine theorems named in `comparator.json` and the definition
`Cattrace.moritaSymmetricMonoidal`.

**Comparator.** `lake comparator --config comparator.json --inadvisably-no-sandbox`, with Lean
`v4.35.0`, ran from 02:27:20 to 07:31:15 UTC and ended with

```
Lean default kernel accepts the solution
Your solution is okay!
```

It exported the declarations from `Challenge` and from `TargetsCheck`, compared the statements,
and replayed the solution through Lean's kernel. The two exports took 38 and 36 minutes and
18.1 GB each, the comparison 30 minutes, and the kernel's replay 3 hours 20 minutes on one
thread: 5 hours 4 minutes in all, with at most 33 GB of memory.

Two limits of that run:

- It ran **without the sandbox**. The machine was a container without user namespaces, which
  Comparator's sandbox needs. The sandbox protects against a project that tampers with its own
  build; without it, the result relies on the project's build being an honest build of these
  sources.
- It used **Lean's own kernel only**, not the independent kernels that newer toolchains bundle.

**No open proofs among the definitions.** A scan of 247,085 definitions found none that rests on
`sorry`.

These facts are quoted from the project's final record, which is reproduced at the end of
[`docs/statement-review.md`](docs/statement-review.md) ("Final check, 2026-12-03"). The log
files it names stayed on the build machine and are not in this repository.

## 2. How this repository relates to that commit

This repository contains the files of the Lean project at that commit that the nine targets
need, and nothing else of it:

- the 13,335 modules under `Cattrace/` that `TargetsCheck.lean` imports, directly or through
  other modules;
- `Cattrace.lean`, `Challenge.lean`, `TargetsCheck.lean`, `comparator.json`, `lakefile.toml`,
  `lake-manifest.json` and `lean-toolchain`.

When the repository was prepared, each of these 13,342 files was compared with the file of the
same path in commit `bd0ec112` by its Git blob hash. All are byte for byte identical. The MD5
sums of `Challenge.lean`, `TargetsCheck.lean` and `comparator.json` begin with `1f342589`,
`cd105acf` and `eaf7c2ce`, as the project's record says.

Left out: 407 modules of the working repository that the targets do not import. Nine of them
contain `sorry`; they belong to an approach that was abandoned. Also left out are the modules
the project had already moved out of its build.

In the working repository the Lean project was the directory `lean/`. Here it is the root.

## 3. What was checked again for this repository

On 2026-12-08, on a laptop (12 cores, 14 GB of memory, Lean `v4.35.0`, Mathlib from its build
cache):

| Check | Result |
|---|---|
| `python3 scripts/check_sources.py` | 13,335 modules and 4,176,698 lines; all are reached from `TargetsCheck.lean`; no `sorry`, `admit`, `sorryAx`, `native_decide` or `axiom` declaration outside comments and strings. |
| `lake build Cattrace.Targets.MoritaSymmetricMonoidal` | Built without error: the 77 modules of the Morita target, in 69 seconds with three threads. |
| `lake build Cattrace.Targets.ShadowOfSymmetricMonoidal` | Built without error: the 370 modules of Proposition 6.11, in 10 minutes 17 seconds with three threads. |

The two builds cover 438 modules, 3.8% of the library's lines.

Lemma 5.2 and Theorem 5.5, with the ten modules they need, were also checked separately in the
companion repository (<https://github.com/srliu3264/cattrace-umbra>): there the statement file imports only Mathlib, and
`lake comparator --paranoid` accepted the proofs **in its sandbox**, with Lean's kernel and
with `lean4lean`, `nanoda`, `con-leche` and `con-ron`.

## 4. What has not been checked

- **A build of this repository as a whole.** It was not attempted on the laptop. The project
  recorded three to four hours for a rebuild of the targets' modules at 48 threads at a time
  when there were 6,622 of them; there are twice as many now. It also noted that the time is
  bound by the longest chain of imports (723 modules deep at that time) as much as by the number
  of cores. The memory a full build needs was not recorded.
- **A sandboxed Comparator run on all nine statements**, and a replay with a second kernel.
  Both need a machine with user namespaces, a full build, and by the figures above about 33 GB
  of memory and five hours.
- **The statements against the paper, by a mathematician.** Comparator establishes that the
  library proves what `Challenge.lean` says. Whether `Challenge.lean` and the definitions it
  imports say what the paper says was reviewed by AI agents only
  ([`docs/statement-review.md`](docs/statement-review.md)).
- **`Challenge.lean` is not self-contained.** It imports 14 modules of the library for the
  definitions its statements use, and through them most of the library. A reader who wants to
  audit a statement has to read those definitions too. The project counted 111 library modules
  that the ten statements depend on for their meaning.

## 5. Reproducing the check of record

On a machine with enough cores, memory and disk (see above), with `elan` and `bwrap` installed:

```sh
python3 scripts/check_sources.py
lake exe cache get
lake build TargetsCheck Challenge
lake comparator --config comparator.json
```

The last command builds in its own sandbox. Expected final lines: `Lean default kernel accepts
the solution` and `Your solution is okay!`. Add `--paranoid` to run the independent kernels as
well.
