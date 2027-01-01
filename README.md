# K_21 cannot be decomposed into 7 icosahedra

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25880923.svg)](https://doi.org/10.5281/zenodo.25880923)

The complete graph on 21 points has 210 edges, and the graph of the icosahedron has 30. This
repository proves that the 210 edges cannot be divided into 7 icosahedra. In the language of design
theory: there is no icosahedron design of order 21.

Forbes and Griggs [1] determined for which v the complete graph K_v can be divided into icosahedra,
with six values of v left open. The smallest of them is 21.
This repository settles only v = 21; the cases 141, 156, 201, 261 and 276 are not addressed.

The proof has two parts:

1. **A Lean 4 proof** reduces the statement to 8,590 explicit formulas in propositional logic: if
   none of them is satisfiable, there is no decomposition.
2. **A SAT computation** shows that none of them is satisfiable. For each formula the solver CaDiCaL
   produced a proof, and the formally verified checker `cake_lsr` accepted it.

The proofs of unsatisfiability (about 1.13 TB) were checked as they were produced and not stored;
only their sizes, solving times and SHA-256 hashes are recorded. Any case can be rerun. That the checked files are exactly the
formulas in the Lean theorem is shown by comparing hashes, outside Lean.

## The theorem

From [`lean/K21/Main.lean`](lean/K21/Main.lean), with the definitions in
[`lean/K21/Statement.lean`](lean/K21/Statement.lean):

```lean
theorem k21_no_icosahedron_decomposition
    (unsat : ∀ c : Fin 23, ∀ q ∈ subcases c, Unsat (formula c q)) :
    ¬ ∃ G : Fin 7 → SimpleGraph (Fin 21), Decomposes G
```

`Decomposes G` says that each of the 7 graphs is an icosahedron on 12 of the 21 points, and that
every edge of K_21 lies in exactly one of them. The hypothesis `unsat` says that the 8,590 formulas
are unsatisfiable. It is the only assumption. Lean does not check it: it rests on part 2.

**[`lean/TRUST.md`](lean/TRUST.md) states exactly what the result relies on. It is the current
document; where an older one differs, `TRUST.md` is right.**

## Older documents

These were written before the Lean proof and have not been brought up to date:

- `VERIFICATION_REPORT.md`, the report on the SAT computation. Its results still hold, but two
  sections are outdated. Section 4 says that the result rests on the symmetry reduction, the class
  argument and the encoder; all three are now proved in Lean. Section 5 is a plan for the Lean proof,
  of which option (a) was carried out.
- `logs/`, the logs of the SAT computation. Those of the Lean proof are in `lean/logs/`.
- Comments in `src/` that argue why the encoding and the reduction are correct. The Lean proof
  replaces these arguments.

## Contents

| Folder | Contents |
|---|---|
| `lean/` | The Lean project, `TRUST.md`, and the scripts that connect the two parts |
| `step1/` | The 23 representatives of the first block ("cubes") |
| `step3/` | The recorded results: `results.jsonl` and `cases.csv` give the verdict, the time and the SHA-256 of formula and proof for each of the 8,590 cases; `split3/` has the 23 base formulas and the list of cases |
| `src/` | The scripts of the SAT computation |
| `tools/` | A script that downloads and builds the solvers and proof checkers |

## How to check it

Tested on Linux, x86-64. You need git, Python 3, [elan](https://github.com/leanprover/elan) and
about 10 GB of disk space, and for step 3 also make and GCC.

**1. The Lean proof**

```bash
cd lean
export PATH=$HOME/.elan/bin:$PATH
lake exe cache get          # once: downloads the compiled Mathlib
lake build K21 dimacs       # about 1 minute, 4 GB of memory
lake env lean Check.lean    # prints the theorem and the axioms it uses
./check_kernels.sh          # about 1 minute: two other proof checkers; needs systemd
```

The many warnings about the "module system" are harmless.

**2. The link between the formulas in Lean and the recorded results**

```bash
python3 check_hashes.py     # about 4 minutes with 12 processes
```

The compiled Lean program writes out all 8,590 formulas, and the script compares them with the
recorded hashes. The last line should be `PASS`.

**3. The SAT results, by sample**

```bash
cd ..
tools/get_tools.sh          # once: about half a minute with 24 threads
src/recheck_case.sh step3/split3 step3/results.jsonl 6 390 /tmp/k21
python3 src/run_cases.py step3/split3 /tmp/k21_sample.jsonl --cubes 5-22 --sample 5 --workers 5
grep -c '"checker": "PASS"' /tmp/k21_sample.jsonl
```

`recheck_case.sh` repeats one case, here case 390 of cube 6. It compares the formula and the proof
with the recorded hashes, and checks the result with a second solver and two other checkers.
`run_cases.py` repeats five random cases in the same way as the recorded run, with `cake_lsr`; the
last command should print 5. Without `--cubes` and `--sample` it repeats all 8,590 cases, which takes
about 107 core-hours.

## About this copy

This is a copy of a private working folder. The Lean files, the formulas and the recorded results are
unchanged. These are the differences:

- **Left out:** the solvers and checkers (`tools/get_tools.sh` fetches the versions that were used),
  compiled programs, the test files of `step2/`, early timing tests, partial copies of
  `results.jsonl`, and the 23 coverage formulas with their proofs, which are no longer needed because
  Lean proves that the list of cases is complete. Without these files `src/make_report.py`, which
  wrote the report, does not run.
- **Changed:** the name of a server and the path of a home folder were removed. This affects the
  report, `src/make_report.py`, `src/start_server.sh`, `logs/run_all.log` and the three files
  `logs/*server*`.
- **Shortened:** `lean/logs/clean_build.log` (one harmless warning, repeated thousands of times) and
  `lean/logs/audited_files.sha256` (only the files that are included here).

`sha256sum -c lean/logs/audited_files.sha256` compares the files in `step1/` and `step3/` with the
sums that were recorded before the work on the Lean proof began.

## Authorship and use of AI

Author: Giorgi Kutubidze. The search for the result, the verification code and the Lean formalisation
were produced largely by Anthropic's Claude (including Claude Code), directed by the author. No
mathematician has reviewed the work yet.

## Reference

[1] A. D. Forbes and T. S. Griggs,
[Icosahedron designs](https://ajc.maths.uq.edu.au/pdf/52/ajc_v52_p215.pdf), Australasian Journal of
Combinatorics 52 (2012), 215–228.
