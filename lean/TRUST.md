# What the Lean proof shows, and what it relies on

## The theorem

`K21/Main.lean`, with all definitions in `K21/Statement.lean`:

```lean
theorem k21_no_icosahedron_decomposition
    (unsat : ∀ c : Fin 23, ∀ q ∈ subcases c, Unsat (formula c q)) :
    ¬ ∃ G : Fin 7 → SimpleGraph (Fin 21), Decomposes G
```

`Decomposes G` says that each `G b` is a copy of the icosahedron and that every edge of the complete
graph lies in exactly one of them. `subcases c` lists the subcases of cube `c`, 8,590 in total
(`subcases_count`), and `formula c q` is the CNF formula of one subcase. The hypothesis `unsat` is the
only assumption. It is an argument of the theorem, not an axiom.

`#print axioms` lists `propext`, `Classical.choice` and `Quot.sound`, nothing else. There is no
`sorry` and no `native_decide`.

## What you have to trust

1. **The definitions** in `K21/Statement.lean` (49 lines). `K21/K16.lean` shows that they are not
   vacuous: with the same definitions, `K_16` does split into 4 icosahedra.
2. **Lean's kernel** and the three standard axioms. `check_kernels.sh` repeats the check with two
   other proof checkers, nanoda and con-leche.
3. **The 8,590 verdicts of `cake_lsr`** in `step3/results.jsonl`. `PASS` was recorded only if CaDiCaL
   reported UNSAT and the whole output of `cake_lsr` was `s VERIFIED UNSAT` (`src/run_cases.py`).
   `cake_lsr` has a correctness proof in HOL4, down to its machine code: theorem `machine_code_sound`
   in the CakeML repository, `examples/cnf/lsr/array/compilation/proofs/lsrProofScript.sml`. We read
   that theorem but did not rerun its proof. That the runs took place as recorded is not proved in
   Lean; the proofs (1.13 TB) were streamed to the checker and not stored. Any case can be rerun with
   `src/recheck_case.sh`.
4. **That the checked files are the Lean formulas.** This is a computation, not a Lean theorem:
   `check_hashes.py` lets the compiled program `Dimacs.lean` write the full text of every `formula c q`
   and compares its SHA-256 with the recorded one. Result: 8,590 of 8,590 equal (180.9 GB of text);
   the 23 base files are also equal byte for byte. This step relies on
   - the Lean compiler, for running the definitions that the kernel reasons about,
   - SHA-256, and
   - the 3-line printer `dimacs` in `K21/Encoder.lean`. `formula_wf` proves that every literal is
     nonzero and at most the number of variables in the header, so no clause is cut short.

The recorded hash covers everything `cake_lsr` read: `run_cases.py` writes one string to the formula
file, passes that file to `cake_lsr`, and hashes the same string (header, all clauses, three unit
clauses).

## What you do not have to trust

- `src/encode.py` and the meaning of its constraints: `sat_formula` proves that every decomposition in
  reduced form satisfies `formula c q`.
- The symmetry reduction, the 23 orbits and the 8,590 subcases: `reduction` proves that every flag of
  every decomposition can be moved to a listed subcase.
- The 23 coverage proofs of Step 3: completeness of the lists is proved in Lean.
- `make_tables.py` and its witness tables: the kernel checks every entry.
- CaDiCaL: its answers were checked by `cake_lsr`.

## How the proof goes

| File | Content |
|---|---|
| `Ico`, `Decomp` | The icosahedron; every point has degree 5 in its blocks and lies in exactly 4 blocks |
| `NormalForm` | Any flag `(v, b)` can be moved to `(0, B0)`: links `P0..P3`, antipode `6` |
| `ClassNumber` | `n(v,b)` is 0, 1 or 2 and does not depend on labels |
| `Symmetry`, `Group` | The group `H` acts on normal forms; `H` has order 4000 (`card_H`) |
| `TableB0` | 35,320 admissible blocks B0, each with an element of `H` that links it to one of the 23 |
| `TableB1` | 21,412 apex triples, each with an element of `H` fixing B0 that links it to a subcase |
| `Reduction` | The steps above combined, and blocks 4, 5, 6 sorted |
| `Encoder`, `Data` | The formulas |
| `Truth`, `Sound` | The meaning of the variables; each group of clauses holds |
| `WellFormed` | The formulas are well-formed DIMACS |
| `Main` | The three stages: cubes 0-4 exclude `n = 2`, then cubes 16-22 exclude `n = 0`, then cubes 5-15 exclude `n = 1` |

N3 in `src/encode.py` accepts equal rows, so `Sorted` uses `≤`, and no lemma about two blocks with the
same 12 points is needed.

## Running it

```
export PATH=$HOME/.elan/bin:$PATH
lake exe cache get            # once: downloads the compiled Mathlib, 8 GB on disk
lake build K21 dimacs         # about 1 minute, 4 GB of memory
lake env lean Check.lean      # statements and axioms
python3 check_hashes.py       # about 4 minutes with 12 processes; reads ../step3
./check_kernels.sh            # about 1 minute; needs systemd, which limits the memory
```

Logs of the last runs are in `logs/`.
