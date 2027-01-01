import K21.Encoder

/-!
# Writing the formulas out

`dimacs base c` writes the formula `base c`. `dimacs cube c from to` writes `formula c q` for the
subcases `q` number `from, ..., to - 1` of cube `c`, each preceded by a line
`case <number> <length in bytes>`. Used by `check_hashes.py`.
-/

open K21

/-- `formula c q` is `base c` with three more clauses, so `base c` is built only once below. -/
example (c : Fin 23) (q : Nat × Nat × Nat) : formula c q = base c ++ units q := rfl

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  match args with
  | ["base", c] =>
    let c : Fin 23 := Fin.ofNat 23 c.toNat!
    out.putStr (dimacs (nvars c) (base c))
  | ["cube", c, lo, hi] =>
    let c : Fin 23 := Fin.ofNat 23 c.toNat!
    let F := base c
    let qs := (subcases c).toArray
    for i in [lo.toNat!:min hi.toNat! qs.size] do
      let text := dimacs (nvars c) (F ++ units qs[i]!)
      out.putStr s!"case {i} {text.utf8ByteSize}\n"
      out.putStr text
  | _ => IO.eprintln "usage: dimacs base c | dimacs cube c from to"; return 1
  return 0
