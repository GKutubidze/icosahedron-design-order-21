import K21.Encoder
import K21.Witness

/-!
# The finite tables: definitions

Points are natural numbers here, and the operations are written as `Nat.add`, `Nat.div`, ...
instead of `+`, `/`, ..., because Lean's kernel evaluates them faster in that form. Only core Lean
is used. What these functions mean is proved in `K21/Symmetry.lean` and `K21/Reduction.lean`.
-/

namespace K21

/-- Digit `i` of `n` in base 32. -/
def dig (n i : Nat) : Nat := Nat.land (Nat.shiftRight n (Nat.mul 5 i)) 31

/-- Bit number `21 u + v` of `M` is set. -/
def bit2 (M u v : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight M (Nat.add (Nat.mul 21 u) v)) 1) 1

/-- Position `k` of a pentagon after rotation by `r`, and reversal if `s = 1`. -/
def turn (r s k : Nat) : Nat :=
  cond (Nat.beq s 1) (Nat.mod (Nat.sub (Nat.add r 5) k) 5) (Nat.mod (Nat.add r k) 5)

/-- The effect of the same motion of the upper ring on the lower ring. -/
def turnLow (r s j : Nat) : Nat :=
  cond (Nat.beq s 1) (Nat.mod (Nat.sub (Nat.add r 4) j) 5) (Nat.mod (Nat.add r j) 5)

/-- The element of the group `H` with number `w < 4000`. Its digits `(r0, s0, s1, r2, s2, r3, s3, sw)`
say how the pentagons `P_0, ..., P_3` are turned and whether `P_2` and `P_3` are exchanged. -/
def symN (w x : Nat) : Nat :=
  cond (Nat.beq x 0) 0 <|
  cond (Nat.ble x 5) (Nat.add 1 (turn (Nat.mod w 5) (Nat.mod (Nat.div w 5) 2) (Nat.sub x 1))) <|
  cond (Nat.ble x 10) (Nat.add 6 (turn 0 (Nat.mod (Nat.div w 10) 2) (Nat.sub x 6))) <|
  cond (Nat.ble x 15)
    (Nat.add (cond (Nat.beq (Nat.mod (Nat.div w 2000) 2) 1) 16 11)
      (turn (Nat.mod (Nat.div w 20) 5) (Nat.mod (Nat.div w 100) 2) (Nat.sub x 11)))
    (Nat.add (cond (Nat.beq (Nat.mod (Nat.div w 2000) 2) 1) 11 16)
      (turn (Nat.mod (Nat.div w 200) 5) (Nat.mod (Nat.div w 1000) 2) (Nat.sub x 16)))

/-- The symmetry `w` moves the block B0 with lower ring `q` to the one with lower ring `q'`
(rings are packed in base 32). -/
def moves (w q q' : Nat) : Bool :=
  let ok := fun j => Nat.beq (symN w (dig q j))
    (dig q' (turnLow (Nat.mod w 5) (Nat.mod (Nat.div w 5) 2) j))
  ok 0 && (ok 1 && (ok 2 && (ok 3 && ok 4)))

/-- `chk size ok l n w`: the list `l` has `n` entries, and each of them passes the test `ok` with its
own base-`size` digit of `w`. -/
def chk {α : Type} (size : Nat) (ok : α → Nat → Bool) : List α → Nat → Nat → Bool
  | [], 0, _ => true
  | x :: l, n + 1, w => ok x (Nat.mod w size) && chk size ok l n (Nat.div w size)
  | _, _, _ => false

theorem chk_sound {α : Type} {size : Nat} {ok : α → Nat → Bool} {l : List α} {n w : Nat}
    (h : chk size ok l n w = true) : l.length = n ∧ ∀ x ∈ l, ∃ d, ok x d = true := by
  induction l generalizing n w with
  | nil => cases n <;> simp_all [chk]
  | cons y l ih =>
    cases n with
    | zero => simp [chk] at h
    | succ n =>
      simp only [chk, Bool.and_eq_true] at h
      refine ⟨by simp [(ih h.2).1], fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, h.1⟩
      · exact (ih h.2).2 x hx

/-- The pairs of points that are equal or consecutive on one of the pentagons `P_1, P_2, P_3`, in
both orders, as bits `21 u + v`. -/
def pentMask : Nat := 0x190000e0000380000e000130000064000380000e0000380004c0000190000e0000380000e00013000004000010000040000100000400001

/-- A ring `q0, ..., q4` as one number in base 32. -/
def pack (q : List Nat) : Nat := q.foldr (fun a n => Nat.add a (Nat.mul 32 n)) 0

/-! ### Blocks B0 -/

/-- The points that can lie on the lower ring of B0. -/
def ringPts : List Nat := [8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

/-- `u` and `v` can be consecutive on the lower ring of B0. -/
def nx (u v : Nat) : Bool := not (bit2 pentMask u v)

/-- `u` and `v` are different. -/
def ne (u v : Nat) : Bool := not (Nat.beq u v)

/-- All admissible lower rings `(a, b, c, d, e)` of B0 with the given `a`, in lexicographic order. -/
def rings (a : Nat) : List (Nat × Nat × Nat × Nat) :=
  (ringPts.filter fun b => nx a b).flatMap fun b =>
    (ringPts.filter fun c => ne c a && nx b c).flatMap fun c =>
      (ringPts.filter fun d => ne d a && (ne d b && nx c d)).flatMap fun d =>
        (ringPts.filter fun e => ne e b && (ne e c && (nx d e && nx e a))).map fun e => (b, c, d, e)

/-- The symmetry `n % 4096` moves the representative of cube `n / 4096` to the ring `(a,b,c,d,e)`. -/
def okB0 (a : Nat) : Nat × Nat × Nat × Nat → Nat → Bool
  | (b, c, d, e), n =>
    Nat.ble (Nat.div n 4096) 22 && moves (Nat.mod n 4096)
      (Nat.mod (Nat.shiftRight repPack (Nat.mul 25 (Nat.div n 4096))) 33554432)
      (Nat.add a (Nat.mul 32 (Nat.add b (Nat.mul 32 (Nat.add c (Nat.mul 32 (Nat.add d (Nat.mul 32 e))))))))

/-! ### Apex triples in B1 -/

/-- The points that can be apexes of pentagon edges in B1. -/
def apexPts : List Nat := [1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

/-- `pentMask`, and the edges of the block B0 with lower ring `q`. -/
def badMask (q : List Nat) : Nat :=
  (Enc.b0Edges q).foldr (fun (u, v) M => Nat.lor (Nat.lor M (Nat.shiftLeft 1 (Nat.add (Nat.mul 21 u) v)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 21 v) u))) pentMask

/-- All apex triples that satisfy the local conditions; `M` marks the forbidden edges. -/
def apexes (M : Nat) : List (Nat × Nat × Nat) :=
  let free := fun u v => not (bit2 M u v)
  (apexPts.filter fun a => free 7 a && free 8 a).flatMap fun a =>
    (apexPts.filter fun b => ne b a && (free 8 b && (free 9 b && free b a))).flatMap fun b =>
      (apexPts.filter fun d => ne d a && (ne d b && (free 9 d && (free 10 d && free d b)))).map
        fun d => (a, b, d)

/-- Entry `i` of a packed list of triples, 15 bits each. -/
def entry (P i : Nat) : Nat × Nat × Nat :=
  let n := Nat.shiftRight P (Nat.mul 15 i)
  (dig n 0, dig n 1, dig n 2)

/-- The symmetry `n % 4096` fixes the block B0 with the packed lower ring `q`, and moves entry
`n / 4096` of the packed list `P` of subcases to the triple `(a, b, d)`. -/
def okB1 (q P len : Nat) : Nat × Nat × Nat → Nat → Bool
  | (a, b, d), n =>
    Nat.blt (Nat.div n 4096) len && (moves (Nat.mod n 4096) q q &&
      cond (Nat.beq (Nat.mod (Nat.div (Nat.mod n 4096) 10) 2) 1)
        (match entry P (Nat.div n 4096) with
          | (a', b', d') => Nat.beq (symN (Nat.mod n 4096) a') d &&
              (Nat.beq (symN (Nat.mod n 4096) b') b && Nat.beq (symN (Nat.mod n 4096) d') a))
        (match entry P (Nat.div n 4096) with
          | (a', b', d') => Nat.beq (symN (Nat.mod n 4096) a') a &&
              (Nat.beq (symN (Nat.mod n 4096) b') b && Nat.beq (symN (Nat.mod n 4096) d') d)))

end K21
