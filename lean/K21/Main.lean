import K21.Sound

/-!
# The main theorem

`K_21` cannot be decomposed into 7 icosahedra, provided that the 8,590 formulas
`formula c q` (`K21/Encoder.lean`, `K21/Data.lean`) are unsatisfiable. That is the only assumption;
it was established outside Lean by proofs checked with `cake_lsr`, see `TRUST.md`.
-/

namespace K21

/-- The classes of the cubes: 0-4 have class number 2, 5-15 have 1, and 16-22 have 0. -/
theorem cls_values : (List.finRange 23).map cls
    = [2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

/-- One step of the argument: if the class numbers of `D` satisfy the restrictions in the formulas
of the class of the flag `(v, b)`, then `D` contradicts one of these formulas. -/
theorem refute_flag (unsat : ∀ c, ∀ q ∈ subcases c, Unsat (formula c q)) (D : Dec) {b : Fin 7}
    {v : Fin 21} (hv : D.Mem b v)
    (h2 : D.n b v ≠ 2 → ∀ b v, D.Mem b v → D.n b v ≠ 2)
    (h0 : D.n b v = 1 → ∀ b v, D.Mem b v → D.n b v ≠ 0) : False := by
  obtain ⟨D', c, q, hm, hD', hc, hq, ha, hs⟩ := reduction D b v hv
  have hcls : cls c = D.n b v := (hD'.n_eq hc).symm.trans hm.n_eq
  refine unsat c q hq ⟨D'.truth, sat_formula hD' hc ha hs (fun h b' v' hv' => ?_)
    (fun h b' v' hv' => ?_)⟩
  · obtain ⟨b₀, v₀, hv₀, e⟩ := hm.exists_n b' v' hv'
    rw [e]; exact h2 (hcls ▸ h) b₀ v₀ hv₀
  · obtain ⟨b₀, v₀, hv₀, e⟩ := hm.exists_n b' v' hv'
    rw [e]; exact h0 (hcls ▸ h) b₀ v₀ hv₀

/-- **Main theorem.** If all 8,590 subcase formulas are unsatisfiable, then the edges of the complete
graph on 21 points cannot be partitioned into 7 icosahedra. -/
theorem k21_no_icosahedron_decomposition
    (unsat : ∀ c : Fin 23, ∀ q ∈ subcases c, Unsat (formula c q)) :
    ¬ ∃ G : Fin 7 → SimpleGraph (Fin 21), Decomposes G := by
  rintro ⟨G, hG⟩
  obtain ⟨D⟩ := hG.exists_dec
  -- stage 1, cubes 0-4 (no assumption on class numbers): no flag has class number 2
  have no2 : ∀ b v, D.Mem b v → D.n b v ≠ 2 := fun b v hv h =>
    refute_flag unsat D hv (fun h' => absurd h h') (by omega)
  -- stage 2, cubes 16-22 (class numbers 0 and 1 allowed): no flag has class number 0
  have no0 : ∀ b v, D.Mem b v → D.n b v ≠ 0 := fun b v hv h =>
    refute_flag unsat D hv (fun _ => no2) (by omega)
  -- stage 3, cubes 5-15 (only class number 1 allowed): there is no flag at all
  exact refute_flag unsat D (b := 0) ⟨0, rfl⟩ (fun _ => no2) (fun _ => no0)

end K21
