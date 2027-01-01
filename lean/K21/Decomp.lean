import K21.Ico

/-!
# Decompositions of `K_21` into 7 icosahedra

Basic facts: every vertex has 5 neighbours in each of its blocks, and lies in exactly 4 blocks.
-/

namespace K21
open Finset

/-- A decomposition of the complete graph on `Fin 21` into 7 icosahedra. `e b i` is the vertex of
`K_21` at position `i` of block `b`; every pair of vertices is an edge of exactly one block. -/
structure Dec where
  e : Fin 7 → Fin 12 → Fin 21
  inj : ∀ b, Function.Injective (e b)
  cov : ∀ u v, u ≠ v → ∃! b, ∃ i j, e b i = u ∧ e b j = v ∧ icoAdj i j = true

namespace Dec
variable (D : Dec) {b c : Fin 7} {u v w : Fin 21} {i j : Fin 12}

/-- `u` and `v` are joined in block `b`. -/
def Adj (b : Fin 7) (u v : Fin 21) : Prop :=
  ∃ i j, D.e b i = u ∧ D.e b j = v ∧ icoAdj i j = true

/-- `v` is a vertex of block `b`. -/
def Mem (b : Fin 7) (v : Fin 21) : Prop := ∃ i, D.e b i = v

instance : Decidable (D.Adj b u v) := by unfold Adj; infer_instance
instance : Decidable (D.Mem b v) := by unfold Mem; infer_instance

theorem adj_pos : D.Adj b (D.e b i) (D.e b j) ↔ icoAdj i j = true := by
  constructor
  · rintro ⟨i', j', hi, hj, h⟩
    rwa [D.inj b hi, D.inj b hj] at h
  · exact fun h => ⟨i, j, rfl, rfl, h⟩

variable {D}

theorem Adj.symm (h : D.Adj b u v) : D.Adj b v u := by
  obtain ⟨i, j, hi, hj, h⟩ := h
  exact ⟨j, i, hj, hi, by rwa [icoAdj_symm]⟩

theorem Adj.ne (h : D.Adj b u v) : u ≠ v := by
  rintro rfl
  obtain ⟨i, j, hi, hj, h⟩ := h
  obtain rfl := D.inj b (hi.trans hj.symm)
  simp [icoAdj_irrefl] at h

theorem Adj.mem_left (h : D.Adj b u v) : D.Mem b u := ⟨_, h.choose_spec.choose_spec.1⟩
theorem Adj.mem_right (h : D.Adj b u v) : D.Mem b v := h.symm.mem_left

/-- An edge determines its block. -/
theorem Adj.block_unique (h : D.Adj b u v) (h' : D.Adj c u v) : b = c :=
  (D.cov u v h.ne).unique h h'

variable (D)

theorem exists_block (h : u ≠ v) : ∃ b, D.Adj b u v := (D.cov u v h).exists

theorem mem_iff_exists_adj : D.Mem b v ↔ ∃ w, D.Adj b v w := by
  constructor
  · rintro ⟨i, rfl⟩
    have h : 0 < (univ.filter fun j => icoAdj i j = true).card := by rw [ico_degree]; norm_num
    obtain ⟨j, hj⟩ := card_pos.1 h
    exact ⟨D.e b j, D.adj_pos.2 (by simpa using hj)⟩
  · rintro ⟨w, hw⟩; exact hw.mem_left

/-- A vertex has 5 neighbours in each block that contains it. -/
theorem degree (h : D.Mem b v) : (univ.filter fun w => D.Adj b v w).card = 5 := by
  obtain ⟨i, rfl⟩ := h
  have : (univ.filter fun w => D.Adj b (D.e b i) w)
      = (univ.filter fun j => icoAdj i j = true).image (D.e b) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨i', j, hi, hj, h⟩
      exact ⟨j, by rwa [← D.inj b hi], hj⟩
    · rintro ⟨j, h, rfl⟩; exact D.adj_pos.2 h
  rw [this, card_image_of_injective _ (D.inj b), ico_degree]

theorem degree_zero (h : ¬ D.Mem b v) : (univ.filter fun w => D.Adj b v w).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun w _ hw => h hw.mem_left

/-- Every vertex lies in exactly 4 blocks. -/
theorem four_blocks (v : Fin 21) : (univ.filter fun b => D.Mem b v).card = 4 := by
  have h1 : ∑ b, (univ.filter fun w => D.Adj b v w).card = 20 := by
    rw [← card_biUnion]
    · have : univ.biUnion (fun b => univ.filter fun w => D.Adj b v w) = univ.erase v := by
        ext w
        simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_erase, and_true]
        constructor
        · rintro ⟨b, hb⟩; exact hb.ne.symm
        · intro h; exact D.exists_block (Ne.symm h)
      rw [this, card_erase_of_mem (mem_univ v)]; simp
    · intro b _ c _ hbc
      refine Finset.disjoint_left.2 fun w hw hw' => hbc ?_
      exact (mem_filter.1 hw).2.block_unique (mem_filter.1 hw').2
  have h2 : ∑ b, (univ.filter fun w => D.Adj b v w).card = ∑ b, if D.Mem b v then 5 else 0 :=
    sum_congr rfl fun b _ => by
      split_ifs with h
      exacts [D.degree h, D.degree_zero h]
  rw [h2, ← sum_filter, sum_const, smul_eq_mul] at h1
  omega

/-! ### Renaming points and blocks -/

theorem relabel_aux {e : Fin 12 → Fin 21} {α : Fin 12 → Fin 12} (σ : Equiv.Perm (Fin 21))
    (hadj : ∀ i j, icoAdj (α i) (α j) = icoAdj i j) (hinj : Function.Injective α) (u v : Fin 21) :
    (∃ i j, σ (e (α i)) = σ u ∧ σ (e (α j)) = σ v ∧ icoAdj i j = true) ↔
      ∃ i j, e i = u ∧ e j = v ∧ icoAdj i j = true := by
  constructor
  · rintro ⟨i, j, hi, hj, h⟩
    exact ⟨α i, α j, σ.injective hi, σ.injective hj, by rwa [hadj]⟩
  · rintro ⟨i, j, hi, hj, h⟩
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hinj i
    obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hinj j
    exact ⟨i, j, by rw [hi], by rw [hj], by rwa [hadj] at h⟩

/-- Rename points by `σ` and blocks by `π`. New block `c` lists its vertices in the order given by
the automorphism `α c` of the icosahedron. -/
def relabel (σ : Equiv.Perm (Fin 21)) (π : Equiv.Perm (Fin 7)) (α : Fin 7 → Fin 12 → Fin 12)
    (hadj : ∀ c i j, icoAdj (α c i) (α c j) = icoAdj i j)
    (hinj : ∀ c, Function.Injective (α c)) : Dec where
  e c i := σ (D.e (π.symm c) (α c i))
  inj c := σ.injective.comp ((D.inj _).comp (hinj c))
  cov u v h := by
    obtain ⟨u, rfl⟩ := σ.surjective u
    obtain ⟨v, rfl⟩ := σ.surjective v
    obtain ⟨b, hb, hu⟩ := D.cov u v (fun e => h (by rw [e]))
    refine ⟨π b, ?_, fun c hc => ?_⟩
    · exact (relabel_aux σ (hadj _) (hinj _) u v).2 (by simpa using hb)
    · rw [← hu (π.symm c) ((relabel_aux σ (hadj _) (hinj _) u v).1 hc)]; simp

/-- `D'` arises from `D` by renaming the points by `σ` and the blocks by `π`. -/
def Iso (D D' : Dec) (σ : Equiv.Perm (Fin 21)) (π : Equiv.Perm (Fin 7)) : Prop :=
  ∀ b u v, D'.Adj (π b) (σ u) (σ v) ↔ D.Adj b u v

theorem relabel_iso (σ π α hadj hinj) : Iso D (D.relabel σ π α hadj hinj) σ π := by
  intro b u v
  have := relabel_aux (e := D.e b) σ (hadj (π b)) (hinj (π b)) u v
  simpa [Adj, relabel] using this

variable {D} {D' : Dec} {σ : Equiv.Perm (Fin 21)} {π : Equiv.Perm (Fin 7)}

theorem Iso.mem (h : Iso D D' σ π) : D'.Mem (π b) (σ v) ↔ D.Mem b v := by
  rw [mem_iff_exists_adj, mem_iff_exists_adj]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := σ.surjective w
    exact ⟨w, (h _ _ _).1 hw⟩
  · rintro ⟨w, hw⟩; exact ⟨σ w, (h _ _ _).2 hw⟩

end Dec

/-! ### From graphs to `Dec` -/

theorem map_adj_iff {n : ℕ} (f : Fin 12 ↪ Fin n) (u v : Fin n) :
    (Icosahedron.map f).Adj u v ↔ ∃ i j, f i = u ∧ f j = v ∧ icoAdj i j = true := by
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩; exact ⟨i, j, hi, hj, hij⟩
  · rintro ⟨i, j, hi, hj, hij⟩; exact ⟨i, j, hij, hi, hj⟩

/-- A decomposition in the sense of `K21/Statement.lean` gives a `Dec`. -/
theorem Decomposes.exists_dec {G : Fin 7 → SimpleGraph (Fin 21)} (h : Decomposes G) :
    Nonempty Dec := by
  choose f hf using h.1
  have key : ∀ b u v, (G b).Adj u v ↔ ∃ i j, f b i = u ∧ f b j = v ∧ icoAdj i j = true := by
    intro b u v; rw [hf b, map_adj_iff]
  refine ⟨⟨fun b => f b, fun b => (f b).injective, fun u v huv => ?_⟩⟩
  simpa only [key] using h.2 u v huv

/-- Conversely a `Dec` is a decomposition, so nothing is lost by working with `Dec`. -/
theorem Dec.decomposes (D : Dec) :
    Decomposes fun b => Icosahedron.map (⟨D.e b, D.inj b⟩ : Fin 12 ↪ Fin 21) := by
  refine ⟨fun b => ⟨_, rfl⟩, fun u v huv => ?_⟩
  simp only [map_adj_iff]
  exact D.cov u v huv

end K21
