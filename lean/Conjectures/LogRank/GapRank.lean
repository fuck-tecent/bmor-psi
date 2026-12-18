import Mathlib

private lemma GapRank_key (m : ℕ) (C : Submodule ℝ (Fin m → ℝ)) (a : ℕ)
    (hC : ∀ c ∈ C, c ≠ 0 → a ≤ (Finset.univ.filter (fun i => c i ≠ 0)).card)
    (S : Finset (Fin m)) (hS : ∀ c ∈ C, ∀ i, c i ≠ 0 → i ∈ S)
    (hk : 1 ≤ Module.finrank ℝ C) : a + Module.finrank ℝ C - 1 ≤ S.card := by
  classical
  obtain ⟨Z, hZS, hZc⟩ := Finset.exists_subset_card_eq
    (show min (Module.finrank ℝ C - 1) S.card ≤ S.card from min_le_right _ _)
  let f : C →ₗ[ℝ] (Z → ℝ) := (LinearMap.funLeft ℝ ℝ (fun z : Z => (z : Fin m))).comp C.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank ℝ (LinearMap.range f) ≤ Z.card := by
    have := Submodule.finrank_le (LinearMap.range f)
    simpa using this
  have hZ' : Z.card ≤ Module.finrank ℝ C - 1 := hZc ▸ min_le_left _ _
  have h3 : LinearMap.ker f ≠ ⊥ := by
    intro h
    rw [h, finrank_bot, add_zero] at h1
    rw [h1] at h2
    clear_value f
    omega
  obtain ⟨x, hck, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  obtain ⟨c, hcC⟩ := x
  have hc0 : c ≠ 0 := by
    intro h
    apply hne
    exact Subtype.ext h
  have hcZ : ∀ i ∈ Z, c i = 0 := by
    intro i hi
    have := congrFun (LinearMap.mem_ker.mp hck) ⟨i, hi⟩
    simpa [f] using this
  have hsub : Finset.univ.filter (fun i => c i ≠ 0) ⊆ S \ Z := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    exact Finset.mem_sdiff.mpr ⟨hS c hcC i hi', fun hz => hi' (hcZ i hz)⟩
  have h4 := hC c hcC hc0
  have hpos : 0 < (Finset.univ.filter (fun i => c i ≠ 0)).card := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have h5 := Finset.card_le_card hsub
  have h6 := Finset.card_sdiff_of_subset hZS
  clear h1 h2 h3 hck hne hcZ
  clear_value f
  clear f
  omega

private lemma GapRank_rank_ne (m n : ℕ) (T : Matrix (Fin m) (Fin n) ℝ) (hT : T ≠ 0) :
    T.rank ≠ 0 := by
  intro h
  apply hT
  have h2 : Module.finrank ℝ (LinearMap.range T.mulVecLin) = 0 := h
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h2
  ext i j
  have := congrFun (LinearMap.congr_fun h2 (Pi.single j 1)) i
  simpa using this

private lemma GapRank_core (m n : ℕ) (T : Matrix (Fin m) (Fin n) ℝ)
    (U : Submodule ℝ (Fin m → ℝ)) (V : Submodule ℝ (Fin n → ℝ)) (a b : ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 → a ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card)
    (hV : ∀ u ∈ V, u ≠ 0 → b ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card)
    (hcol : ∀ j, (fun i => T i j) ∈ U) (hrow : ∀ i, (fun j => T i j) ∈ V)
    (hT : T ≠ 0) :
    (a + T.rank - 1) * b ≤ ∑ i, (Finset.univ.filter (fun j => T i j ≠ 0)).card := by
  classical
  let R := Finset.univ.filter (fun i => (fun j => T i j) ≠ 0)
  have hmem : ∀ c ∈ LinearMap.range T.mulVecLin, c ∈ U := by
    rintro c ⟨x, rfl⟩
    have : T.mulVecLin x = ∑ j, x j • (fun i => T i j) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [this]
    exact U.sum_mem fun j _ => U.smul_mem _ (hcol j)
  have hk : 1 ≤ Module.finrank ℝ (LinearMap.range T.mulVecLin) := by
    have : T.rank ≠ 0 := GapRank_rank_ne _ _ T hT
    have h2 : T.rank = Module.finrank ℝ (LinearMap.range T.mulVecLin) := rfl
    omega
  have key := GapRank_key m (LinearMap.range T.mulVecLin) a
    (fun c hc => hU c (hmem c hc)) R (by
      rintro c ⟨x, rfl⟩ i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hi ?_⟩
      have : ∀ j, T i j = 0 := fun j => congrFun h0 j
      simp [Matrix.mulVec, dotProduct, this]) hk
  have h2 : T.rank = Module.finrank ℝ (LinearMap.range T.mulVecLin) := rfl
  rw [← h2] at key
  calc (a + T.rank - 1) * b ≤ R.card * b := Nat.mul_le_mul_right _ key
    _ = ∑ _s ∈ R, b := by simp
    _ ≤ ∑ s ∈ R, (Finset.univ.filter (fun j => T s j ≠ 0)).card := by
      apply Finset.sum_le_sum
      intro s hs
      exact hV _ (hrow s) (Finset.mem_filter.mp hs).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ R)

theorem Conjectures.LogRank.GapRank : (by
  classical
  exact
    ∀ (m n : ℕ) (U : Submodule ℝ (Fin m → ℝ)) (V : Submodule ℝ (Fin n → ℝ)),
    let W := Submodule.span ℝ {w : Fin m × Fin n → ℝ | ∃ u ∈ U, ∃ v ∈ V, w = fun p => u p.1 * v p.2}
    ∀ a b : ℕ, (∀ u ∈ U, u ≠ 0 → a ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card) → (∀ u ∈ V, u ≠ 0 → b ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card) →
    0 < a → 0 < b → ∀ w ∈ W, w ≠ 0 →
    let T : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => w (i,j))
    a*b + (T.rank - 1)*max a b ≤ (Finset.univ.filter (fun i => w i ≠ 0)).card) := by
  classical
  intro m n U V W a b ha hb ha0 hb0 w hw hne T
  have slices : (∀ j, (fun i => w (i,j)) ∈ U) ∧ (∀ i, (fun j => w (i,j)) ∈ V) := by
    clear hne
    induction hw using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨u,hu,v,hv,rfl⟩ := hf
      constructor
      · intro j
        rw [show (fun i => u i * v j) = v j • u from funext fun i => mul_comm _ _]
        exact U.smul_mem _ hu
      · intro i
        exact V.smul_mem (u i) hv
    | zero => exact ⟨fun _ => U.zero_mem, fun _ => V.zero_mem⟩
    | add x y _ _ hx hy =>
      exact ⟨fun j => U.add_mem (hx.1 j) (hy.1 j), fun i => V.add_mem (hx.2 i) (hy.2 i)⟩
    | smul r x _ hx =>
      exact ⟨fun j => U.smul_mem r (hx.1 j), fun i => V.smul_mem r (hx.2 i)⟩
  have hT : T ≠ 0 := by
    intro h
    apply hne
    ext ⟨i, j⟩
    exact congrFun (congrFun h i) j
  have hTt : T.transpose ≠ 0 := by
    intro h
    apply hT
    ext i j
    exact congrFun (congrFun h j) i
  have h1 := GapRank_core m n T U V a b ha hb slices.1 slices.2 hT
  have h2 := GapRank_core n m T.transpose V U b a hb ha slices.2 slices.1 hTt
  rw [Matrix.rank_transpose] at h2
  have hk : T.rank ≠ 0 := GapRank_rank_ne _ _ T hT
  have e1 : ∑ i, (Finset.univ.filter (fun j => T i j ≠ 0)).card
      = (Finset.univ.filter (fun i => w i ≠ 0)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : w (i, j) = 0 <;> simp [T, h]
  have e2 : ∑ j, (Finset.univ.filter (fun i => T.transpose j i ≠ 0)).card
      = (Finset.univ.filter (fun i => w i ≠ 0)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : w (j, i) = 0 <;> simp [T, h]
  rw [e1] at h1
  rw [e2] at h2
  generalize (Finset.univ.filter (fun i => w i ≠ 0)).card = N at h1 h2 ⊢
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [hk'] at h1 h2 ⊢
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h1 h2 ⊢
  have h1' : (a + k) * b ≤ N := by simpa [Nat.add_assoc] using h1
  have h2' : (b + k) * a ≤ N := by simpa [Nat.add_assoc] using h2
  rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

