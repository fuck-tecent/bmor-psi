import Mathlib


theorem Conjectures.LogRank.MuProfile : (by
  classical
  exact
    ∀ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)),
    let h := fun v : V => ((B.filter (fun j => v.val j ≠ 0)).card : ℝ)
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    ∀ t : ℝ, ((Finset.range D).filter (fun i => μ i ≤ t)).card = R t) := by
  classical
  intro n V B h R μ D t
  have hmono : Monotone R := by
    intro x y hxy
    exact Submodule.finrank_mono (Submodule.span_mono
      (show {v : V | h v ≤ x} ⊆ {v : V | h v ≤ y} from fun v hv => le_trans hv hxy))
  have hfull : R B.card = D := by
    have hall : {v : V | h v ≤ B.card} = Set.univ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
    unfold R D
    rw [hall, Submodule.span_univ, finrank_top]
  have hle : R t ≤ D := Submodule.finrank_le _
  have he (i : ℕ) (hi : i < D) : μ i ≤ t ↔ i < R t := by
    have hex : ∃ r : ℕ, i < R r := ⟨B.card, by rwa [hfull]⟩
    have hleast : IsLeast {s : ℝ | i < R s} ((Nat.find hex : ℕ) : ℝ) := by
      refine ⟨Nat.find_spec hex, ?_⟩
      intro s hs
      have hs' : i < R s := hs
      have hn : 0 ≤ s := by
        by_contra! hneg
        have hz : {v : V | h v ≤ s} = ∅ := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false, not_le]
          exact hneg.trans_le (Nat.cast_nonneg _)
        unfold R at hs'
        rw [hz, Submodule.span_empty, finrank_bot] at hs'
        exact Nat.not_lt_zero _ hs'
      have hfloor : R s ≤ R (⌊s⌋₊ : ℝ) := by
        apply Submodule.finrank_mono
        apply Submodule.span_mono
        intro v hv
        change ((B.filter (fun j => v.val j ≠ 0)).card : ℝ) ≤ s at hv
        change ((B.filter (fun j => v.val j ≠ 0)).card : ℝ) ≤ (⌊s⌋₊ : ℝ)
        exact Nat.cast_le.mpr (Nat.le_floor hv)
      exact (Nat.cast_le.mpr (Nat.find_min' hex (hs'.trans_le hfloor))).trans (Nat.floor_le hn)
    unfold μ
    rw [hleast.csInf_eq]
    exact ⟨fun hlt => (Nat.find_spec hex).trans_le (hmono hlt), fun hlt => hleast.2 hlt⟩
  have hset : (Finset.range D).filter (fun i => μ i ≤ t) = Finset.range (R t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => (he i h.1).mp h.2, fun hi =>
      ⟨hi.trans_le hle, (he i (hi.trans_le hle)).mpr hi⟩⟩
  rw [hset, Finset.card_range]
