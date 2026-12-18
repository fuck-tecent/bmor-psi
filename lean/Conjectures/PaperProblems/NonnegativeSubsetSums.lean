import Conjectures.PaperProblems.NonnegativeSubsetSums.SmallSizes

theorem Conjectures.PaperProblems.NonnegativeSubsetSums : (by
  classical
  exact
    ∀ k n : ℕ, 0 < k → 4*k ≤ n → ∀ x : Fin n → ℝ,
      (∑ i, x i) = 0 →
      Nat.choose (n-1) (k-1) ≤
        ((Finset.univ : Finset (Fin n)).powerset.filter
          (fun S => S.card = k ∧ 0 ≤ ∑ i ∈ S, x i)).card) := by
  classical
  intro k n hk hn x hx
  have heq :
      MMSProof.nonnegSets x k = (Finset.univ : Finset (Fin n)).powerset.filter
        (fun S => S.card = k ∧ 0 ≤ ∑ i ∈ S, x i) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · intro h
      obtain ⟨hmem, hsum⟩ := Finset.mem_filter.mp h
      exact ⟨(Finset.mem_powersetCard.mp hmem).2, hsum⟩
    · rintro ⟨hcard, hsum⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hsum⟩
  rw [← heq]
  exact MMSProof.mms_all n k hk hn x hx.ge
