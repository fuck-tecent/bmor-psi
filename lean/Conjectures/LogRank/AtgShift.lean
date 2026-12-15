import Mathlib

theorem Conjectures.LogRank.AtgShift : (by
  classical
  exact
    ∀ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)),
    let h := fun (q : Fin n → ℝ) (v : V) => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun (q : Fin n → ℝ) (t : ℝ) => Module.finrank ℝ (Submodule.span ℝ {v : V | h q v ≤ t})
    let μ := fun (q : Fin n → ℝ) (i : ℕ) => sInf {t : ℝ | i < R q t}
    let D := Module.finrank ℝ V
    ∀ p q : Fin n → ℝ, (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) →
    ∀ t : ℝ, R p t ≤ R q (t + (∑ j ∈ B, |p j - q j|))) := by
  classical
  intro n V B h R μ D p q _ _ t
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  intro v hv
  change h p v ≤ t at hv
  change h q v ≤ _
  let S := B.filter (fun j => v.val j ≠ 0)
  calc
    h q v ≤ ∑ j ∈ S, (p j + |p j - q j|) := by
      apply Finset.sum_le_sum
      intro j _
      linarith [neg_le_abs (p j - q j)]
    _ = h p v + ∑ j ∈ S, |p j - q j| := Finset.sum_add_distrib
    _ ≤ _ := add_le_add hv (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ B) (fun j _ _ => abs_nonneg _))
