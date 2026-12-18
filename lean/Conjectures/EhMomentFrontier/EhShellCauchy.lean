import Mathlib

theorem Conjectures.EhMomentFrontier.EhShellCauchy : (by
  classical
  exact ∀ {ι : Type*} (s : Finset ι) (z : ι → ℝ) (Q M : ℝ),
  (s.card:ℝ) ≤ Q → 0 ≤ Q → (∑ i ∈ s, z i^2) ≤ M →
  (∑ i ∈ s, z i)^2 ≤ Q*M) := by
  classical
  intro ι s z Q M hcard hQ hsum
  have hcs : (∑ i ∈ s, z i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, z i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hnn : 0 ≤ ∑ i ∈ s, z i ^ 2 :=
    Finset.sum_nonneg (fun i hi => sq_nonneg (z i))
  have hprod : (s.card : ℝ) * ∑ i ∈ s, z i ^ 2 ≤ Q * M :=
    mul_le_mul hcard hsum hnn hQ
  exact hcs.trans hprod
