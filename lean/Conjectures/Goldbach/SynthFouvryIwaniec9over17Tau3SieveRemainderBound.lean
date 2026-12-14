import Mathlib

theorem Conjectures.Goldbach.SynthFouvryIwaniec9over17Tau3SieveRemainderBound : (letI := Classical.propDecidable;
∀ (X Q_max : ℕ) (A C₁ C₂ : ℝ) (lam E : ℕ → ℝ),
  16 ≤ X → 1 ≤ Q_max → 0 < A → 0 ≤ C₁ → 0 ≤ C₂ →
  (∀ q ∈ Finset.Icc 1 Q_max, |lam q| ≤ (∑ d ∈ q.divisors, (d.divisors.card : ℝ))) →
  (∑ q ∈ Finset.Icc 1 Q_max, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) ^ 2) ≤
    C₁ * (Q_max : ℝ) * ((Real.log (X : ℝ)) ^ (8 : ℝ)) →
  (∑ q ∈ Finset.Icc 1 Q_max, (E q) ^ 2) ≤
    C₂ * ((X : ℝ) ^ 2) / ((Q_max : ℝ) * ((Real.log (X : ℝ)) ^ (2 * A + 8))) →
  |∑ q ∈ Finset.Icc 1 Q_max, lam q * E q| ^ 2 ≤
    C₁ * C₂ * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-(2 * A)))) := by
  classical
  intro X Q_max A C₁ C₂ lam E hX hQ hA hC₁ hC₂ hlam hdiv hE
  have hQpos : (0 : ℝ) < Q_max := by exact_mod_cast (by omega : 0 < Q_max)
  have hlog : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < X)
  have hpow : 0 < (Real.log (X : ℝ)) ^ (2 * A + 8) := Real.rpow_pos_of_pos hlog _
  have hlam2 : (∑ q ∈ Finset.Icc 1 Q_max, (lam q) ^ 2) ≤
      C₁ * (Q_max : ℝ) * ((Real.log (X : ℝ)) ^ (8 : ℝ)) := by
    apply le_trans (Finset.sum_le_sum fun q hq => ?_) hdiv
    have ht : 0 ≤ (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) := by positivity
    have ha := hlam q hq
    have hab := abs_nonneg (lam q)
    nlinarith [sq_abs (lam q)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q_max) lam E
  have hnonneg : 0 ≤ (∑ q ∈ Finset.Icc 1 Q_max, (E q) ^ 2) := by positivity
  have hbound :
      (∑ q ∈ Finset.Icc 1 Q_max, (lam q) ^ 2) *
        (∑ q ∈ Finset.Icc 1 Q_max, (E q) ^ 2) ≤
      (C₁ * (Q_max : ℝ) * ((Real.log (X : ℝ)) ^ (8 : ℝ))) *
        (C₂ * ((X : ℝ) ^ 2) / ((Q_max : ℝ) * ((Real.log (X : ℝ)) ^ (2 * A + 8)))) := by
    exact mul_le_mul hlam2 hE hnonneg (by positivity)
  have hrpow : (Real.log (X : ℝ)) ^ (8 : ℝ) /
      (Real.log (X : ℝ)) ^ (2 * A + 8) =
      (Real.log (X : ℝ)) ^ (-(2 * A)) := by
    rw [← Real.rpow_sub hlog]
    congr 1
    ring
  have halgebra :
      (C₁ * (Q_max : ℝ) * ((Real.log (X : ℝ)) ^ (8 : ℝ))) *
        (C₂ * ((X : ℝ) ^ 2) / ((Q_max : ℝ) * ((Real.log (X : ℝ)) ^ (2 * A + 8)))) =
      C₁ * C₂ * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-(2 * A))) := by
    rw [← hrpow]
    field_simp
    <;> ring
  rw [sq_abs]
  exact le_trans hcs (le_trans hbound (le_of_eq halgebra))
