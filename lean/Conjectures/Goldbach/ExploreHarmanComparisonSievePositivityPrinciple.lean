import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

theorem Conjectures.Goldbach.ExploreHarmanComparisonSievePositivityPrinciple : (letI := Classical.propDecidable;
∀ (I_asymp I_pos I_neg : Finset ℕ) (κ S_A S_B : ℝ) (s a b η : ℕ → ℝ),
  0 ≤ κ →
  (∀ i ∈ I_asymp, |s i| ≤ 1) →
  (∀ i ∈ I_pos, 0 ≤ a i) →
  S_A = (∑ i ∈ I_asymp, s i * a i) + (∑ i ∈ I_pos, a i) - (∑ i ∈ I_neg, a i) →
  S_B = (∑ i ∈ I_asymp, s i * b i) + (∑ i ∈ I_pos, b i) - (∑ i ∈ I_neg, b i) →
  (∀ i ∈ I_asymp, |a i - κ * b i| ≤ η i) →
  (∀ i ∈ I_neg, a i ≤ κ * b i + η i) →
  κ * (S_B - ∑ i ∈ I_pos, b i) - (∑ i ∈ I_asymp, η i) - (∑ i ∈ I_neg, η i) ≤ S_A) := by
  classical
  intro I_asymp I_pos I_neg κ S_A S_B s a b η hκ hs ha hA hB he hn
  have hpoint : ∀ i ∈ I_asymp, κ * (s i * b i) - η i ≤ s i * a i := by
    intro i hi
    have hab : |s i * (a i - κ * b i)| ≤ η i := by
      rw [abs_mul]
      calc
        |s i| * |a i - κ * b i| ≤ 1 * |a i - κ * b i| :=
          mul_le_mul_of_nonneg_right (hs i hi) (abs_nonneg _)
        _ ≤ η i := by simpa only [one_mul] using he i hi
    have hlo := (abs_le.mp hab).1
    nlinarith
  have hsum := Finset.sum_le_sum hpoint
  have hneg := Finset.sum_le_sum hn
  have hpos : 0 ≤ ∑ i ∈ I_pos, a i := Finset.sum_nonneg ha
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum hneg
  rw [hA, hB]
  nlinarith
