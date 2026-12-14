import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.CoprimeDigits
import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Drop

namespace LargeBaseDigits
noncomputable section
open Finset Filter Maynard2019PrimesMissingDecimalDigit
open scoped Classical

def cutoffs (q k : ℕ) : HarmanCutoffs :=
  maynardDecimalCutoffs (max (q^k) (2^40)) (le_max_right _ _)

lemma cutoff_eq {q k : ℕ} (h : 2^40 ≤ q^k) :
    cutoffs q k = maynardDecimalCutoffs (q^k) h := by
  unfold cutoffs
  simp only [max_eq_left h]

theorem data_at_powers {q : ℕ} (hq : 1 < q) : SieveData q (cutoffs q) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  have hbig := ht.eventually (eventually_ge_atTop (2^40))
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [hbig] with k hk
    rw [cutoff_eq hk,maynardDecimalCutoffs_X]
  · filter_upwards [hbig] with k hk
    rw [cutoff_eq hk,maynardDecimalCutoffs_X]
    unfold maynardDecimalCutoffs
    apply maynardParamCutoffs_z2_pow5_le
    norm_num
  · filter_upwards [hbig] with k hk
    rw [cutoff_eq hk,maynardDecimalCutoffs_X]
    unfold maynardDecimalCutoffs
    apply maynardParamCutoffs_z6_le_rpow
    norm_num
  · filter_upwards [ht.eventually Cells.eventually_harmanDroppedModelSum_le] with k hk
    obtain ⟨h,hb⟩ := hk
    rw [cutoff_eq h, mul_div_assoc]
    exact hb

def SiftedBound (q m : ℕ) (T : HarmanCutoffs → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, |T (cutoffs q k) (discrepancy q m k)| ≤
    (localFactor q m / (4000 * Real.log q)) * ((m:ℝ)^k/k)

lemma sifted_bound_iff {q m : ℕ} (hq : 1 < q)
    (T : HarmanCutoffs → (ℕ → ℝ) → ℝ) :
    SiftedBound q m T ↔ residual q m (cutoffs q) T := by
  unfold SiftedBound residual targetScale
  simp_rw [main_scale hq]
  have e (k : ℕ) : (localFactor q m / (4000 * Real.log q)) * ((m:ℝ)^k/k) =
      1/4000 * (localFactor q m / Real.log q * (m:ℝ)^k / k) := by
    simp only [div_eq_mul_inv,mul_inv]
    ring
  simp only [e]

theorem sufficient
    (h : ∀ q m : ℕ, 16 ≤ q → Fine q m → 2 ≤ m → m ≤ q →
      SiftedBound q m harmanTypeISum ∧ SiftedBound q m harmanTypeIISum) :
    PrimeStatement := by
  obtain ⟨q₀,h16,hfine⟩ := fine_exists
  apply from_residuals h16
  intro q m hq hm hmq
  have hb := (hfine q m hq hm hmq).1
  obtain ⟨h1,h2⟩ := h q m (by omega) hb (lower_cutoff hb.base hm) hmq
  exact ⟨cutoffs q,data_at_powers hb.base,(sifted_bound_iff hb.base _).mp h1,
    (sifted_bound_iff hb.base _).mp h2⟩

end
end LargeBaseDigits
