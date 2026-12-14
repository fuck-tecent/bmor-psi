import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Correlation

open Finset
namespace Prime186Sharp
open Dwork.FKM
variable {p : ℕ} [Fact p.Prime]

/-- The map t ↦ A/t sends the excluded point -1 to the pole -A.
The other excluded point contributes Kl(0)² = 1 to the Laurent sum. -/
theorem correlation_eq {A B : ZMod p} (hA : A ≠ 0) :
    (∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then kl (A/t) * kl (B/(t+1)) else 0) =
    S ZMod.stdAddChar (-A) B ((-A)*B) - 1 := by
  rw [eq_sub_iff_add_eq, ← kl_at_pole]
  have ho : (∑ t : ZMod p, if t = 0 then (1:ℂ) else 0) = 1 := by simp
  conv => lhs; arg 2; rw [← ho]
  rw [← sum_add_distrib]
  refine Fintype.sum_equiv ((Equiv.inv (ZMod p)).trans (Equiv.mulLeft₀ A hA)) _ _ fun t => ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.mulLeft₀_apply, ← div_eq_mul_inv, conj_kl]
  by_cases ht : t = 0
  · subst t
    have hz : B + -A * B / ((0 : ZMod p) - -A) = 0 := by
      rw [zero_sub, neg_neg]
      field_simp
      ring
    simp only [div_zero, ne_eq, not_true_eq_false, false_and, ite_false, ite_true, zero_add,
      ite_eq_right (Ne.symm (neg_ne_zero.mpr hA)), hz, kl_zero]
    ring
  by_cases he : t = -1
  · subst t
    simp only [div_neg, div_one, ne_eq, not_true_eq_false, and_false, ite_false, ite_true,
      ite_eq_right ht, add_zero]
  have hx : A/t ≠ -A := by
    intro hx
    apply he
    apply mul_left_cancel₀ hA
    calc
      _ = -(-A * t) := by ring
      _ = _ := by rw [← (div_eq_iff ht).mp hx]; ring
  have hy : B/(t+1) = B + -A * B / (A/t - -A) := by
    have h1 : t + 1 ≠ 0 := by rwa [Ne, add_eq_zero_iff_eq_neg]
    rw [← sub_eq_iff_eq_add', eq_div_iff (sub_ne_zero.mpr hx)]
    field_simp
    ring
  rw [ite_eq_left ⟨ht,he⟩, ite_eq_right ht, add_zero, ite_eq_right hx, hy]

theorem remove_center {X : ℂ}
    (h : ‖(p : ℂ) * X + (p : ℂ) + (p : ℂ)^2‖ ≤ 6 * (p : ℝ)^(5/2 : ℝ)) :
    ‖X‖ ≤ 8 * (p : ℝ) * Real.sqrt p := by
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp' : (0:ℝ) < p := by linarith
  have hs : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr hp
  have he : (p:ℝ)^(5/2 : ℝ) = (p:ℝ)^2 * Real.sqrt p := by
    rw [show (5/2:ℝ) = 1 + 3/2 by norm_num, Real.rpow_add hp', Real.rpow_one, sqrt_times_prime]
    ring
  rw [he, add_assoc] at h
  have hn := norm_sub_le ((p:ℂ) * X + (p:ℂ) + (p:ℂ)^2) ((p:ℂ) + (p:ℂ)^2)
  rw [add_assoc, add_sub_cancel_right, norm_mul, Complex.norm_natCast] at hn
  have hn' := norm_add_le (p:ℂ) ((p:ℂ)^2)
  rw [norm_pow, Complex.norm_natCast] at hn'
  apply le_of_mul_le_mul_left _ hp'
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (p:ℝ))]

end Prime186Sharp
