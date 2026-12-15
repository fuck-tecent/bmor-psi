import Conjectures.Goldbach.Anon16Fermat5p43.Bounds
import Conjectures.Goldbach.Anon16Fermat5p43.Fields

noncomputable section
open NumberField Ideal IsDedekindDomain Fermat529.Certificate Fermat543.Bounds
open scoped Real nonZeroDivisors

namespace Fermat543.C43

theorem log_bound : Real.log |(discr K : ℝ)| ≤ 191 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
  have h : |(discr K : ℝ)| ≤ 43^43 * 2^42 := by exact_mod_cast discr_bound
  rw [show (191:ℝ) = (↑(191:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply h.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 191)
  norm_num

theorem least_bound (P : (Ideal (𝓞 K))⁰) (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ 102400 := by
  refine least43 (by decide) 191 field_degree log_bound ?_ h
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem no_two_of_relations
    (hr : ∀ P : (Ideal (𝓞 K))⁰, Prime (P:Ideal (𝓞 K)) →
      absNorm (P : Ideal (𝓞 K)) ≤ 102400 → Relation P) :
    ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1 :=
  noTwo least_bound hr

end Fermat543.C43

namespace Fermat543.D43

theorem log_bound : Real.log |(discr K : ℝ)| ≤ 259 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
  have h : |(discr K : ℝ)| ≤ 43^43 * 10^42 := by exact_mod_cast discr_bound
  rw [show (259:ℝ) = (↑(259:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply h.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 259)
  rw [show (259:ℕ) = 130+129 from rfl, pow_add]
  norm_num

theorem least_bound (P : (Ideal (𝓞 K))⁰) (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ 211600 := by
  refine least43 (by decide) 259 field_degree log_bound ?_ h
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem no_two_of_relations
    (hr : ∀ P : (Ideal (𝓞 K))⁰, Prime (P:Ideal (𝓞 K)) →
      absNorm (P : Ideal (𝓞 K)) ≤ 211600 → Relation P) :
    ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1 :=
  noTwo least_bound hr

end Fermat543.D43
end
