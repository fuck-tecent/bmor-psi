import Conjectures.Goldbach.Ogp12SieveEven.SeATail
import Conjectures.Goldbach.Ogp12SieveShift.SsSConstants

/-!
The final comparison uses the Mertens normalization of Ogp12SieveShift.SsSeries
and the numerical constants of Ogp12SieveShift.SsSFinish. Only the finite ratio
tail needs a uniform bound when the shift is X.
-/
namespace Conjectures.Goldbach.Ogp12SieveEven_aux
open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open Ogp12FiPrimes_aux (primeIntegral)
noncomputable section

namespace Series

lemma ratio_tail :
    ∀ᶠ X : ℕ in atTop, ∀ I : Finset ℕ,
      (∀ p ∈ I, p.Prime ∧ ssZ X ≤ (p:ℝ)) → (∏ p ∈ I, ratio X p) ≤ 1.0001 := by
  let ε := Real.log 1.0001 / 2
  have he : 0 < ε := half_pos (Real.log_pos (by norm_num : (1:ℝ) < 1.0001))
  filter_upwards [eventually_gt_atTop 1,ssZ_top.eventually (eventually_ge_atTop 11),
    ssZ_top.eventually (eventually_ge_atTop (112/ε)), major_tail ε he] with X hx hz hs hm
  intro I hi
  have hz0 : 0 < ssZ X := by linarith
  have h1 := hm I fun p hp => (hi p hp).2
  have h2 : (∑ p ∈ I, if p ∣ X then 2 / ssZ X else 0) ≤ ε := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (exceptional_count hx hi) (by positivity :
      0 ≤ 2 / ssZ X)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hz0]
    rw [div_le_iff₀ he] at hs
    linarith only [hs]
  have hpos : 0 < ∏ p ∈ I, ratio X p :=
    prod_pos fun p hp => ratio_pos X (hi p hp).1
  rw [← Real.log_le_log_iff hpos (by norm_num : (0:ℝ) < 1.0001),
    Real.log_prod (fun p hp => (ratio_pos X (hi p hp).1).ne')]
  refine (sum_le_sum fun p hp => ratio_log hz (hi p hp).1 (hi p hp).2).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add h1 h2).trans_eq (add_halves _)

lemma series_upper :
    ∀ᶠ X : ℕ in atTop,
      ssS X ≤ 1.0001 * ∏ p ∈ ssPr (ssZ X), ratio X p := by
  filter_upwards [ratio_tail,eventually_gt_atTop 0] with X htail hx
  apply le_of_tendsto (ssRatio_lim (show (X : ℤ) ≠ 0 by omega)).2
  filter_upwards [eventually_ge_atTop ⌈ssZ X⌉₊] with N hN
  have hs : ssPr (ssZ X) ⊆ (range N).filter Nat.Prime := by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hm).trans_le hN),hl⟩
  change (∏ p ∈ (range N).filter Nat.Prime, ratio X p) ≤ _
  rw [← prod_sdiff hs]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ hp =>
    (ratio_pos X (mem_ssPr.mp hp).1).le)
  apply htail
  intro p hp
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  have hpr := (mem_filter.mp h1).2
  exact ⟨hpr,le_of_not_gt fun h => h2 (mem_ssPr.mpr ⟨hpr,h⟩)⟩

lemma mertens_lower :
    ∀ᶠ X : ℕ in atTop, 31.35*1.0001 ≤
      Real.log X * ∏ p ∈ ssPr (ssZ X), (1 - 1 / (p:ℝ)) := by
  have hL := (ChenMertens.mertens_third_asymptotic.comp ssZ_top).const_mul (56:ℝ)
  have ht : 31.35*1.0001 < 56 * Real.exp (-Real.eulerMascheroniConstant) := by
    linarith only [ss_exp_neg_gamma]
  filter_upwards [(tendsto_order.mp hL).1 _ ht,eventually_ge_atTop 1] with X hh hx
  change _ < 56 * (Real.log (ssZ X) * ∏ p ∈ ssPr (ssZ X), (1 - 1 / (p:ℝ))) at hh
  rw [← mul_assoc, show 56 * Real.log (ssZ X) = Real.log X by
    rw [ssZ,Real.log_rpow (by positivity : (0:ℝ) < X)]
    ring] at hh
  exact hh.le

end Series

open Series

lemma seSeries :
    ∀ᶠ X : ℕ in atTop, 31.35 * ssS (X:ℤ) ≤ Real.log X * ssV X (ssZ X) := by
  filter_upwards [series_upper,mertens_lower] with X hs hm
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 31.35)).trans
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hm (prod_nonneg fun _ hp =>
    (ratio_pos X (mem_ssPr.mp hp).1).le)).trans_eq ?_
  rw [mul_assoc, ← prod_mul_distrib, ssV]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have h1 : (1:ℝ) < p := Nat.one_lt_cast.mpr (mem_ssPr.mp hp).1.one_lt
  have h0 : 0 < 1 - 1 / (p : ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by linarith : (0 : ℝ) < p)).2 (by simpa using h1))
  exact mul_div_cancel₀ _ h0.ne'

lemma se_richert_scale (h : SsVolume) :
    ∀ᶠ X : ℕ in atTop, 5.27 * ssS (X:ℤ) * psi 1 * primeIntegral X / Real.log X ≤
      0.1682 * ssScale X X := by
  filter_upwards [seSeries,ssBase_pos h,ssLog.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with X hv hb hl hx
  have hs := (ssRatio_lim (show (X : ℤ) ≠ 0 by omega)).1
  rw [div_le_iff₀ hl, mul_assoc (5.27 * ssS X), ← ssBase, ssScale]
  linarith only [mul_le_mul_of_nonneg_right hv hb.le, mul_pos hs hb]

end
end Conjectures.Goldbach.Ogp12SieveEven_aux
