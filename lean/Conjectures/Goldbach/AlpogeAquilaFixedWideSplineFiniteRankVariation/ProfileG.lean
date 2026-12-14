import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ProfileDerivative
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Curvature
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.TightLocalError

section

noncomputable section

open Set MeasureTheory
open AquilaSpline.SourceSpline

namespace AquilaSpline
namespace FiniteWideG

def cIntG : Fin 29 → ℤ :=
  ![4318, 4218, 4562, 4133, 3209, 2167, 1250, 564, 117, -134, -248, -279, -265,
    -231, -189, -149, -113, -85, -67, -62, -76, -113, -177, -262, -355, -426, -439, -361, -507]

def cCoeffG : Fin 29 → ℝ :=
  ![4318, 4218, 4562, 4133, 3209, 2167, 1250, 564, 117, -134, -248, -279, -265,
    -231, -189, -149, -113, -85, -67, -62, -76, -113, -177, -262, -355, -426, -439, -361, -507]

theorem cCoeffG_eq_cast (i : Fin 29) : cCoeffG i = (cIntG i : ℝ) := by
  fin_cases i <;> norm_num [cCoeffG, cIntG]

def qSplineG (z : ℝ) : ℝ :=
  ∑ i : Fin 29, cCoeffG i / 20000 *
    ((max 0 (1 + (i.val : ℝ) / 2 - z)) ^ 2 -
     (max 0 (1 / 2 + (i.val : ℝ) / 2 - z)) ^ 2)

def gFrozen (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then -(qSplineG (5000 * (1 / 2 - t))) / 5000 else qSplineG (5000 * (t - 1 / 2)) / 5000

abbrev JumpIndexG := Fin 30 × Bool

def placeNumG (j : Fin 30) : ℤ := (j.val : ℤ) + 1

def changeNumG : Fin 30 → ℤ :=
  ![4318, -100, 344, -429, -924, -1042, -917, -686, -447, -251, -114, -31, 14, 34, 42,
    40, 36, 28, 18, 5, -14, -37, -64, -85, -93, -71, -13, 78, -146, 507]

def cLeftG (j : Fin 30) : ℤ :=
  if h : j.val < 29 then cIntG ⟨j.val, h⟩ else 0

def cRightG (j : Fin 30) : ℤ :=
  if h : 0 < j.val then cIntG ⟨j.val - 1, by omega⟩ else 0

theorem changeNumG_eq_diff (j : Fin 30) : changeNumG j = cLeftG j - cRightG j := by
  revert j; decide

theorem changeNumG_sum : ∑ j : Fin 30, changeNumG j = 0 := by decide

theorem changeNumG_sq_sum : ∑ j : Fin 30, changeNumG j * (placeNumG j) ^ 2 = 0 := by decide

def signedPlaceG (i : JumpIndexG) : ℤ :=
  if i.2 then placeNumG i.1 else -placeNumG i.1

def placeG (i : JumpIndexG) : ℝ := (signedPlaceG i : ℝ) / 2

def changeG (i : JumpIndexG) : ℝ := (changeNumG i.1 : ℝ) / 10000

def G (y : ℝ) : ℝ := ∑ i : JumpIndexG, (changeG i / 2) * max (y - placeG i) 0 ^ 2

def G1 (x : ℝ) : ℝ := ∑ i : JumpIndexG, changeG i * max (x - placeG i) 0

def G2 (x : ℝ) : ℝ := ∑ i : JumpIndexG, changeG i * (if placeG i < x then 1 else 0)

def profileG (x : ℝ) : ℝ := Fit.physical G x

theorem placeG_range (i : JumpIndexG) : -15 ≤ placeG i ∧ placeG i ≤ 15 := by
  have h1 : (1 : ℤ) ≤ placeNumG i.1 := by unfold placeNumG; omega
  have h2 : placeNumG i.1 ≤ 30 := by unfold placeNumG; omega
  have hr1 : (1 : ℝ) ≤ (placeNumG i.1 : ℝ) := by exact_mod_cast h1
  have hr2 : (placeNumG i.1 : ℝ) ≤ 30 := by exact_mod_cast h2
  rcases i with ⟨j, b⟩
  cases b <;> simp only [placeG, signedPlaceG, Bool.false_eq_true, ite_true, ite_false, Int.cast_neg] <;>
    constructor <;> linarith

theorem placeNumG_pos (j : Fin 30) : (0 : ℝ) < (placeNumG j : ℝ) / 2 := by
  have h : (1 : ℤ) ≤ placeNumG j := by unfold placeNumG; omega
  have hr : (1 : ℝ) ≤ (placeNumG j : ℝ) := by exact_mod_cast h
  linarith

theorem changeG_sum : ∑ i : JumpIndexG, changeG i = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, changeG]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Int.cast_sum, changeNumG_sum]
  norm_num

theorem changeG_place_sum : ∑ i : JumpIndexG, changeG i * placeG i = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro j _
  simp only [Fintype.sum_bool, changeG, placeG, signedPlaceG, Bool.false_eq_true, ite_true, ite_false,
    Int.cast_neg]
  ring

theorem G_odd (y : ℝ) : G (-y) = -G y := by
  have hsum : G y + G (-y) = 0 := by
    unfold G
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    have hterm (j : Fin 30) :
        (∑ b : Bool, (changeG (j, b) / 2) * max (y - placeG (j, b)) 0 ^ 2) +
        (∑ b : Bool, (changeG (j, b) / 2) * max (-y - placeG (j, b)) 0 ^ 2) =
        ((changeNumG j : ℝ) / 10000) * y ^ 2 +
          ((changeNumG j * (placeNumG j) ^ 2 : ℤ) : ℝ) / 40000 := by
      simp only [Fintype.sum_bool, changeG, placeG, signedPlaceG, Bool.false_eq_true,
        ite_true, ite_false, Int.cast_neg, sub_neg_eq_add]
      set p : ℝ := (placeNumG j : ℝ) / 2
      have h1 := Fit.mirror_square (y - p)
      have h2 := Fit.mirror_square (y + p)
      rw [show -(y - p) = -y + p by ring] at h1
      rw [show -(y + p) = -y - p by ring] at h2
      push_cast
      dsimp only [p] at h1 h2 ⊢
      simp only [neg_div, sub_neg_eq_add] at *
      rw [h1, h2]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div,
      ← Int.cast_sum, ← Int.cast_sum, changeNumG_sum, changeNumG_sq_sum]
    norm_num
  linarith

theorem G_hinges_rev (y : ℝ) : G y = ∑ i : JumpIndexG, (-changeG i / 2) * max (placeG i - y) 0 ^ 2 := by
  rw [← neg_neg (G y), ← G_odd, G]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool, changeG, placeG, signedPlaceG, Bool.false_eq_true,
    ite_true, ite_false, Int.cast_neg]
  rw [show -y - (-(placeNumG j : ℝ)) / 2 = (placeNumG j : ℝ) / 2 - y by ring,
    show -y - (placeNumG j : ℝ) / 2 = (-(placeNumG j : ℝ)) / 2 - y by ring]
  ring

theorem sum_changeNumG_eq_telescoping (H : Fin 30 → ℝ) :
    ∑ j : Fin 30, (changeNumG j : ℝ) * H j =
      -(∑ i : Fin 29, cCoeffG i * (H i.succ - H i.castSucc)) := by
  have hdiff : ∑ j : Fin 30, (changeNumG j : ℝ) * H j =
      (∑ j : Fin 30, (cLeftG j : ℝ) * H j) - (∑ j : Fin 30, (cRightG j : ℝ) * H j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [changeNumG_eq_diff j]
    push_cast
    ring
  have hL : ∑ j : Fin 30, (cLeftG j : ℝ) * H j = ∑ i : Fin 29, cCoeffG i * H i.castSucc := by
    rw [Fin.sum_univ_castSucc]
    have hlast : cLeftG (Fin.last 29) = 0 := by decide
    rw [hlast, Int.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hlt : i.castSucc.val < 29 := i.isLt
    simp only [cLeftG, dif_pos hlt, cCoeffG_eq_cast]
    congr 2
  have hR : ∑ j : Fin 30, (cRightG j : ℝ) * H j = ∑ i : Fin 29, cCoeffG i * H i.succ := by
    rw [Fin.sum_univ_succ]
    have h0 : cRightG 0 = 0 := by decide
    rw [h0, Int.cast_zero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    have hpos : 0 < i.succ.val := Nat.succ_pos _
    simp only [cRightG, dif_pos hpos, cCoeffG_eq_cast]
    congr 2
  rw [hdiff, hL, hR]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

theorem G_neg_eq_neg_q {z : ℝ} (hz : 0 ≤ z) : G (-z) = -qSplineG z := by
  unfold G
  rw [Fintype.sum_prod_type]
  have hterm (j : Fin 30) :
      (∑ b : Bool, (changeG (j, b) / 2) * max (-z - placeG (j, b)) 0 ^ 2) =
        ((changeNumG j : ℝ) * max 0 (((j.val : ℝ) + 1) / 2 - z) ^ 2) / 20000 := by
    simp only [Fintype.sum_bool, changeG, placeG, signedPlaceG, Bool.false_eq_true,
      ite_true, ite_false, Int.cast_neg, sub_neg_eq_add]
    have hp := placeNumG_pos j
    have hneg : -z - (placeNumG j : ℝ) / 2 ≤ 0 := by linarith
    rw [max_eq_right hneg, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    have heq : -z + (placeNumG j : ℝ) / 2 = ((j.val : ℝ) + 1) / 2 - z := by
      unfold placeNumG; push_cast; ring
    rw [neg_div, sub_neg_eq_add, heq, max_comm]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_div, sum_changeNumG_eq_telescoping (fun j ↦ max 0 (((j.val : ℝ) + 1) / 2 - z) ^ 2)]
  unfold qSplineG
  rw [neg_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h1 : (((i.succ.val : ℝ) + 1) / 2 - z) = 1 + (i.val : ℝ) / 2 - z := by
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  have h2 : (((i.castSucc.val : ℝ) + 1) / 2 - z) = 1 / 2 + (i.val : ℝ) / 2 - z := by
    simp only [Fin.val_castSucc]; ring
  rw [h1, h2]
  ring

theorem profileG_eq_gFrozen (t : ℝ) : profileG t = gFrozen t := by
  unfold profileG Fit.physical gFrozen Fit.eps
  by_cases ht : t ≤ 1 / 2
  · rw [if_pos ht]
    have hz : 0 ≤ 5000 * (1 / 2 - t) := by linarith
    have heq : (t - 1 / 2) / (1 / 5000 : ℝ) = -(5000 * (1 / 2 - t)) := by ring
    rw [heq, G_neg_eq_neg_q hz]
    ring
  · rw [if_neg ht]
    have hz : 0 ≤ 5000 * (t - 1 / 2) := by linarith
    have heq : (t - 1 / 2) / (1 / 5000 : ℝ) = 5000 * (t - 1 / 2) := by ring
    rw [heq, ← neg_neg (G _), ← G_odd, G_neg_eq_neg_q hz]
    ring

theorem G_right {y : ℝ} (hy : 15 ≤ y) : G y = 0 := by
  have hy0 : 0 ≤ y := by linarith
  have h := G_neg_eq_neg_q hy0
  have hq0 : qSplineG y = 0 := by
    unfold qSplineG
    apply Finset.sum_eq_zero
    intro i _
    have hi : (i.val : ℝ) ≤ 28 := by exact_mod_cast (show i.val ≤ 28 by omega)
    have h1 : 1 + (i.val : ℝ) / 2 - y ≤ 0 := by linarith
    have h2 : 1 / 2 + (i.val : ℝ) / 2 - y ≤ 0 := by linarith
    rw [max_eq_left h1, max_eq_left h2]
    ring
  rw [G_odd, hq0, neg_zero] at h
  linarith

theorem G_left {y : ℝ} (hy : y ≤ -15) : G y = 0 := by
  have h := G_right (y := -y) (by linarith)
  rwa [G_odd, neg_eq_zero] at h

theorem G_support : Function.support G ⊆ Icc (-15) 15 := by
  intro x hx
  change G x ≠ 0 at hx
  exact ⟨by by_contra! h; exact hx (G_left h.le),
    by by_contra! h; exact hx (G_right h.le)⟩

theorem G1_rev (x : ℝ) : G1 x = ∑ i : JumpIndexG, changeG i * max (placeG i - x) 0 := by
  have hl (a : ℝ) : max (x - a) 0 = max (a - x) 0 + (x - a) := by
    rcases le_total x a with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  unfold G1
  simp_rw [hl, mul_add, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, changeG_sum, changeG_place_sum]
  ring

theorem G2_rev (x : ℝ) : G2 x = ∑ i : JumpIndexG, -changeG i * (if x ≤ placeG i then 1 else 0) := by
  have hl (a : ℝ) : (if a < x then 1 else 0 : ℝ) = 1 - (if x ≤ a then 1 else 0) := by
    rcases lt_or_ge a x with h | h
    · simp [h, h.not_ge]
    · simp [h, h.not_gt]
  unfold G2
  simp_rw [hl, mul_sub, mul_one, neg_mul]
  rw [Finset.sum_sub_distrib, changeG_sum, Finset.sum_neg_distrib, zero_sub]

theorem G1_support : Function.support G1 ⊆ Icc (-15) 15 := by
  intro x hx
  change G1 x ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    unfold G1
    apply Finset.sum_eq_zero
    intro i _
    rw [max_eq_right (sub_nonpos.mpr (h.le.trans (placeG_range i).1)), mul_zero]
  · by_contra! h
    apply hx
    rw [G1_rev]
    apply Finset.sum_eq_zero
    intro i _
    rw [max_eq_right (sub_nonpos.mpr ((placeG_range i).2.trans h.le)), mul_zero]

theorem G2_support : Function.support G2 ⊆ Icc (-15) 15 := by
  intro x hx
  change G2 x ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    unfold G2
    apply Finset.sum_eq_zero
    intro i _
    simp [not_lt.mpr (h.le.trans (placeG_range i).1)]
  · by_contra! h
    apply hx
    rw [G2_rev]
    apply Finset.sum_eq_zero
    intro i _
    simp [not_le.mpr ((placeG_range i).2.trans_lt h)]

theorem G_continuous : Continuous G := by unfold G; fun_prop

theorem G1_continuous : Continuous G1 := by unfold G1; fun_prop

theorem G_bounded : boundedField G :=
  ⟨G_continuous.measurable, by
    simpa only [Real.norm_eq_abs] using
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc G_support).exists_bound_of_continuous G_continuous⟩

theorem G1_bounded : boundedField G1 :=
  ⟨G1_continuous.measurable, by
    simpa only [Real.norm_eq_abs] using
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc G1_support).exists_bound_of_continuous G1_continuous⟩

def variationNumberG : ℝ := ∑ i : JumpIndexG, |changeG i|

theorem variationNumberG_value : variationNumberG = 21856 / 10000 := by
  have hnat : ∑ j : Fin 30, (changeNumG j).natAbs = 10928 := by decide
  unfold variationNumberG
  rw [Fintype.sum_prod_type]
  have hterm (j : Fin 30) :
      (∑ b : Bool, |changeG (j, b)|) = 2 * ((changeNumG j).natAbs : ℝ) / 10000 := by
    simp only [Fintype.sum_bool, changeG, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000)]
    have ha : |(changeNumG j : ℝ)| = ((changeNumG j).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [ha]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum, hnat]
  norm_num

theorem G2_bounded : boundedField G2 := by
  refine ⟨?_, variationNumberG, fun x ↦ ?_⟩
  · unfold G2
    exact Finset.measurable_sum _ (fun i _ ↦ measurable_const.mul
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const))
  · unfold G2 variationNumberG
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
    by_cases h : placeG i < x <;> simp [h]

theorem G_memLp : MemLp G 2 :=
  G_continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc G_support)

theorem G1_memLp : MemLp G1 2 :=
  G1_continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc G1_support)

theorem G2_memLp : MemLp G2 2 := by
  obtain ⟨hm, C, hC⟩ := G2_bounded
  exact (HasCompactSupport.of_support_subset_isCompact isCompact_Icc G2_support).memLp_of_bound
    hm.aestronglyMeasurable C (ae_of_all _ (fun x ↦ by simpa only [Real.norm_eq_abs] using hC x))

theorem G_deriv (x : ℝ) : HasDerivAt G (G1 x) x := by
  unfold G G1
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((squareHinge_pair (placeG i)).slope x).const_mul (changeG i / 2)
  convert h using 1
  · rfl
  change changeG i * max (x - placeG i) 0 = changeG i / 2 * (2 * max (x - placeG i) 0)
  ring

theorem G_integral (x y : ℝ) : G y - G x = ∫ t in x..y, G1 t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ G_deriv z)
    (G1_continuous.intervalIntegrable _ _)).symm

theorem G1_integral (x y : ℝ) : G1 y - G1 x = ∫ t in x..y, G2 t := by
  have hterm (i : JumpIndexG) :
      IntervalIntegrable (fun t ↦ changeG i * (if placeG i < t then 1 else 0 : ℝ)) volume x y := by
    have hb : boundedField (fun t ↦ if placeG i < t then 1 else 0) := by
      refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const, 1, fun t ↦ ?_⟩
      by_cases h : placeG i < t <;> simp [h]
    exact (hb.interval _ _).const_mul _
  unfold G1 G2
  rw [← Finset.sum_sub_distrib, intervalIntegral.integral_finsetSum (fun i _ ↦ hterm i)]
  apply Finset.sum_congr rfl
  intro i _
  have hh := (squareHinge_pair (placeG i)).slope_sub x y
  have he : hingeField (placeG i) = fun t ↦ 2 * (if placeG i < t then 1 else 0 : ℝ) := by
    funext t
    by_cases h : placeG i < t <;> simp [hingeField, h]
  rw [he, intervalIntegral.integral_const_mul] at hh
  rw [intervalIntegral.integral_const_mul]
  simp only [hingeSlope] at hh
  nlinarith [congrArg (fun c : ℝ ↦ (changeG i / 2) * c) hh]

theorem G_contDiff : ContDiff ℝ 1 G := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x ↦ (G_deriv x).differentiableAt, ?_⟩
  rw [show deriv G = G1 from funext fun x ↦ (G_deriv x).deriv]
  exact G1_continuous

theorem profileG_contDiff : ContDiff ℝ 1 profileG := by
  unfold profileG Fit.physical
  exact contDiff_const.mul (G_contDiff.comp (by fun_prop))

theorem profileG_odd (x : ℝ) : profileG (1 - x) = -profileG x := by
  unfold profileG Fit.physical
  rw [show (1 - x - 1 / 2) / Fit.eps = -((x - 1 / 2) / Fit.eps) by ring, G_odd]
  ring

theorem profileG_reflects : reflects 0 1 profileG := by
  intro x
  simpa using profileG_odd x

theorem profileG_support_tight :
    Function.support profileG ⊆ Icc (1 / 2 - 15 * Fit.eps) (1 / 2 + 15 * Fit.eps) := by
  intro x hx
  change profileG x ≠ 0 at hx
  constructor
  · by_contra! h
    have hy : (x - 1 / 2) / Fit.eps ≤ -15 := by unfold Fit.eps at h ⊢; linarith
    exact hx (by unfold profileG Fit.physical; rw [G_left hy, mul_zero])
  · by_contra! h
    have hy : 15 ≤ (x - 1 / 2) / Fit.eps := by unfold Fit.eps at h ⊢; linarith
    exact hx (by unfold profileG Fit.physical; rw [G_right hy, mul_zero])

theorem profileG_test : intervalTest profileG (1 / 2 - widthG 1) (1 / 2 + widthG 1) := by
  have h : widthG 1 = 15 * Fit.eps := by unfold widthG; ring
  rw [h]
  exact intervalTest.of_continuous (by have := Fit.eps_pos; linarith)
    profileG_contDiff.continuous profileG_support_tight

theorem profileG_pair : primitivePair profileG
    (fun x ↦ G1 ((x - 1 / 2) / Fit.eps))
    (fun x ↦ (1 / Fit.eps) * G2 ((x - 1 / 2) / Fit.eps)) := by
  obtain ⟨hm, C, hC⟩ := G2_bounded
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨measurable_const.mul (hm.comp ((measurable_id.sub measurable_const).div_const Fit.eps)),
      |1 / Fit.eps| * C, fun x ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  · intro x
    unfold profileG Fit.physical
    have hh : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) / Fit.eps) (1 / Fit.eps) x := by
      simpa using (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).div_const Fit.eps)
    convert ((G_deriv _).comp x hh).const_mul Fit.eps using 1 <;>
      first | rfl | (field_simp [Fit.eps_pos.ne'] <;> ring)
  · intro x y
    rw [intervalIntegral.integral_const_mul]
    have hsub : (fun t : ℝ ↦ G2 ((t - 1 / 2) / Fit.eps)) =
        fun t : ℝ ↦ G2 ((1 / Fit.eps) * t - (1 / 2) / Fit.eps) := by
      funext t; congr 1; ring
    rw [hsub, intervalIntegral.integral_comp_mul_sub G2 (by norm_num [Fit.eps] : (1 / Fit.eps : ℝ) ≠ 0)]
    simp only [smul_eq_mul]
    have hl : (1 / Fit.eps) * x - (1 / 2) / Fit.eps = (x - 1 / 2) / Fit.eps := by ring
    have hr : (1 / Fit.eps) * y - (1 / 2) / Fit.eps = (y - 1 / 2) / Fit.eps := by ring
    rw [hl, hr, ← G1_integral]
    field_simp [Fit.eps_pos.ne']

def Gvec : RealL2 := G_memLp.toLp G

def G1vec : RealL2 := G1_memLp.toLp G1

def G2vec : RealL2 := G2_memLp.toLp G2

theorem Gvec_slope : orbitSlope Gvec G1vec :=
  translation_deriv G_memLp G1_memLp G1_bounded G_integral

theorem G1vec_slope : orbitSlope G1vec G2vec :=
  translation_deriv G1_memLp G2_memLp G2_bounded G1_integral

theorem corr_G (t : ℝ) : corrReal G t = ∑ i : JumpIndexG, ∑ j : JumpIndexG,
    -(changeG i * changeG j) * max (placeG j - placeG i - t) 0 ^ 5 / 120 :=
  quadratic_corr _ placeG changeG G (fun _ ↦ rfl) G_hinges_rev t

theorem corr_G1 (t : ℝ) : corrReal G1 t = ∑ i : JumpIndexG, ∑ j : JumpIndexG,
    (changeG i * changeG j) * max (placeG j - placeG i - t) 0 ^ 3 / 6 :=
  affine_corr _ placeG changeG G1 (fun x ↦ by simp [G1]) (fun x ↦ by simpa using G1_rev x) t

theorem corr_G2 (t : ℝ) : corrReal G2 t = ∑ i : JumpIndexG, ∑ j : JumpIndexG,
    -(changeG i * changeG j) * max (placeG j - placeG i - t) 0 :=
  step_corr _ placeG changeG G2 (fun _ ↦ rfl) G2_rev t

theorem curvature_corr_G (t : ℝ) (ht : 0 ≤ t) :
    2 * (corrReal G2 0 - corrReal G2 t) ≤ variationNumberG ^ 2 * t := by
  have h : 2 * (corrReal G2 0 - corrReal G2 t) =
      2 * corrReal G2 0 - corrReal G2 t - corrReal G2 (-t) := by rw [corr_neg]; ring
  rw [h, corr_G2, corr_G2, corr_G2]
  simp only [sub_zero, sub_neg_eq_add]
  unfold variationNumberG
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  let d := placeG j - placeG i
  let k := max (d - t) 0 + max (d + t) 0 - 2 * max d 0
  obtain ⟨hk, ht'⟩ := Fit.tent_bound d t ht
  change _ ≤ |changeG i| * |changeG j| * t
  calc
    _ = (changeG i * changeG j) * k := by dsimp [k, d]; ring
    _ ≤ |changeG i * changeG j| * k := mul_le_mul_of_nonneg_right (le_abs_self _) hk
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht' (by positivity)

theorem curvature_diff_nonneg_G (t : ℝ) (ht : 0 ≤ t) :
    ‖diffL t G2vec‖ ≤ variationNumberG * Real.sqrt t := by
  have hv : 0 ≤ variationNumberG := Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  have h := norm_sq_toLp_corr (memLp_step G2_memLp t)
  rw [← diffL_eq_step G2_memLp, corr_step_zero G2_memLp] at h
  change ‖diffL t G2vec‖ ^ 2 = _ at h
  have hc := curvature_corr_G t ht
  have hh : (variationNumberG * Real.sqrt t) ^ 2 = variationNumberG ^ 2 * t := by
    rw [mul_pow, Real.sq_sqrt ht]
  nlinarith only [h, hc, hh, mul_nonneg hv (Real.sqrt_nonneg t), norm_nonneg (diffL t G2vec)]

theorem curvature_exchange_G (a b : ℝ) :
    ‖translateL a G2vec - translateL b G2vec‖ ≤ variationNumberG * Real.sqrt |a - b| := by
  wlog h : a ≤ b generalizing a b
  · rw [norm_sub_rev, abs_sub_comm]
    exact this b a (le_of_not_ge h)
  have he : translateL a G2vec - translateL b G2vec = translateL a (diffL (b - a) G2vec) := by
    rw [diffL, map_sub, ← translateL_add]
    rw [show a + (b - a) = b by ring]
  rw [he, translateL_norm, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  exact curvature_diff_nonneg_G _ (sub_nonneg.mpr h)

theorem step_support_Icc {F : ℝ → ℝ} {a b v : ℝ} (hv : 0 ≤ v)
    (h : Function.support F ⊆ Icc a b) :
    Function.support (stepDiff v F) ⊆ Icc (a - v) b :=
  step_support hv h

theorem G_step_width {v : ℝ} (hv : 0 ≤ v) (hv5 : v ≤ 5) :
    Function.support (stepDiff v G) ⊆ Icc (-15 - v) 15 ∧ (15 : ℝ) - (-15 - v) ≤ 40 :=
  ⟨step_support hv G_support, by linarith⟩

theorem G_double_step_width {s v : ℝ} (hs : 0 ≤ s) (hs5 : s ≤ 5) (hv : 0 ≤ v) (hv5 : v ≤ 5) :
    Function.support (stepDiff v (stepDiff s G)) ⊆ Icc (-15 - s - v) 15 ∧ (15 : ℝ) - (-15 - s - v) ≤ 40 :=
  ⟨step_support hv (step_support hs G_support), by linarith⟩

end FiniteWideG
end AquilaSpline

end
end
