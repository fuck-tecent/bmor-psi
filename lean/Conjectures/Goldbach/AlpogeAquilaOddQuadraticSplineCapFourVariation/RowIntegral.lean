import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Edges
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GridGains

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

def markPotential (pair : Bool) (a z : ℝ) :=
  if pair then a/(1-2*a-z) else (vetoLower-z)/(vetoUpper-a)

def inWindow (a z : ℝ) : Prop := rootLo^3 ≤ z ∧ vetoUpper/2 < a ∧ a < vetoLower-z

def rowWeight (z a : ℝ) := ENNReal.ofReal (dust z)*ENNReal.ofReal (1/(a*(1-z-a)))

def rowMask (pair : Bool) (r : ℝ) (z a : ℝ) := by
  classical
  exact if inWindow a z ∧ r ≤ markPotential pair a z then rowWeight z a else (0:ℝ≥0∞)

def rowMass (pair : Bool) (r : ℝ) := ∫⁻ z, ∫⁻ a, rowMask pair r z a

theorem rowWeight_measurable : Measurable (fun p : ℝ × ℝ ↦ rowWeight p.1 p.2) := by
  unfold rowWeight dust
  fun_prop

theorem inWindow_measurable : MeasurableSet {p : ℝ × ℝ | inWindow p.2 p.1} :=
  (measurableSet_le (measurable_const (a := rootLo^3)) measurable_fst).inter
    ((measurableSet_lt (measurable_const (a := vetoUpper/2)) measurable_snd).inter (measurableSet_lt measurable_snd
      ((measurable_const (a := vetoLower)).sub measurable_fst)))

theorem markPotential_measurable (pair : Bool) : Measurable (fun p : ℝ × ℝ ↦ markPotential pair p.2 p.1) := by
  cases pair <;> unfold markPotential <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem rowMask_measurable (pair : Bool) (r : ℝ) : Measurable (fun p : ℝ × ℝ ↦ rowMask pair r p.1 p.2) := by
  classical
  exact Measurable.ite (inWindow_measurable.inter (measurableSet_le measurable_const (markPotential_measurable pair)))
    rowWeight_measurable measurable_const

theorem ofReal_interval_positive {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in a..b, f x) = ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) := by
  rw [intervalIntegral.integral_of_le hab,← restrict_Ioo_eq_restrict_Ioc]
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx ↦ hp x (Ioo_subset_Icc_self hx))

theorem dust_nonnegative_above {z : ℝ} (hz : rootLo^3 ≤ z) : 0 ≤ dust z := by
  have hroot : 0 < rootLo := by norm_num [rootLo]
  have hpos := (pow_pos hroot 3).trans_le hz
  have hpow := Real.rpow_le_rpow (pow_nonneg hroot.le 3) hz (by norm_num : (0:ℝ) ≤ 1/3)
  have hr : (rootLo^3)^(1/3:ℝ) = rootLo := by
    simpa only [one_div,Nat.cast_ofNat] using Real.pow_rpow_inv_natCast hroot.le (by decide : (3:ℕ) ≠ 0)
  rw [hr] at hpow
  have ha : 0 ≤ rootLo^3-dustAlpha := by norm_num [rootLo,dustAlpha]
  have hb := mul_le_mul hpow (sub_le_sub_right hz dustAlpha) ha (hroot.le.trans hpow)
  have hc : dustBeta ≤ rootLo*(rootLo^3-dustAlpha) := by norm_num [rootLo,dustAlpha,dustBeta]
  have H := hc.trans hb
  change 0 ≤ z^(1/3:ℝ)*(1-dustAlpha/z)-dustBeta/z
  apply (le_of_mul_le_mul_right (a := z) _ hpos)
  field_simp [hpos.ne']
  nlinarith

theorem edge_lintegral (pair : Bool) {r z : ℝ} (hr : thresholdMin pair ≤ r)
    (hz : rootLo^3 ≤ z) (he : z ≤ thresholdTop r) :
    ENNReal.ofReal (thresholdIntegrand pair r z) ≤ ∫⁻ a, rowMask pair r z a := by
  have hr1 := (thresholdMin_one pair).trans hr
  have hz0 := (by norm_num [rootLo] : (0:ℝ) < rootLo^3).trans_le hz
  have hd := dust_nonnegative_above hz
  have hZ : z < 1 := he.trans_lt (threshold_top_lt_one hr1)
  have hm := edge_above_half pair hr hz0.le (he.trans (thresholdTop_le_half hr1))
  have hB := (edge_to_end pair hr1 z).mpr he
  have hp (a : ℝ) (ha : a ∈ Icc (lowerEdge pair r z) (vetoLower-z)) : 0 < a ∧ 0 < 1-z-a := by
    constructor
    · exact (show (0:ℝ) < vetoUpper/2 by norm_num [vetoUpper]).trans_le (hm.trans ha.1)
    · have hU : vetoLower < 1 := by norm_num [vetoLower,vetoUpper]
      linarith [ha.2]
  have heq := ofReal_interval_positive hB (f := fun a : ℝ ↦ 1/(a*(1-z-a))) (by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    intro a ha
    exact mul_ne_zero (hp a ha).1.ne' (hp a ha).2.ne') (fun a ha ↦ by
      exact div_nonneg zero_le_one (mul_nonneg (hp a ha).1.le (hp a ha).2.le))
  rw [edge_integral pair hr hz0.le he] at heq
  have hre : thresholdIntegrand pair r z = dust z*(thresholdLog pair r z/(1-z)) := by dsimp [thresholdIntegrand]; ring
  rw [hre,ENNReal.ofReal_mul hd,heq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ a in Ioo (lowerEdge pair r z) (vetoLower-z), rowMask pair r z a := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro a ha
      have hal : a < vetoLower := by linarith [ha.2]
      have haz : z ≤ vetoLower-a := by linarith [ha.2]
      have hat : r ≤ markPotential pair a z := by
        have H := (upper_mark_test pair hr1 hal haz).mpr ha.1.le
        cases pair <;> simpa [markPotential] using H
      have hi : inWindow a z := ⟨hz,hm.trans_lt ha.1,ha.2⟩
      simp [rowMask,hi,hat,rowWeight]
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem threshold_row_mass (pair : Bool) {r T : ℝ} (hr : thresholdMin pair ≤ r)
    (hT : rootLo ≤ T) (hv : T^3 ≤ thresholdTop r) :
    ENNReal.ofReal ((T-rootLo)*quadEval (lowerPoly pair r T)) ≤ rowMass pair r := by
  have hr1 := (thresholdMin_one pair).trans hr
  have hroot : 0 < rootLo := by norm_num [rootLo]
  have hab := pow_le_pow_left₀ hroot.le hT 3
  have hpt (z : ℝ) (hz : z ∈ Icc (rootLo^3) (T^3)) : 0 < z ∧ z ≤ thresholdTop r :=
    ⟨(pow_pos hroot 3).trans_le hz.1,hz.2.trans hv⟩
  have he := ofReal_interval_positive hab (f := thresholdIntegrand pair r)
    (fun z hz ↦ (thresholdIntegrand_continuous pair hr1 (hpt z hz).1 (hpt z hz).2).continuousWithinAt)
    (fun z hz ↦ by
      have hl := levelPoly_bounds pair hr1 (hpt z hz).1.le (hpt z hz).2
      exact mul_nonneg (div_nonneg (dust_nonnegative_above hz.1)
        (sub_nonneg.mpr ((hpt z hz).2.trans_lt (threshold_top_lt_one hr1)).le)) (hl.1.trans hl.2))
  apply (ENNReal.ofReal_le_ofReal (threshold_integral_bound pair hr1 hT hv)).trans
  rw [he]
  exact (setLIntegral_mono' measurableSet_Ioo (fun z hz ↦ edge_lintegral pair hr hz.1.le (hz.2.le.trans hv))).trans
    (setLIntegral_le_lintegral _ _)

end HardFloor
end AquilaSpline
