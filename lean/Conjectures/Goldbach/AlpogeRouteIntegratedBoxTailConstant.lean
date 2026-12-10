import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory
namespace GoldbachIntegratedBox
lemma box_poly (T : ℝ) (hT : 0 ≤ T) :
    (∫ x in Set.Icc (-T) T, (1 + |x|)^3) = ((1+T)^4-1)/2 := by
  have hc : Continuous (fun x : ℝ => (1 + |x|)^3) := by fun_prop
  have hp : (∫ x in (0:ℝ)..T, (1+x)^3) = ((1+T)^4-1)/4 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (1+x)^4/4) ((1+x)^3) x := by
      intro x
      convert (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).pow 4).div_const 4 using 1 <;> simp only [Pi.add_apply, Pi.pow_apply, id_eq]; ring
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (show IntervalIntegrable (fun x : ℝ => (1+x)^3) volume 0 T from
        (by fun_prop : Continuous (fun x : ℝ => (1+x)^3)).intervalIntegrable _ _)
    simp only [add_zero, one_pow] at hh
    rw [hh]
    ring
  have hright : (∫ x in (0:ℝ)..T, (1+|x|)^3) = ((1+T)^4-1)/4 := by
    rw [← hp]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    simp only [abs_of_nonneg hx.1]
  have hleft : (∫ x in -T..(0:ℝ), (1+|x|)^3) = ((1+T)^4-1)/4 := by
    have hn := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := T)
      (fun x : ℝ => (1+|x|)^3)
    simp only [abs_neg, neg_zero] at hn
    exact hn.symm.trans hright
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-T) 0)
    (hc.intervalIntegrable 0 T), hleft, hright]
  ring
end GoldbachIntegratedBox

open MeasureTheory Set
namespace GoldbachIntegratedBox
private theorem left_int : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Iic 0) := by
  apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
  intro x hx
  simp [abs_of_nonpos (show x ≤ 0 from hx)]
private theorem right_int : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
  intro x hx
  simp [abs_of_pos (show 0 < x from hx)]
theorem exp_integrable : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have h := left_int.union right_int
  simpa using h

theorem exp_full : (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
  rw [← intervalIntegral.integral_Iic_add_Ioi left_int right_int]
  have hl : (∫ x in Iic (0:ℝ), Real.exp (-|x|)) = 1 := by
    rw [← integral_exp_Iic_zero]
    apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (show x ≤ 0 from hx)]
  have hr : (∫ x in Ioi (0:ℝ), Real.exp (-|x|)) = 1 := by
    rw [← integral_exp_neg_Ioi_zero]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (show 0 < x from hx)]
  rw [hl, hr]
  norm_num

theorem exp_box {T : ℝ} (hT : 0 ≤ T) :
    (∫ x in Icc (-T) T, Real.exp (-|x|)) = 2*(1-Real.exp (-T)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => Real.exp (-|x|)) volume a b :=
    fun a b => (Real.continuous_exp.comp continuous_abs.neg).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-T) 0) (hi 0 T)]
  have hl : (∫ x in (-T)..0, Real.exp (-|x|)) = 1 - Real.exp (-T) := by
    calc
      _ = ∫ x in (-T)..0, Real.exp x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith : -T ≤ 0)] at hx
        simp [abs_of_nonpos hx.2]
      _ = _ := by rw [integral_exp]; simp
  have hr : (∫ x in (0:ℝ)..T, Real.exp (-|x|)) = 1 - Real.exp (-T) := by
    calc
      _ = ∫ x in (0:ℝ)..T, Real.exp (-x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hT] at hx
        simp [abs_of_nonneg hx.1]
      _ = _ := by rw [intervalIntegral.integral_comp_neg, integral_exp]; simp
  rw [hl, hr]
  ring
end GoldbachIntegratedBox

open MeasureTheory Set GoldbachIntegratedBox

theorem Conjectures.Goldbach.AlpogeRouteIntegratedBoxTailConstant : (∀ (C J q r T : ℝ) (f : ℝ × ℝ → ℂ),
  0 ≤ C → 0 ≤ J → 1 ≤ q → 0 ≤ T → T ≤ 5 * Real.log (2*q) →
  (∀ u v : ℝ, |u| ≤ 5 * Real.log (2*q) → |v| ≤ 5 * Real.log (2*q) →
    ‖f (u,v)‖ ≤ C * q^r * (1+|u|)^3 * (1+|v|)^3) →
  (∀ u v : ℝ, ‖f (u,v)‖ ≤ J * q^3 * Real.exp (-(|u|+|v|))) →
  (∫ z : ℝ × ℝ, ‖f z‖) ≤
    C * q^r * (((1+T)^4-1)^2 / 4) +
    J * q^3 * (8 * Real.exp (-T) - 4 * Real.exp (-2*T))) := by
  classical
  intro C J q r T f _ _ _ hT hcut hc hj
  let I := Icc (-T) T
  let S := I ×ˢ I
  let p := fun x : ℝ => (1 + |x|)^3
  let e := fun x : ℝ => Real.exp (-|x|)
  let P := fun z : ℝ × ℝ => C*q^r * (p z.1 * p z.2)
  let E := fun z : ℝ × ℝ => J*q^3 * (e z.1 * e z.2)
  have hs : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hp : Continuous P := by unfold P p; fun_prop
  have hpin : IntegrableOn P S := hp.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have he : Integrable E := (exp_integrable.mul_prod exp_integrable).const_mul _
  have hev : (∫ z : ℝ × ℝ, e z.1 * e z.2) = 2 * 2 := by
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_mul, exp_full]
  have heS : (∫ z in S, e z.1 * e z.2) = (2 * (1 - Real.exp (-T)))^2 := by
    rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul e e I I, exp_box hT, sq]
  have hpS : (∫ z in S, p z.1 * p z.2) = (((1+T)^4-1)^2 / 4) := by
    rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul p p I I, box_poly T hT]
    ring
  have hx : Real.exp (-2*T) = Real.exp (-T) * Real.exp (-T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdom (z : ℝ × ℝ) : ‖f z‖ ≤ S.indicator P z + Sᶜ.indicator E z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, indicator_of_notMem (by simpa using hz : z ∉ Sᶜ), add_zero]
      have hu := (abs_le.mpr (show -T ≤ z.1 ∧ z.1 ≤ T from hz.1)).trans hcut
      have hv := (abs_le.mpr (show -T ≤ z.2 ∧ z.2 ≤ T from hz.2)).trans hcut
      simpa only [P, p, mul_assoc] using hc z.1 z.2 hu hv
    · rw [indicator_of_notMem hz, indicator_of_mem (show z ∈ Sᶜ from hz), zero_add]
      simpa only [E, e, neg_add, Real.exp_add] using hj z.1 z.2
  calc
    _ ≤ ∫ z, S.indicator P z + Sᶜ.indicator E z :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (((integrable_indicator_iff hs).mpr hpin).add (he.indicator hs.compl)) (Filter.Eventually.of_forall hdom)
    _ = (∫ z in S, P z) + ∫ z in Sᶜ, E z := by
      rw [integral_add ((integrable_indicator_iff hs).mpr hpin) (he.indicator hs.compl),
        integral_indicator hs, integral_indicator hs.compl]
    _ = _ := by
      rw [setIntegral_compl hs he]
      simp only [P, E, integral_const_mul, hpS, heS, hev, hx]
      ring
