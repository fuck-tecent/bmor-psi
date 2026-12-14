import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.SelbergWeights

open Finset BigOperators MeasureTheory
open scoped FourierTransform

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Fourier decay and Poisson summation for `fWeight r x y` -/

/-- Fourier integral `∫ φ(t) e(η t) dt`. -/
def fTransform (φ : ℝ → ℝ) (η : ℝ) : ℂ :=
  ∫ t : ℝ, (φ t : ℂ) * eC (η * t)

lemma fTransform_conj (φ : ℝ → ℝ) (η : ℝ) :
    fTransform φ (-η) = starRingEnd ℂ (fTransform φ η) := by
  unfold fTransform
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, conj_eC]
  congr 2; ring

lemma fTransform_zero (φ : ℝ → ℝ) :
    fTransform φ 0 = ((∫ t : ℝ, φ t : ℝ) : ℂ) := by
  unfold fTransform
  simp only [zero_mul, eC_zero, mul_one]
  exact integral_ofReal

private lemma norm_integral_eC_Ioc_le {h η : ℝ} (hh : 0 < h) (hη : η ≠ 0) :
    ‖∫ v in Set.Ioc (-h) h, eC (η * v)‖ ≤ 1 / (Real.pi * |η|) := by
  rw [← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  let F : ℝ → ℂ := fun v => eC (η * v) / (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ))
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have hden : (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hηc
  have hderiv : ∀ v ∈ Set.uIcc (-h) h, HasDerivAt F (eC (η * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun u : ℝ => η * u) η v := by
      simpa using (hasDerivAt_id v).const_mul η
    have h2 : HasDerivAt (fun u : ℝ => eC (η * u))
        (η • (2 * (Real.pi : ℂ) * Complex.I * eC (η * v))) v :=
      (hasDerivAt_eC (η * v)).scomp v h1
    have h3 : HasDerivAt F
        ((η • (2 * (Real.pi : ℂ) * Complex.I * eC (η * v))) /
          (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ))) v := h2.div_const _
    convert h3 using 1
    rw [Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hden, hηc, hpi, Complex.I_ne_zero]
  have hint : IntervalIntegrable (fun v : ℝ => eC (η * v)) volume (-h) h :=
    (continuous_eC.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, ← sub_div, norm_div]
  have hnum : ‖eC (η * h) - eC (η * (-h))‖ ≤ 2 := by
    calc ‖eC (η * h) - eC (η * (-h))‖ ≤ ‖eC (η * h)‖ + ‖eC (η * (-h))‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_eC, norm_eC]
      _ = 2 := by norm_num
  have hden_norm : ‖2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)‖ = 2 * Real.pi * |η| := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [hden_norm]
  have hpiη : 0 < Real.pi * |η| := mul_pos Real.pi_pos (abs_pos.mpr hη)
  calc ‖eC (η * h) - eC (η * (-h))‖ / (2 * Real.pi * |η|)
      ≤ 2 / (2 * Real.pi * |η|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (Real.pi * |η|) := by field_simp [hpiη.ne']

private lemma norm_fTransform_avgBox {h : ℝ} (hh : 0 < h) {φ : ℝ → ℝ}
    (hm : Measurable φ) (hint : Integrable φ volume) {η : ℝ} (hη : η ≠ 0) :
    ‖fTransform (avgBox h φ) η‖ ≤ (1 / (2 * Real.pi * h * |η|)) * ‖fTransform φ η‖ := by
  have hstep1 : ∀ x : ℝ, (avgBox h φ x : ℂ) * eC (η * x) =
      ((1 / (2 * h) : ℝ) : ℂ) *
        ∫ v in Set.Ioc (-h) h, (φ (x - v) : ℂ) * eC (η * (x - v)) * eC (η * v) := by
    intro x
    unfold avgBox
    have hsub := intervalIntegral.integral_comp_sub_left (f := φ) (a := -h) (b := h) x
    rw [sub_neg_eq_add] at hsub
    rw [← hsub, intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
    push_cast
    rw [mul_assoc]
    congr 1
    have hcast : Complex.ofReal (∫ v in Set.Ioc (-h) h, φ (x - v)) =
        ∫ v in Set.Ioc (-h) h, (φ (x - v) : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
    rw [hcast, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have he : eC (η * x) = eC (η * (x - v)) * eC (η * v) := by
      rw [← eC_add]; congr 1; ring
    rw [he]; ring
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun x v : ℝ => (φ (x - v) : ℂ) * eC (η * (x - v)) * eC (η * v))
      (volume.prod (volume.restrict (Set.Ioc (-h) h))) := by
    have hm1 : Measurable (fun p : ℝ × ℝ => (φ (p.1 - p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hm.comp (measurable_fst.sub measurable_snd))
    have hm2 : Measurable (fun p : ℝ × ℝ => eC (η * (p.1 - p.2))) :=
      continuous_eC.measurable.comp (measurable_const.mul (measurable_fst.sub measurable_snd))
    have hm3 : Measurable (fun p : ℝ × ℝ => eC (η * p.2)) :=
      continuous_eC.measurable.comp (measurable_const.mul measurable_snd)
    exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
  have hint_prod : Integrable
      (Function.uncurry fun x v : ℝ => (φ (x - v) : ℂ) * eC (η * (x - v)) * eC (η * v))
      (volume.prod (volume.restrict (Set.Ioc (-h) h))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · refine Filter.Eventually.of_forall fun v => ?_
      have hfm : AEStronglyMeasurable (fun x : ℝ => (φ (x - v) : ℂ) * eC (η * (x - v)) * eC (η * v))
          volume := by
        have m1 : Measurable (fun x : ℝ => (φ (x - v) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (hm.comp (measurable_id.sub measurable_const))
        have m2 : Measurable (fun x : ℝ => eC (η * (x - v))) :=
          continuous_eC.measurable.comp (measurable_const.mul (measurable_id.sub measurable_const))
        exact ((m1.mul m2).mul measurable_const).aestronglyMeasurable
      refine (hint.comp_sub_right v).norm.mono' hfm (Filter.Eventually.of_forall fun x => ?_)
      simp [norm_eC]
    · have hconst : ∀ v : ℝ,
          ∫ x : ℝ, ‖(φ (x - v) : ℂ) * eC (η * (x - v)) * eC (η * v)‖ = ∫ u : ℝ, ‖φ u‖ := by
        intro v
        simp only [norm_mul, Complex.norm_real, norm_eC, mul_one]
        exact integral_sub_right_eq_self (fun u => ‖φ u‖) v
      change Integrable (fun v : ℝ => ∫ x : ℝ, ‖(φ (x - v) : ℂ) * eC (η * (x - v)) * eC (η * v)‖)
        (volume.restrict (Set.Ioc (-h) h))
      simp_rw [hconst]
      exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have heq : fTransform (avgBox h φ) η =
      ((1 / (2 * h) : ℝ) : ℂ) * (∫ v in Set.Ioc (-h) h, eC (η * v)) * fTransform φ η := by
    unfold fTransform
    simp_rw [hstep1]
    rw [integral_const_mul, integral_integral_swap hint_prod]
    have hinner : ∀ v : ℝ,
        ∫ x : ℝ, (φ (x - v) : ℂ) * eC (η * (x - v)) * eC (η * v) =
          eC (η * v) * ∫ u : ℝ, (φ u : ℂ) * eC (η * u) := by
      intro v
      rw [integral_mul_const, integral_sub_right_eq_self (fun u => (φ u : ℂ) * eC (η * u)) v,
        mul_comm]
    simp_rw [hinner]
    rw [integral_mul_const]
    ring
  rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * h))]
  have hbound := norm_integral_eC_Ioc_le hh hη
  calc (1 / (2 * h)) * ‖∫ v in Set.Ioc (-h) h, eC (η * v)‖ * ‖fTransform φ η‖
      ≤ (1 / (2 * h)) * (1 / (Real.pi * |η|)) * ‖fTransform φ η‖ := by gcongr
    _ = (1 / (2 * Real.pi * h * |η|)) * ‖fTransform φ η‖ := by ring

private lemma norm_fTransform_unitBump {r : ℕ} (hr : 1 ≤ r) {η : ℝ} (hη : η ≠ 0) :
    ‖fTransform (unitBump r) η‖ ≤ (1 / 2) * ((r : ℝ) / |η|) ^ r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hh : (0 : ℝ) < 1 / (4 * (r : ℝ)) := by positivity
  have hiter : ∀ k : ℕ,
      ‖fTransform ((avgBox (1 / (4 * (r : ℝ))))^[k] unitBox0) η‖ ≤
        (1 / 2) * ((r : ℝ) / |η|) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
      have hgen := iter_avgBox_general (a := 1 / 4) (b := 3 / 4) (by norm_num) hh 0
      simp only [Function.iterate_zero, id_eq] at hgen
      have hbox : unitBox0 = Set.indicator (Set.Icc (1 / 4 : ℝ) (3 / 4)) (fun _ => (1 : ℝ)) := rfl
      calc ‖fTransform unitBox0 η‖
          ≤ ∫ t : ℝ, ‖(unitBox0 t : ℂ) * eC (η * t)‖ := norm_integral_le_integral_norm _
        _ = ∫ t : ℝ, unitBox0 t := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs, hbox,
              abs_of_nonneg (hgen.1 t)]
        _ = 1 / 2 := by rw [hbox, hgen.2.2.2.2.2.2]; norm_num
    | succ k ih =>
      have hgen := iter_avgBox_general (a := 1 / 4) (b := 3 / 4) (by norm_num) hh k
      have hstep : (avgBox (1 / (4 * (r : ℝ))))^[k + 1] unitBox0 =
          avgBox (1 / (4 * (r : ℝ))) ((avgBox (1 / (4 * (r : ℝ))))^[k] unitBox0) :=
        Function.iterate_succ_apply' _ k _
      rw [hstep]
      have hbd := norm_fTransform_avgBox hh hgen.2.2.2.2.1 hgen.2.2.2.2.2.1 hη
      have hcoef : 1 / (2 * Real.pi * (1 / (4 * (r : ℝ))) * |η|) ≤ (r : ℝ) / |η| := by
        have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        have hηpos : 0 < |η| := abs_pos.mpr hη
        have hrew : 1 / (2 * Real.pi * (1 / (4 * (r : ℝ))) * |η|) =
            (2 / Real.pi) * ((r : ℝ) / |η|) := by
          field_simp [Real.pi_ne_zero, hrpos.ne', hηpos.ne']; ring
        rw [hrew]
        have h2pi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hpi2
        calc (2 / Real.pi) * ((r : ℝ) / |η|) ≤ 1 * ((r : ℝ) / |η|) := by gcongr
          _ = (r : ℝ) / |η| := one_mul _
      calc ‖fTransform (avgBox (1 / (4 * (r : ℝ))) ((avgBox (1 / (4 * (r : ℝ))))^[k] unitBox0)) η‖
          ≤ (1 / (2 * Real.pi * (1 / (4 * (r : ℝ))) * |η|)) *
              ‖fTransform ((avgBox (1 / (4 * (r : ℝ))))^[k] unitBox0) η‖ := hbd
        _ ≤ ((r : ℝ) / |η|) * ((1 / 2) * ((r : ℝ) / |η|) ^ k) :=
            mul_le_mul hcoef ih (norm_nonneg _) (by positivity)
        _ = (1 / 2) * ((r : ℝ) / |η|) ^ (k + 1) := by ring
  exact hiter r

lemma norm_fTransform_fWeight {r : ℕ} (hr : 1 ≤ r) {x y η : ℝ} (hy : 0 < y) (hη : η ≠ 0) :
    ‖fTransform (fWeight r x y) η‖ ≤ (y / 2) * ((r : ℝ) / (y * |η|)) ^ r := by
  have heq : fTransform (fWeight r x y) η =
      (y : ℂ) * eC (η * (x - y)) * fTransform (unitBump r) (y * η) := by
    unfold fTransform fWeight
    have hcomp : (fun t : ℝ => (unitBump r ((t - (x - y)) / y) : ℂ) * eC (η * t)) =
        (fun t : ℝ =>
          (unitBump r (y⁻¹ * t + (-(x - y) / y)) : ℂ) *
            eC (y * η * (y⁻¹ * t + (-(x - y) / y))) * eC (η * (x - y))) := by
      ext t
      have h1 : (t - (x - y)) / y = y⁻¹ * t + (-(x - y) / y) := by ring
      have h2 : η * t = y * η * (y⁻¹ * t + (-(x - y) / y)) + η * (x - y) := by
        field_simp [hy.ne']; ring
      rw [h1, h2, eC_add]; ring
    rw [hcomp, integral_mul_const,
      Measure.integral_comp_mul_left
        (fun u : ℝ => (unitBump r (u + (-(x - y) / y)) : ℂ) * eC (y * η * (u + (-(x - y) / y)))) y⁻¹,
      integral_add_right_eq_self (fun u : ℝ => (unitBump r u : ℂ) * eC (y * η * u)),
      inv_inv, abs_of_pos hy, Complex.real_smul]
    ring
  rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, norm_eC, mul_one]
  have hyη : y * η ≠ 0 := mul_ne_zero hy.ne' hη
  have hbd := norm_fTransform_unitBump hr hyη
  rw [abs_mul, abs_of_pos hy] at hbd
  calc y * ‖fTransform (unitBump r) (y * η)‖
      ≤ y * ((1 / 2) * ((r : ℝ) / (y * |η|)) ^ r) := mul_le_mul_of_nonneg_left hbd hy.le
    _ = (y / 2) * ((r : ℝ) / (y * |η|)) ^ r := by ring

private lemma tsum_int_re_of_conj {a : ℤ → ℂ} (hs : Summable a)
    (hconj : ∀ n : ℤ, a (-n) = starRingEnd ℂ (a n)) :
    (∑' n : ℤ, a n).re = (a 0).re + 2 * ∑' m : ℕ, (a ((m + 1 : ℕ) : ℤ)).re := by
  have hs_pos : Summable (fun m : ℕ => a ((m + 1 : ℕ) : ℤ)) :=
    hs.comp_injective (fun m₁ m₂ h => by omega)
  have hs_neg : Summable (fun m : ℕ => a (-((m + 1 : ℕ) : ℤ))) :=
    hs.comp_injective (fun m₁ m₂ h => by omega)
  have hsplit : ∑' n : ℤ, a n =
      a 0 + (∑' m : ℕ, a ((m + 1 : ℕ) : ℤ)) + (∑' m : ℕ, a (-((m + 1 : ℕ) : ℤ))) := by
    let e : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ :=
      { toFun := fun x => match x with
          | Sum.inl () => 0
          | Sum.inr (Sum.inl m) => ((m + 1 : ℕ) : ℤ)
          | Sum.inr (Sum.inr m) => -((m + 1 : ℕ) : ℤ)
        invFun := fun n =>
          if n = 0 then Sum.inl ()
          else if 0 < n then Sum.inr (Sum.inl (n.toNat - 1))
          else Sum.inr (Sum.inr ((-n).toNat - 1))
        left_inv := fun x => by
          cases x with
          | inl u => cases u; simp
          | inr s =>
            cases s with
            | inl m =>
              dsimp only
              split_ifs <;> first | (exfalso; omega) | congr 2
            | inr m =>
              dsimp only
              split_ifs <;> first | (exfalso; omega) | congr 2
        right_inv := fun n => by
          dsimp only
          split_ifs with h1 h2
          · exact h1.symm
          · dsimp only; omega
          · dsimp only; omega }
    rw [← e.tsum_eq]
    have hs_e : Summable (a ∘ e) := hs.comp_injective e.injective
    have hs_inl : Summable (fun u : Unit => a (e (Sum.inl u))) :=
      hs_e.comp_injective Sum.inl_injective
    have hs_inr : Summable (fun s : ℕ ⊕ ℕ => a (e (Sum.inr s))) :=
      hs_e.comp_injective Sum.inr_injective
    rw [Summable.tsum_sum (f := fun c => a (e c)) hs_inl hs_inr,
      tsum_fintype, Fintype.sum_unique,
      Summable.tsum_sum (f := fun s : ℕ ⊕ ℕ => a (e (Sum.inr s))) hs_pos hs_neg]
    dsimp [e]; ring
  have hneg_eq : ∑' m : ℕ, a (-((m + 1 : ℕ) : ℤ)) =
      starRingEnd ℂ (∑' m : ℕ, a ((m + 1 : ℕ) : ℤ)) := by
    simp_rw [hconj]
    exact (Complex.conjCLE.map_tsum (f := fun m : ℕ => a ((m + 1 : ℕ) : ℤ))).symm
  rw [hsplit, hneg_eq]
  simp only [Complex.add_re, Complex.conj_re]
  rw [Complex.re_tsum hs_pos]
  ring

lemma poisson_multSum_fWeight {r : ℕ} (hr : 2 ≤ r) {x y : ℝ} (hy : 0 < y) (hyx : y < x)
    {k : ℕ} (hk : 1 ≤ k) :
    (Summable fun m : ℕ => ‖fTransform (fWeight r x y) (((m + 1 : ℕ) : ℝ) / (k : ℝ))‖) ∧
    multSum (fWeight r x y) ⌊x⌋₊ k =
      (y / 2) / (k : ℝ) +
        (2 / (k : ℝ)) * ∑' m : ℕ, (fTransform (fWeight r x y) (((m + 1 : ℕ) : ℝ) / (k : ℝ))).re := by
  have hr1 : 1 ≤ r := by omega
  have hfp := fWeight_props (x := x) hr1 hy
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsumm_norm : Summable (fun m : ℕ =>
      ‖fTransform (fWeight r x y) (((m + 1 : ℕ) : ℝ) / (k : ℝ))‖) := by
    let C : ℝ := (y / 2) * ((r : ℝ) * (k : ℝ) / y) ^ r
    have hmaj : Summable (fun m : ℕ => C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2)) := by
      have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      exact (h1.comp_injective Nat.succ_injective).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hmaj
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hηne : ((m + 1 : ℕ) : ℝ) / (k : ℝ) ≠ 0 := (div_pos hmpos hkpos).ne'
    have hbd := norm_fTransform_fWeight (x := x) hr1 hy hηne
    rw [abs_of_pos (div_pos hmpos hkpos)] at hbd
    have hrew : (r : ℝ) / (y * (((m + 1 : ℕ) : ℝ) / (k : ℝ))) =
        ((r : ℝ) * (k : ℝ) / y) * (1 / ((m + 1 : ℕ) : ℝ)) := by
      field_simp [hy.ne', hkpos.ne', hmpos.ne']
    rw [hrew, mul_pow] at hbd
    have hpow_le : (1 / ((m + 1 : ℕ) : ℝ)) ^ r ≤ (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
      have hle1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hmpos).mpr h1
      exact pow_le_pow_of_le_one (by positivity) hle1 hr
    calc ‖fTransform (fWeight r x y) (((m + 1 : ℕ) : ℝ) / (k : ℝ))‖
        ≤ (y / 2) * (((r : ℝ) * (k : ℝ) / y) ^ r * (1 / ((m + 1 : ℕ) : ℝ)) ^ r) := hbd
      _ ≤ (y / 2) * (((r : ℝ) * (k : ℝ) / y) ^ r * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2) := by gcongr
      _ = C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
          simp only [C, one_div, inv_pow]; ring
  refine ⟨hsumm_norm, ?_⟩
  let g : ℝ → ℂ := fun u => (fWeight r x y ((k : ℝ) * u) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp (hfp.2.2.2.1.comp (continuous_const.mul continuous_id))
  have hg_decay : g =O[Filter.cocompact ℝ] fun u : ℝ => |u| ^ (-(2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    rw [Filter.eventually_iff, Filter.mem_cocompact]
    refine ⟨Set.Icc ((x - y) / (k : ℝ)) (x / (k : ℝ)), isCompact_Icc, fun u hu => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu
    have hzero : fWeight r x y ((k : ℝ) * u) = 0 := by
      refine hfp.2.2.1 _ ?_
      rcases hu with h1 | h2
      · exact Or.inl (by have := (lt_div_iff₀ hkpos).mp h1; linarith)
      · exact Or.inr (by have := (div_lt_iff₀ hkpos).mp h2; linarith)
    show ‖g u‖ ≤ 1 * ‖|u| ^ (-(2 : ℝ))‖
    simp only [g, hzero, Complex.ofReal_zero, norm_zero, one_mul]
    exact norm_nonneg _
  have hFg_eval : ∀ ξ : ℝ, 𝓕 g ξ =
      (1 / (k : ℂ)) * fTransform (fWeight r x y) (-(ξ / (k : ℝ))) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hrew : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • g v) =
        (fun v : ℝ => (fWeight r x y ((k : ℝ) * v) : ℂ) * eC ((-(ξ / (k : ℝ))) * ((k : ℝ) * v))) := by
      ext v
      simp only [g, eC, smul_eq_mul]
      rw [mul_comm]
      congr 2
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      push_cast
      field_simp [hk0]
    rw [hrew,
      Measure.integral_comp_mul_left (fun t : ℝ => (fWeight r x y t : ℂ) * eC ((-(ξ / (k : ℝ))) * t))
        (k : ℝ),
      abs_inv, abs_of_pos hkpos, Complex.real_smul]
    simp [fTransform, one_div]
  have hFg_decay : 𝓕 g =O[Filter.cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-(2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    let C : ℝ := (1 / (k : ℝ)) * (y / 2) * ((r : ℝ) * (k : ℝ) / y) ^ r
    refine ⟨C, ?_⟩
    rw [Filter.eventually_iff, Filter.mem_cocompact]
    refine ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, fun ξ hξ => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hξ
    have h1le : (1 : ℝ) ≤ |ξ| := by
      rcases hξ with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hξ0 : ξ ≠ 0 := by intro h0; rw [h0, abs_zero] at h1le; linarith
    have hηne : -(ξ / (k : ℝ)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hξ0 hkpos.ne')
    dsimp only [Set.mem_ofPred_eq]
    rw [hFg_eval ξ, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hbd := norm_fTransform_fWeight (x := x) hr1 hy hηne
    rw [abs_neg, abs_div, abs_of_pos hkpos] at hbd
    have hrew : (r : ℝ) / (y * (|ξ| / (k : ℝ))) = ((r : ℝ) * (k : ℝ) / y) * (|ξ|⁻¹) := by
      field_simp [hy.ne', hkpos.ne', (show |ξ| ≠ 0 by linarith)]
    rw [hrew, mul_pow] at hbd
    have hpow_le : (|ξ|⁻¹) ^ r ≤ |ξ| ^ (-(2 : ℝ)) := by
      have hle1 : |ξ|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1le
      calc (|ξ|⁻¹) ^ r ≤ (|ξ|⁻¹) ^ 2 := pow_le_pow_of_le_one (by positivity) hle1 hr
        _ = (|ξ| ^ (2 : ℕ))⁻¹ := inv_pow _ _
        _ = |ξ| ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_two]
    have hnorm_rhs : ‖|ξ| ^ (-(2 : ℝ))‖ = |ξ| ^ (-(2 : ℝ)) :=
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    rw [hnorm_rhs]
    calc (1 / (k : ℝ)) * ‖fTransform (fWeight r x y) (-(ξ / (k : ℝ)))‖
        ≤ (1 / (k : ℝ)) * ((y / 2) * (((r : ℝ) * (k : ℝ) / y) ^ r * (|ξ|⁻¹) ^ r)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C * (|ξ|⁻¹) ^ r := by simp only [C]; ring
      _ ≤ C * |ξ| ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hpoiss := Real.tsum_eq_tsum_fourier_of_rpow_decay hg_cont one_lt_two hg_decay hFg_decay 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpoiss
  have hlhs : ∑' n : ℤ, g n = ((multSum (fWeight r x y) ⌊x⌋₊ k : ℝ) : ℂ) := by
    let S : Finset ℤ := (Finset.Icc 1 (⌊x⌋₊ / k)).image (fun m : ℕ => (m : ℤ))
    have hzero_out : ∀ n : ℤ, n ∉ S → g n = 0 := by
      intro n hn
      simp only [g, Complex.ofReal_eq_zero]
      refine hfp.2.2.1 _ ?_
      by_cases hn0 : n ≤ 0
      · left
        have : (k : ℝ) * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hkpos.le (by exact_mod_cast hn0)
        linarith
      · right
        push Not at hn0
        have hn_pos : 1 ≤ n.toNat := by omega
        have hgt : ⌊x⌋₊ / k < n.toNat := by
          by_contra hle; push Not at hle
          apply hn
          exact Finset.mem_image.mpr ⟨n.toNat, Finset.mem_Icc.mpr ⟨hn_pos, hle⟩,
            Int.toNat_of_nonneg (by omega)⟩
        have hmul_gt : ⌊x⌋₊ < k * n.toNat := by
          have := Nat.lt_mul_div_succ ⌊x⌋₊ (by omega : 0 < k)
          have : k * (⌊x⌋₊ / k + 1) ≤ k * n.toNat := Nat.mul_le_mul_left k (by omega)
          omega
        have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have hkn : (⌊x⌋₊ : ℝ) + 1 ≤ (k : ℝ) * (n : ℝ) := by
          have : (⌊x⌋₊ + 1 : ℕ) ≤ k * n.toNat := by omega
          have hcast : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((k * n.toNat : ℕ) : ℝ) := by exact_mod_cast this
          have hnt : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
          push_cast at hcast
          rw [hnt] at hcast
          exact hcast
        linarith
    rw [tsum_eq_sum hzero_out]
    simp only [S]
    rw [Finset.sum_image (g := fun m : ℕ => (m : ℤ)) (fun a _ b _ h => Int.ofNat.inj h)]
    unfold multSum
    push_cast
    have hbij : (Finset.Icc 1 (⌊x⌋₊ / k)).image (k * ·) =
        (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => k ∣ m) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨a, ⟨ha1, ha_le⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hk ha1, (Nat.mul_le_mul_left k ha_le).trans (Nat.mul_div_le ⌊x⌋₊ k)⟩,
          dvd_mul_right k a⟩
      · rintro ⟨⟨hm1, hmx⟩, hkm⟩
        refine ⟨m / k, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hkm) (by omega),
          Nat.div_le_div_right hmx⟩, Nat.mul_div_cancel' hkm⟩
    rw [← hbij, Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ (by omega : k ≠ 0) h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [g]
  have hrhs_summ : Summable (fun n : ℤ => fTransform (fWeight r x y) ((n : ℝ) / (k : ℝ))) := by
    have h1 : Summable (fun n : ℤ => 𝓕 g n) :=
      summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
        (hFg_decay.comp_tendsto Int.tendsto_coe_cofinite)
    have h2 : Summable (fun n : ℤ => (k : ℂ) * 𝓕 g (-n)) :=
      (h1.comp_injective neg_injective).mul_left (k : ℂ)
    refine h2.congr fun n => ?_
    rw [hFg_eval (-n)]
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    simp [neg_div, hk0]
  have hrhs : ∑' n : ℤ, 𝓕 g n =
      (1 / (k : ℂ)) * ∑' n : ℤ, fTransform (fWeight r x y) ((n : ℝ) / (k : ℝ)) := by
    calc ∑' n : ℤ, 𝓕 g n
        = ∑' n : ℤ, 𝓕 g (-n) := (Equiv.neg ℤ).tsum_eq (fun n : ℤ => 𝓕 g n) |> Eq.symm
      _ = ∑' n : ℤ, (1 / (k : ℂ)) * fTransform (fWeight r x y) ((n : ℝ) / (k : ℝ)) := by
          congr 1; ext n; rw [hFg_eval (-n)]; simp [neg_div]
      _ = (1 / (k : ℂ)) * ∑' n : ℤ, fTransform (fWeight r x y) ((n : ℝ) / (k : ℝ)) := tsum_mul_left
  have hfull : ((multSum (fWeight r x y) ⌊x⌋₊ k : ℝ) : ℂ) =
      (1 / (k : ℂ)) * ∑' n : ℤ, fTransform (fWeight r x y) ((n : ℝ) / (k : ℝ)) := by
    rw [← hlhs, hpoiss, hrhs]
  have hre := congr_arg Complex.re hfull
  simp only [Complex.ofReal_re] at hre
  have h1k : (1 / (k : ℂ)) = ((1 / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [h1k, Complex.re_ofReal_mul] at hre
  have hconj : ∀ n : ℤ, fTransform (fWeight r x y) (((-n : ℤ) : ℝ) / (k : ℝ)) =
      starRingEnd ℂ (fTransform (fWeight r x y) ((n : ℝ) / (k : ℝ))) := fun n => by
    push_cast; rw [neg_div]; exact fTransform_conj _ _
  rw [tsum_int_re_of_conj hrhs_summ hconj] at hre
  have h0 : (fTransform (fWeight r x y) (((0 : ℤ) : ℝ) / (k : ℝ))).re = y / 2 := by
    simp [fTransform_zero, hfp.2.2.2.2.2]
  rw [h0] at hre
  have hcast_eq : (∑' m : ℕ, (fTransform (fWeight r x y) ((((m + 1 : ℕ) : ℤ) : ℝ) / (k : ℝ))).re) =
      ∑' m : ℕ, (fTransform (fWeight r x y) (((m + 1 : ℕ) : ℝ) / (k : ℝ))).re := by
    simp
  rw [hcast_eq] at hre
  rw [hre]; ring

/-! ### 2. Elementary analytic helpers: tail bound, Abel summation, gcd-Möbius, integral approximation -/

lemma tsum_inv_pow_tail_le {M r : ℕ} (hM : 1 ≤ M) (hr : 2 ≤ r) :
    ∑' m : ℕ, (1 / ((M + m : ℕ) : ℝ) ^ r) ≤ 2 / (M : ℝ) ^ (r - 1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsumm : Summable (fun m : ℕ => 1 / ((M + m : ℕ) : ℝ) ^ r) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ r) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    exact h1.comp_injective (fun a b h => by omega)
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  cases N with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; positivity
  | succ N =>
    have hsplit : ∑ m ∈ Finset.range (N + 1), (1 / ((M + m : ℕ) : ℝ) ^ r) =
        1 / (M : ℝ) ^ r + ∑ m ∈ Finset.range N, (1 / ((M + m + 1 : ℕ) : ℝ) ^ r) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      rfl
    rw [hsplit]
    have h0 : 1 / (M : ℝ) ^ r ≤ 1 / (M : ℝ) ^ (r - 1) := by
      have h1 : (M : ℝ) ^ (r - 1) ≤ (M : ℝ) ^ r :=
        pow_le_pow_right₀ (by exact_mod_cast hM) (by omega)
      exact one_div_le_one_div_of_le (by positivity) h1
    have htail : ∑ m ∈ Finset.range N, (1 / ((M + m + 1 : ℕ) : ℝ) ^ r) ≤
        1 / (M : ℝ) ^ (r - 1) := by
      have hterm : ∀ m ∈ Finset.range N,
          1 / ((M + m + 1 : ℕ) : ℝ) ^ r ≤
            (1 / (M : ℝ) ^ (r - 2)) *
              (1 / ((M + m : ℕ) : ℝ) - 1 / ((M + m + 1 : ℕ) : ℝ)) := by
        intro m _
        have ha : (0 : ℝ) < ((M + m : ℕ) : ℝ) := by positivity
        have hb : (0 : ℝ) < ((M + m + 1 : ℕ) : ℝ) := by positivity
        have hMle : (M : ℝ) ≤ ((M + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ M + m + 1)
        have hpow_split : ((M + m + 1 : ℕ) : ℝ) ^ r =
            ((M + m + 1 : ℕ) : ℝ) ^ (r - 2) * ((M + m + 1 : ℕ) : ℝ) ^ 2 := by
          rw [← pow_add]; congr 1; omega
        have hsub : 1 / ((M + m : ℕ) : ℝ) - 1 / ((M + m + 1 : ℕ) : ℝ) =
            1 / (((M + m : ℕ) : ℝ) * ((M + m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [ha.ne', hb.ne']; ring
        rw [hpow_split, hsub]
        have h1 : 1 / ((M + m + 1 : ℕ) : ℝ) ^ (r - 2) ≤ 1 / (M : ℝ) ^ (r - 2) :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hMpos.le hMle _)
        have h2 : 1 / ((M + m + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (((M + m : ℕ) : ℝ) * ((M + m + 1 : ℕ) : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          push_cast; nlinarith
        calc 1 / (((M + m + 1 : ℕ) : ℝ) ^ (r - 2) * ((M + m + 1 : ℕ) : ℝ) ^ 2)
            = (1 / ((M + m + 1 : ℕ) : ℝ) ^ (r - 2)) * (1 / ((M + m + 1 : ℕ) : ℝ) ^ 2) := by
              rw [one_div_mul_one_div]
          _ ≤ (1 / (M : ℝ) ^ (r - 2)) * (1 / (((M + m : ℕ) : ℝ) * ((M + m + 1 : ℕ) : ℝ))) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
      have htele : ∑ m ∈ Finset.range N, (1 / ((M + m : ℕ) : ℝ) - 1 / ((M + m + 1 : ℕ) : ℝ)) =
          1 / (M : ℝ) - 1 / ((M + N : ℕ) : ℝ) := by
        clear hsplit hterm h0
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have : M + (k + 1) = M + k + 1 := by omega
          rw [this]; ring
      calc ∑ m ∈ Finset.range N, (1 / ((M + m + 1 : ℕ) : ℝ) ^ r)
          ≤ ∑ m ∈ Finset.range N, (1 / (M : ℝ) ^ (r - 2)) *
              (1 / ((M + m : ℕ) : ℝ) - 1 / ((M + m + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ = (1 / (M : ℝ) ^ (r - 2)) * (1 / (M : ℝ) - 1 / ((M + N : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum, htele]
        _ ≤ (1 / (M : ℝ) ^ (r - 2)) * (1 / (M : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (0 : ℝ) ≤ 1 / ((M + N : ℕ) : ℝ) := by positivity
            linarith
        _ = 1 / (M : ℝ) ^ (r - 1) := by
            rw [one_div_mul_one_div, ← pow_succ]
            congr 2; omega
    calc 1 / (M : ℝ) ^ r + ∑ m ∈ Finset.range N, (1 / ((M + m + 1 : ℕ) : ℝ) ^ r)
        ≤ 1 / (M : ℝ) ^ (r - 1) + 1 / (M : ℝ) ^ (r - 1) := add_le_add h0 htail
      _ = 2 / (M : ℝ) ^ (r - 1) := by ring

lemma abel_sum_Ioc {N N₁ : ℕ} (hN : N < N₁) (φ : ℕ → ℝ) (c : ℕ → ℂ) :
    ∑ k ∈ Finset.Ioc N N₁, (φ k : ℂ) * c k =
      (φ N₁ : ℂ) * (∑ k ∈ Finset.Ioc N N₁, c k) +
        ∑ m ∈ Finset.Ico (N + 1) N₁,
          (((φ m - φ (m + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc N m, c k) := by
  induction N₁, hN using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc N (N + 1) = {N + 1} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    simp [h1]
  | succ n hn ih =>
    have hIoc : Finset.Ioc N (n + 1) = insert (n + 1) (Finset.Ioc N n) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIco : Finset.Ico (N + 1) (n + 1) = insert n (Finset.Ico (N + 1) n) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih, Finset.sum_insert (by simp),
      hIco, Finset.sum_insert (by simp)]
    push_cast
    ring

lemma abel_sum_decreasing_bound {N N₁ : ℕ} (hN : N < N₁) {φ : ℕ → ℝ} {c : ℕ → ℂ} {B : ℝ}
    (_hB : 0 ≤ B) (hφ_nn : 0 ≤ φ N₁)
    (hφ_dec : ∀ k, N + 1 ≤ k → k < N₁ → φ (k + 1) ≤ φ k)
    (hS : ∀ m ∈ Finset.Ioc N N₁, ‖∑ k ∈ Finset.Ioc N m, c k‖ ≤ B) :
    ‖∑ k ∈ Finset.Ioc N N₁, (φ k : ℂ) * c k‖ ≤ φ (N + 1) * B := by
  rw [abel_sum_Ioc hN φ c]
  have htele : φ N₁ + ∑ m ∈ Finset.Ico (N + 1) N₁, (φ m - φ (m + 1)) = φ (N + 1) := by
    clear hφ_nn hφ_dec hS
    induction N₁, hN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hIco : Finset.Ico (N + 1) (n + 1) = insert n (Finset.Ico (N + 1) n) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      linarith
  have h1 : ‖(φ N₁ : ℂ) * ∑ k ∈ Finset.Ioc N N₁, c k‖ ≤ φ N₁ * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hφ_nn]
    exact mul_le_mul_of_nonneg_left (hS N₁ (Finset.mem_Ioc.mpr ⟨hN, le_rfl⟩)) hφ_nn
  have h2 : ‖∑ m ∈ Finset.Ico (N + 1) N₁,
      (((φ m - φ (m + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc N m, c k)‖ ≤
      (∑ m ∈ Finset.Ico (N + 1) N₁, (φ m - φ (m + 1))) * B := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    have hdiff_nn : 0 ≤ φ m - φ (m + 1) := by linarith [hφ_dec m hm1 hm2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
    exact mul_le_mul_of_nonneg_left (hS m (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)) hdiff_nn
  calc ‖(φ N₁ : ℂ) * (∑ k ∈ Finset.Ioc N N₁, c k) +
          ∑ m ∈ Finset.Ico (N + 1) N₁,
            (((φ m - φ (m + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc N m, c k)‖
      ≤ ‖(φ N₁ : ℂ) * (∑ k ∈ Finset.Ioc N N₁, c k)‖ +
          ‖∑ m ∈ Finset.Ico (N + 1) N₁,
            (((φ m - φ (m + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc N m, c k)‖ := norm_add_le _ _
    _ ≤ φ N₁ * B + (∑ m ∈ Finset.Ico (N + 1) N₁, (φ m - φ (m + 1))) * B := add_le_add h1 h2
    _ = (φ N₁ + ∑ m ∈ Finset.Ico (N + 1) N₁, (φ m - φ (m + 1))) * B := by ring
    _ = φ (N + 1) * B := by rw [htele]

lemma sum_gcd_moebius_decomp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d Nmax : ℕ} (hd : 1 ≤ d) (F : ℕ → ℕ → E) :
    ∑ n ∈ Finset.Icc 1 Nmax, F (Nat.gcd d n) n =
      ∑ v ∈ d.divisors, ∑ a ∈ (d / v).divisors,
        (ArithmeticFunction.moebius a : ℝ) •
          ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k) := by
  have hd0 : d ≠ 0 := by omega
  have hmaps : ∀ n ∈ Finset.Icc 1 Nmax, Nat.gcd d n ∈ d.divisors := fun n _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d n, hd0⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvd : v ∣ d := (Nat.mem_divisors.mp hv).1
  have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hvd (by omega)
  have hv0 : v ≠ 0 := by omega
  have hdv1 : 1 ≤ d / v := Nat.div_pos (Nat.le_of_dvd (by omega) hvd) (by omega)
  have hdv0 : d / v ≠ 0 := by omega
  have hbij1 : ((Finset.Icc 1 (Nmax / v)).filter (fun m => Nat.Coprime m (d / v))).image (v * ·) =
      (Finset.Icc 1 Nmax).filter (fun n => Nat.gcd d n = v) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨m, ⟨⟨hm1, hmv⟩, hcop⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hv1 hm1, (Nat.mul_le_mul_left v hmv).trans (Nat.mul_div_le Nmax v)⟩, ?_⟩
      conv_lhs => rw [← Nat.mul_div_cancel' hvd]
      rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
    · rintro ⟨⟨hn1, hnmax⟩, hgcd⟩
      have hvn : v ∣ n := hgcd ▸ Nat.gcd_dvd_right d n
      refine ⟨n / v, ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hvn) (by omega),
        Nat.div_le_div_right hnmax⟩, ?_⟩, Nat.mul_div_cancel' hvn⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      have hmul : v * Nat.gcd (n / v) (d / v) = v * 1 := by
        rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hvn, Nat.mul_div_cancel' hvd,
          Nat.gcd_comm, hgcd, mul_one]
      exact mul_left_cancel₀ hv0 hmul
  rw [← hbij1, Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hv0 hxy)]
  have hgcd_eq_v :
      ∑ x ∈ (Finset.Icc 1 (Nmax / v)).filter (fun m => Nat.Coprime m (d / v)),
        F (Nat.gcd d (v * x)) (v * x) =
      ∑ m ∈ (Finset.Icc 1 (Nmax / v)).filter (fun m => Nat.Coprime m (d / v)), F v (v * m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hcop : Nat.Coprime m (d / v) := (Finset.mem_filter.mp hm).2
    have hgcd : Nat.gcd d (v * m) = v := by
      conv_lhs => rw [← Nat.mul_div_cancel' hvd]
      rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
    rw [hgcd]
  rw [hgcd_eq_v]
  have hstep1 : ∑ m ∈ (Finset.Icc 1 (Nmax / v)).filter (fun m => Nat.Coprime m (d / v)),
      F v (v * m) =
      ∑ m ∈ Finset.Icc 1 (Nmax / v), ∑ a ∈ (d / v).divisors,
        if a ∣ m then (ArithmeticFunction.moebius a : ℝ) • F v (v * m) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hgcd_pos : 1 ≤ Nat.gcd m (d / v) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hmob := sum_divisors_moebius_real hgcd_pos
    have hset : (d / v).divisors.filter (fun a => a ∣ m) = (Nat.gcd m (d / v)).divisors := by
      ext a
      simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, hdv0,
        show Nat.gcd m (d / v) ≠ 0 by omega, not_false_eq_true, and_true, Nat.dvd_gcd_iff]
      tauto
    rw [← Finset.sum_filter, hset, ← Finset.sum_smul, hmob]
    by_cases hc : Nat.Coprime m (d / v) <;> simp [hc]
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hadv : a ∣ d / v := (Nat.mem_divisors.mp ha).1
  have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hadv (by omega)
  have ha0 : a ≠ 0 := by omega
  rw [← Finset.sum_filter, Finset.smul_sum]
  have hbij2 : (Finset.Icc 1 (Nmax / (a * v))).image (a * ·) =
      (Finset.Icc 1 (Nmax / v)).filter (fun m => a ∣ m) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    have hdiv_eq : Nmax / (a * v) = (Nmax / v) / a := by
      rw [mul_comm a v, ← Nat.div_div_eq_div_mul]
    rw [hdiv_eq]
    constructor
    · rintro ⟨k, ⟨hk1, hk_le⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos ha1 hk1, (Nat.mul_le_mul_left a hk_le).trans (Nat.mul_div_le _ a)⟩,
        dvd_mul_right a k⟩
    · rintro ⟨⟨hm1, hm_le⟩, ham⟩
      refine ⟨m / a, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) ham) (by omega),
        Nat.div_le_div_right hm_le⟩, Nat.mul_div_cancel' ham⟩
  rw [← hbij2, Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ ha0 hxy)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul : v * (a * k) = a * v * k := by ring
  rw [hmul]

lemma abs_sum_Icc_sub_integral_le_of_antitone {A B : ℝ} {g : ℝ → ℝ}
    (hA0 : 0 < A) (hAB : A < B)
    (hg_nn : ∀ t ∈ Set.Icc A B, 0 ≤ g t)
    (hg_anti : ∀ s t, A ≤ s → s ≤ t → t ≤ B → g t ≤ g s)
    (hg_cont : ContinuousOn g (Set.Icc A B)) :
    |∑ k ∈ Finset.Icc ⌈A⌉₊ (⌈B⌉₊ - 1), g (k : ℝ) - ∫ t in A..B, g t| ≤ g A := by
  have hg_int : ∀ u v, A ≤ u → u ≤ v → v ≤ B → IntervalIntegrable g volume u v := fun u v hu huv hv =>
    (hg_cont.mono (by rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Icc hu hv)).intervalIntegrable
  set k₀ : ℕ := ⌈A⌉₊
  set k₁ : ℕ := ⌈B⌉₊ - 1
  have hBceil1 : 1 ≤ ⌈B⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have hB0 : B ≤ 0 := by
      have := Nat.le_ceil B
      rw [h0, Nat.cast_zero] at this
      exact this
    linarith
  have hAk₀ : A ≤ (k₀ : ℝ) := Nat.le_ceil A
  have hk₀A : (k₀ : ℝ) < A + 1 := Nat.ceil_lt_add_one hA0.le
  have hk₁B : (k₁ : ℝ) < B := by
    by_contra hle; push Not at hle
    have : ⌈B⌉₊ ≤ k₁ := Nat.ceil_le.mpr hle
    omega
  have hBk₁ : B ≤ (k₁ : ℝ) + 1 := by
    have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    have h2 : (⌈B⌉₊ : ℝ) = (k₁ : ℝ) + 1 := by exact_mod_cast (show ⌈B⌉₊ = k₁ + 1 by omega)
    linarith
  by_cases hle : k₀ ≤ k₁
  · have hstep_ub : ∀ k ∈ Finset.Ico k₀ k₁,
        g ((k + 1 : ℕ) : ℝ) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t := by
      intro k hk
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
      have hAk : A ≤ (k : ℝ) := hAk₀.trans (by exact_mod_cast hk_lo)
      have hk1B : ((k + 1 : ℕ) : ℝ) ≤ B :=
        le_trans (by exact_mod_cast (show k + 1 ≤ k₁ by omega)) hk₁B.le
      have hconst : g ((k + 1 : ℕ) : ℝ) =
          ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g ((k + 1 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
        (hg_int _ _ hAk (by push_cast; linarith) hk1B) fun t ht => ?_
      exact hg_anti t ((k + 1 : ℕ) : ℝ) (hAk.trans ht.1) ht.2 hk1B
    have hstep_lb : ∀ k ∈ Finset.Ico k₀ k₁,
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t ≤ g (k : ℝ) := by
      intro k hk
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
      have hAk : A ≤ (k : ℝ) := hAk₀.trans (by exact_mod_cast hk_lo)
      have hk1B : ((k + 1 : ℕ) : ℝ) ≤ B :=
        le_trans (by exact_mod_cast (show k + 1 ≤ k₁ by omega)) hk₁B.le
      have hconst : g (k : ℝ) = ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g (k : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by push_cast; linarith)
        (hg_int _ _ hAk (by push_cast; linarith) hk1B) intervalIntegrable_const fun t ht => ?_
      exact hg_anti (k : ℝ) t hAk ht.1 (ht.2.trans hk1B)
    have hadj : ∑ k ∈ Finset.Ico k₀ k₁, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t =
        ∫ t in (k₀ : ℝ)..(k₁ : ℝ), g t := by
      have haux : ∀ m : ℕ, k₀ ≤ m → m ≤ k₁ →
          ∑ k ∈ Finset.Ico k₀ m, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t =
            ∫ t in (k₀ : ℝ)..(m : ℝ), g t := by
        intro m hm1 hm2
        induction m, hm1 using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          have hIco : Finset.Ico k₀ (n + 1) = insert n (Finset.Ico k₀ n) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih (by omega), add_comm]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hg_int _ _ hAk₀ (by exact_mod_cast hn) (le_trans (by exact_mod_cast (show n ≤ k₁ by omega)) hk₁B.le))
            (hg_int _ _ (hAk₀.trans (by exact_mod_cast hn)) (by push_cast; linarith)
              (le_trans (by exact_mod_cast hm2) hk₁B.le))
      exact haux k₁ hle le_rfl
    have hIcc_lo : ∑ k ∈ Finset.Icc k₀ k₁, g (k : ℝ) =
        g (k₀ : ℝ) + ∑ k ∈ Finset.Ico k₀ k₁, g ((k + 1 : ℕ) : ℝ) := by
      have hsplit : Finset.Icc k₀ k₁ = insert k₀ (Finset.Ioc k₀ k₁) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      congr 1
      have hbij : (Finset.Ico k₀ k₁).image (· + 1) = Finset.Ioc k₀ k₁ := by
        ext k; simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_Ioc]
        constructor
        · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; omega
        · rintro ⟨h1, h2⟩; exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
      rw [← hbij, Finset.sum_image (fun x _ y _ h => by omega)]
    have hIcc_hi : ∑ k ∈ Finset.Icc k₀ k₁, g (k : ℝ) =
        (∑ k ∈ Finset.Ico k₀ k₁, g (k : ℝ)) + g (k₁ : ℝ) := by
      have hsplit : Finset.Icc k₀ k₁ = insert k₁ (Finset.Ico k₀ k₁) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), add_comm]
    have hsplit_int : ∫ t in A..B, g t =
        (∫ t in A..(k₀ : ℝ), g t) + (∫ t in (k₀ : ℝ)..(k₁ : ℝ), g t) +
          (∫ t in (k₁ : ℝ)..B, g t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int A (k₀ : ℝ) le_rfl hAk₀ (le_trans (by exact_mod_cast hle) hk₁B.le))
        (hg_int (k₀ : ℝ) (k₁ : ℝ) hAk₀ (by exact_mod_cast hle) hk₁B.le)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int A (k₁ : ℝ) le_rfl (hAk₀.trans (by exact_mod_cast hle)) hk₁B.le)
        (hg_int (k₁ : ℝ) B (hAk₀.trans (by exact_mod_cast hle)) hk₁B.le le_rfl)
      linarith
    have hint_A_k₀_nn : 0 ≤ ∫ t in A..(k₀ : ℝ), g t :=
      intervalIntegral.integral_nonneg hAk₀ fun t ht =>
        hg_nn t ⟨ht.1, ht.2.trans (le_trans (by exact_mod_cast hle) hk₁B.le)⟩
    have hint_k₁_B_nn : 0 ≤ ∫ t in (k₁ : ℝ)..B, g t :=
      intervalIntegral.integral_nonneg hk₁B.le fun t ht =>
        hg_nn t ⟨(hAk₀.trans (by exact_mod_cast hle)).trans ht.1, ht.2⟩
    have hint_A_k₀_le : ∫ t in A..(k₀ : ℝ), g t ≤ g A := by
      have h1 : ∫ t in A..(k₀ : ℝ), g t ≤ ∫ _t in A..(k₀ : ℝ), g A :=
        intervalIntegral.integral_mono_on hAk₀
          (hg_int A (k₀ : ℝ) le_rfl hAk₀ (le_trans (by exact_mod_cast hle) hk₁B.le))
          intervalIntegrable_const fun t ht =>
            hg_anti A t le_rfl ht.1 (ht.2.trans (le_trans (by exact_mod_cast hle) hk₁B.le))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hgAnn : 0 ≤ g A := hg_nn A ⟨le_rfl, hAB.le⟩
      nlinarith
    have hint_k₁_B_le : ∫ t in (k₁ : ℝ)..B, g t ≤ g (k₁ : ℝ) := by
      have h1 : ∫ t in (k₁ : ℝ)..B, g t ≤ ∫ _t in (k₁ : ℝ)..B, g (k₁ : ℝ) :=
        intervalIntegral.integral_mono_on hk₁B.le
          (hg_int (k₁ : ℝ) B (hAk₀.trans (by exact_mod_cast hle)) hk₁B.le le_rfl)
          intervalIntegrable_const fun t ht =>
            hg_anti (k₁ : ℝ) t (hAk₀.trans (by exact_mod_cast hle)) ht.1 ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hgk₁nn : 0 ≤ g (k₁ : ℝ) := hg_nn _ ⟨hAk₀.trans (by exact_mod_cast hle), hk₁B.le⟩
      nlinarith
    have hgk₀_le : g (k₀ : ℝ) ≤ g A :=
      hg_anti A (k₀ : ℝ) le_rfl hAk₀ (le_trans (by exact_mod_cast hle) hk₁B.le)
    have hsum_ub : ∑ k ∈ Finset.Icc k₀ k₁, g (k : ℝ) ≤ (∫ t in A..B, g t) + g A := by
      have h1 : ∑ k ∈ Finset.Ico k₀ k₁, g ((k + 1 : ℕ) : ℝ) ≤ ∫ t in (k₀ : ℝ)..(k₁ : ℝ), g t := by
        rw [← hadj]; exact Finset.sum_le_sum hstep_ub
      linarith
    have hsum_lb : ∫ t in A..B, g t ≤ (∑ k ∈ Finset.Icc k₀ k₁, g (k : ℝ)) + g A := by
      have h1 : ∫ t in (k₀ : ℝ)..(k₁ : ℝ), g t ≤ ∑ k ∈ Finset.Ico k₀ k₁, g (k : ℝ) := by
        rw [← hadj]; exact Finset.sum_le_sum hstep_lb
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · push Not at hle
    have hempty : Finset.Icc k₀ k₁ = ∅ := Finset.Icc_eq_empty (not_le_of_gt hle)
    rw [hempty, Finset.sum_empty, zero_sub, abs_neg]
    have hint_nn : 0 ≤ ∫ t in A..B, g t :=
      intervalIntegral.integral_nonneg hAB.le fun t ht => hg_nn t ht
    rw [abs_of_nonneg hint_nn]
    have hBA : B - A ≤ 1 := by
      have hk1k0 : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast (show k₁ + 1 ≤ k₀ by omega)
      linarith
    have h1 : ∫ t in A..B, g t ≤ ∫ _t in A..B, g A :=
      intervalIntegral.integral_mono_on hAB.le (hg_int A B le_rfl hAB.le le_rfl)
        intervalIntegrable_const fun t ht => hg_anti A t le_rfl ht.1 ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hgAnn : 0 ≤ g A := hg_nn A ⟨le_rfl, hAB.le⟩
    nlinarith

/-! ### 3. Main term `T₁` inner approximation -/

private lemma integral_one_sub_log_div {c A B w : ℝ} (hc : 0 < c) (hA : 0 < A) (hAB : A < B)
    (hw1 : 1 < w) (hcA : c * A > 0) (hcB : c * B = w) :
    ∫ t in A..B, (1 - Real.log (c * t) / Real.log w) / t =
      (Real.log (w / (c * A))) ^ 2 / (2 * Real.log w) := by
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  let F : ℝ → ℝ := fun t =>
    Real.log (c * t) - (Real.log (c * t)) ^ 2 / (2 * Real.log w)
  have hderiv : ∀ t ∈ Set.uIcc A B,
      HasDerivAt F ((1 - Real.log (c * t) / Real.log w) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hAB.le] at ht
    have htpos : 0 < t := lt_of_lt_of_le hA ht.1
    have hct : c * t ≠ 0 := (mul_pos hc htpos).ne'
    have hmul : HasDerivAt (fun u : ℝ => c * u) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hlog : HasDerivAt (fun u : ℝ => Real.log (c * u)) (t⁻¹) t := by
      have h1 : HasDerivAt (fun u : ℝ => Real.log (c * u)) ((c * t)⁻¹ * c) t :=
        (Real.hasDerivAt_log hct).comp t hmul
      have heq : (c * t)⁻¹ * c = t⁻¹ := by field_simp [hc.ne', htpos.ne']
      rwa [heq] at h1
    have hsq : HasDerivAt (fun u : ℝ => (Real.log (c * u)) ^ 2 / (2 * Real.log w))
        ((2 * (Real.log (c * t)) ^ 1 * t⁻¹) / (2 * Real.log w)) t :=
      (hlog.pow 2).div_const (2 * Real.log w)
    convert hlog.sub hsq using 1
    field_simp [htpos.ne', hlogw.ne']
  have hcont : ContinuousOn (fun t : ℝ => (1 - Real.log (c * t) / Real.log w) / t) (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hAB.le]
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => (lt_of_lt_of_le hA ht.1).ne')
    refine continuousOn_const.sub (ContinuousOn.div ?_ continuousOn_const (fun _ _ => hlogw.ne'))
    refine Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id) fun t ht => ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (mul_pos hc (lt_of_lt_of_le hA ht.1)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, hcB]
  rw [Real.log_div (by linarith : w ≠ 0) hcA.ne']
  field_simp [hlogw.ne']
  ring

lemma T1_inner_approx {d Nmax : ℕ} (hd : Squarefree d)
    {y_lo w : ℝ} (hy_lo1 : 1 < y_lo) (hy_lo_w : y_lo < w) (hw_le : w ≤ (Nmax : ℝ))
    (hdiv_ge : 2 ≤ y_lo / (d : ℝ)) :
    |∑ n ∈ (Finset.Icc 1 Nmax).filter (fun n : ℕ => y_lo ≤ (n : ℝ) ∧ (n : ℝ) < w),
        (1 - Real.log (n : ℝ) / Real.log w) * ((Nat.gcd d n : ℝ) / (n : ℝ)) -
      omega2 d * ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w))| ≤
      (1 / y_lo) * ∑ v ∈ d.divisors, (v : ℝ) * ((d / v).divisors.card : ℝ) := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
  have hw1 : 1 < w := lt_trans hy_lo1 hy_lo_w
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  let F : ℕ → ℕ → ℝ := fun v n =>
    if y_lo ≤ (n : ℝ) ∧ (n : ℝ) < w then
      (1 - Real.log (n : ℝ) / Real.log w) * ((v : ℝ) / (n : ℝ))
    else 0
  have hlhs : ∑ n ∈ (Finset.Icc 1 Nmax).filter (fun n : ℕ => y_lo ≤ (n : ℝ) ∧ (n : ℝ) < w),
      (1 - Real.log (n : ℝ) / Real.log w) * ((Nat.gcd d n : ℝ) / (n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 Nmax, F (Nat.gcd d n) n := by
    rw [Finset.sum_filter]
  rw [hlhs, sum_gcd_moebius_decomp hd1 F, ← sum_moebius_div_tau_eq_omega2 hd]
  have hrew_main :
      (∑ v ∈ d.divisors, ∑ a ∈ (d / v).divisors, (ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) *
        ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w)) =
      ∑ v ∈ d.divisors, ∑ a ∈ (d / v).divisors,
        ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) *
          ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
  rw [hrew_main, ← Finset.sum_sub_distrib]
  calc |∑ v ∈ d.divisors,
          ((∑ a ∈ (d / v).divisors, (ArithmeticFunction.moebius a : ℝ) •
              ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k)) -
            ∑ a ∈ (d / v).divisors, ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) *
              ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w)))|
      ≤ ∑ v ∈ d.divisors,
          |∑ a ∈ (d / v).divisors, ((ArithmeticFunction.moebius a : ℝ) *
              ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k) -
            ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) *
              ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w)))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [← Finset.sum_sub_distrib]; rfl
    _ ≤ ∑ v ∈ d.divisors, ∑ a ∈ (d / v).divisors,
          |((ArithmeticFunction.moebius a : ℝ) *
              ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k)) -
            ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) *
              ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w))| :=
        Finset.sum_le_sum fun v _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ d.divisors, ∑ a ∈ (d / v).divisors, ((v : ℝ) / y_lo) := by
        refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun a ha => ?_
        have hvd : v ∣ d := (Nat.mem_divisors.mp hv).1
        have hadv : a ∣ d / v := (Nat.mem_divisors.mp ha).1
        have havd : a * v ∣ d := by
          have : a * v ∣ (d / v) * v := mul_dvd_mul_right hadv v
          rwa [Nat.div_mul_cancel hvd] at this
        have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hvd (by omega)
        have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hadv (Nat.div_pos (Nat.le_of_dvd (by omega) hvd) hv1)
        have hav1 : 1 ≤ a * v := Nat.mul_pos ha1 hv1
        have hav_le_d : a * v ≤ d := Nat.le_of_dvd (by omega) havd
        have hc_pos : (0 : ℝ) < ((a * v : ℕ) : ℝ) := by positivity
        have hA_ge : (2 : ℝ) ≤ y_lo / ((a * v : ℕ) : ℝ) := by
          calc (2 : ℝ) ≤ y_lo / (d : ℝ) := hdiv_ge
            _ ≤ y_lo / ((a * v : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by linarith) hc_pos (by exact_mod_cast hav_le_d)
        set A : ℝ := y_lo / ((a * v : ℕ) : ℝ)
        set B : ℝ := w / ((a * v : ℕ) : ℝ)
        have hA0 : 0 < A := by linarith
        have hAB : A < B := div_lt_div_of_pos_right hy_lo_w hc_pos
        let g : ℝ → ℝ := fun t => (1 - Real.log (((a * v : ℕ) : ℝ) * t) / Real.log w) / t
        have hsum_eq : ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k) =
            (1 / (a : ℝ)) * ∑ k ∈ Finset.Icc ⌈A⌉₊ (⌈B⌉₊ - 1), g (k : ℝ) := by
          rw [Finset.mul_sum]
          have hflt : (Finset.Icc 1 (Nmax / (a * v))).filter
              (fun k : ℕ => y_lo ≤ ((a * v * k : ℕ) : ℝ) ∧ ((a * v * k : ℕ) : ℝ) < w) =
              Finset.Icc ⌈A⌉₊ (⌈B⌉₊ - 1) := by
            have hBceil1 : 1 ≤ ⌈B⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 => by
              have hB0 : B ≤ 0 := by
                have := Nat.le_ceil B
                rw [h0, Nat.cast_zero] at this
                exact this
              linarith
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc]
            have hiff1 : y_lo ≤ ((a * v * k : ℕ) : ℝ) ↔ ⌈A⌉₊ ≤ k := by
              rw [Nat.ceil_le, show A = y_lo / ((a * v : ℕ) : ℝ) from rfl, div_le_iff₀ hc_pos]
              push_cast; constructor <;> intro h <;> linarith
            have hiff2 : ((a * v * k : ℕ) : ℝ) < w ↔ k ≤ ⌈B⌉₊ - 1 := by
              have hlt_iff : ((a * v * k : ℕ) : ℝ) < w ↔ (k : ℝ) < B := by
                rw [show B = w / ((a * v : ℕ) : ℝ) from rfl, lt_div_iff₀ hc_pos]
                push_cast; constructor <;> intro h <;> linarith
              rw [hlt_iff]
              constructor
              · intro hkB
                by_contra hgt; push Not at hgt
                have : ⌈B⌉₊ ≤ k := by omega
                exact not_le_of_gt hkB ((Nat.le_ceil B).trans (by exact_mod_cast this))
              · intro hkle
                by_contra hge; push Not at hge
                have : ⌈B⌉₊ ≤ k := Nat.ceil_le.mpr hge
                omega
            rw [hiff1, hiff2]
            constructor
            · exact fun h => h.2
            · rintro ⟨hk1, hk2⟩
              have hA1 : 1 ≤ ⌈A⌉₊ := Nat.le_ceil A |> fun h => by
                have : (1 : ℝ) ≤ (⌈A⌉₊ : ℝ) := by linarith
                exact_mod_cast this
              have hkw : ((a * v * k : ℕ) : ℝ) < w := hiff2.mpr hk2
              have hkle_Nmax : a * v * k ≤ Nmax := by
                have : ((a * v * k : ℕ) : ℝ) ≤ (Nmax : ℝ) := hkw.le.trans hw_le
                exact_mod_cast this
              have hk_div : k ≤ Nmax / (a * v) :=
                (Nat.le_div_iff_mul_le hav1).mpr (by linarith)
              exact ⟨⟨le_trans hA1 hk1, hk_div⟩, hk1, hk2⟩
          have hlhs' : ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k) =
              ∑ k ∈ (Finset.Icc 1 (Nmax / (a * v))).filter
                (fun k : ℕ => y_lo ≤ ((a * v * k : ℕ) : ℝ) ∧ ((a * v * k : ℕ) : ℝ) < w),
                (1 - Real.log ((a * v * k : ℕ) : ℝ) / Real.log w) *
                  ((v : ℝ) / ((a * v * k : ℕ) : ℝ)) := by
            simp only [F]; rw [Finset.sum_filter]
          rw [hlhs', hflt]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hv0 : (v : ℝ) ≠ 0 := by positivity
          simp only [g]
          push_cast
          field_simp [hv0]
        have hint_val : ∫ t in A..B, g t = (Real.log (w / y_lo)) ^ 2 / (2 * Real.log w) := by
          have hcA : ((a * v : ℕ) : ℝ) * A = y_lo := mul_div_cancel₀ y_lo hc_pos.ne'
          have hcB : ((a * v : ℕ) : ℝ) * B = w := mul_div_cancel₀ w hc_pos.ne'
          have h := integral_one_sub_log_div hc_pos hA0 hAB hw1 (by linarith) hcB
          simpa only [hcA, g] using h
        have hg_nn : ∀ t ∈ Set.Icc A B, 0 ≤ g t := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le hA0 ht.1
          have hct_pos : 0 < ((a * v : ℕ) : ℝ) * t := mul_pos hc_pos htpos
          have hct_le : ((a * v : ℕ) : ℝ) * t ≤ w := by
            have := mul_le_mul_of_nonneg_left ht.2 hc_pos.le
            rwa [mul_div_cancel₀ w hc_pos.ne'] at this
          have hlog_le : Real.log (((a * v : ℕ) : ℝ) * t) / Real.log w ≤ 1 :=
            (div_le_one hlogw).mpr (Real.log_le_log hct_pos hct_le)
          exact div_nonneg (by linarith) htpos.le
        have hg_anti : ∀ s t, A ≤ s → s ≤ t → t ≤ B → g t ≤ g s := by
          intro s t hAs hst htB
          have hspos : 0 < s := lt_of_lt_of_le hA0 hAs
          have htpos : 0 < t := lt_of_lt_of_le hspos hst
          have hct_le : ((a * v : ℕ) : ℝ) * t ≤ w := by
            have := mul_le_mul_of_nonneg_left htB hc_pos.le
            rwa [mul_div_cancel₀ w hc_pos.ne'] at this
          have hnum_nn : 0 ≤ 1 - Real.log (((a * v : ℕ) : ℝ) * t) / Real.log w := by
            have := (div_le_one hlogw).mpr (Real.log_le_log (mul_pos hc_pos htpos) hct_le)
            linarith
          have hlog_mono : Real.log (((a * v : ℕ) : ℝ) * s) ≤ Real.log (((a * v : ℕ) : ℝ) * t) :=
            Real.log_le_log (mul_pos hc_pos hspos) (mul_le_mul_of_nonneg_left hst hc_pos.le)
          have hnum_le : 1 - Real.log (((a * v : ℕ) : ℝ) * t) / Real.log w ≤
              1 - Real.log (((a * v : ℕ) : ℝ) * s) / Real.log w := by
            have := div_le_div_of_nonneg_right hlog_mono hlogw.le
            linarith
          calc g t ≤ (1 - Real.log (((a * v : ℕ) : ℝ) * t) / Real.log w) / s :=
                div_le_div_of_nonneg_left hnum_nn hspos hst
            _ ≤ g s := div_le_div_of_nonneg_right hnum_le hspos.le
        have hg_cont : ContinuousOn g (Set.Icc A B) := by
          refine ContinuousOn.div ?_ continuousOn_id (fun t ht => (lt_of_lt_of_le hA0 ht.1).ne')
          refine continuousOn_const.sub (ContinuousOn.div ?_ continuousOn_const (fun _ _ => hlogw.ne'))
          refine Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id) fun t ht => ?_
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact (mul_pos hc_pos (lt_of_lt_of_le hA0 ht.1)).ne'
        have happrox := abs_sum_Icc_sub_integral_le_of_antitone hA0 hAB hg_nn hg_anti hg_cont
        have hgA_le : g A ≤ 1 / A := by
          have hcA : ((a * v : ℕ) : ℝ) * A = y_lo := mul_div_cancel₀ y_lo hc_pos.ne'
          simp only [g, hcA]
          have hlog_nn : 0 ≤ Real.log y_lo / Real.log w :=
            div_nonneg (Real.log_nonneg hy_lo1.le) hlogw.le
          exact div_le_div_of_nonneg_right (by linarith) hA0.le
        have hmob : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
          have hasqf : Squarefree a := hd.squarefree_of_dvd (dvd_trans (dvd_mul_right a v) havd)
          rw [ArithmeticFunction.moebius_apply_of_squarefree hasqf]
          push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
        have hfactor : (ArithmeticFunction.moebius a : ℝ) *
            ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k) -
            ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) *
              ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w)) =
            ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) *
              (∑ k ∈ Finset.Icc ⌈A⌉₊ (⌈B⌉₊ - 1), g (k : ℝ) - ∫ t in A..B, g t) := by
          rw [hsum_eq, hint_val]; ring
        rw [hfactor, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (a : ℝ))]
        have hinvA : (1 / (a : ℝ)) * (1 / A) = (v : ℝ) / y_lo := by
          simp only [A]; push_cast
          have haR : (a : ℝ) ≠ 0 := by positivity
          have hvR : (v : ℝ) ≠ 0 := by positivity
          have hyR : y_lo ≠ 0 := by linarith
          field_simp [haR, hvR, hyR]
        calc (|(ArithmeticFunction.moebius a : ℝ)| / (a : ℝ)) *
              |∑ k ∈ Finset.Icc ⌈A⌉₊ (⌈B⌉₊ - 1), g (k : ℝ) - ∫ t in A..B, g t|
            ≤ (1 / (a : ℝ)) * (1 / A) :=
              mul_le_mul (div_le_div_of_nonneg_right hmob (by positivity))
                (happrox.trans hgA_le) (abs_nonneg _) (by positivity)
          _ = (v : ℝ) / y_lo := hinvA
    _ = (1 / y_lo) * ∑ v ∈ d.divisors, (v : ℝ) * ((d / v).divisors.card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end

end IwaniecLaborde
