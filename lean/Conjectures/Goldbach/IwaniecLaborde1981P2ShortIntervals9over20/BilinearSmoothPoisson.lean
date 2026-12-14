import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs

open Finset BigOperators MeasureTheory
open scoped FourierTransform

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Fourier transform decay for `avgBox`, `unitBump`, and `fWeight` -/

lemma integral_eC_Icc_bound {h ξ : ℝ} (hh : 0 < h) (hξ : ξ ≠ 0) :
    ‖(((1 / (2 * h) : ℝ) : ℂ) * ∫ v in (-h)..h, eC (ξ * v))‖ ≤
      1 / (2 * Real.pi * h * |ξ|) := by
  have hpi : (2 * Real.pi * Complex.I * (ξ : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact_mod_cast Real.pi_ne_zero
    · exact_mod_cast hξ
  let F : ℝ → ℂ := fun v => (2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹ * eC (ξ * v)
  have hderiv : ∀ v ∈ Set.uIcc (-h) h, HasDerivAt F (eC (ξ * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ => ξ * t) ξ v := by
      simpa using (hasDerivAt_id v).const_mul ξ
    have h2 : HasDerivAt (fun t : ℝ => eC (ξ * t))
        (2 * Real.pi * Complex.I * eC (ξ * v) * (ξ : ℂ)) v := by
      have hc := (hasDerivAt_eC (ξ * v)).scomp v h1
      simpa [Function.comp_def, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using hc
    have h3 := h2.const_mul (2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹
    have hξC : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
    convert h3 using 1
    field_simp [hpi, hξC]
  have hint : IntervalIntegrable (fun v : ℝ => eC (ξ * v)) volume (-h) h :=
    (continuous_eC.comp (continuous_const.mul continuous_id)).intervalIntegrable (-h) h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsub : F h - F (-h) = (2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹ * (eC (ξ * h) - eC (ξ * (-h))) := by
    dsimp [F]; ring
  rw [hsub, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * h))]
  have hnorm_den : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = 2 * Real.pi * |ξ| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_den]
  have hdiff : ‖eC (ξ * h) - eC (ξ * (-h))‖ ≤ 2 := by
    calc ‖eC (ξ * h) - eC (ξ * (-h))‖ ≤ ‖eC (ξ * h)‖ + ‖eC (ξ * (-h))‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_eC, norm_eC]
      _ = 2 := by norm_num
  have hden_pos : 0 < 2 * Real.pi * |ξ| := by positivity
  calc (1 / (2 * h)) * ((2 * Real.pi * |ξ|)⁻¹ * ‖eC (ξ * h) - eC (ξ * (-h))‖)
      ≤ (1 / (2 * h)) * ((2 * Real.pi * |ξ|)⁻¹ * 2) := by
        gcongr
    _ = 1 / (2 * Real.pi * h * |ξ|) := by
        field_simp [hh.ne', Real.pi_ne_zero, abs_ne_zero.mpr hξ]

lemma avgBox_fourier_eq {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hm : Measurable f)
    (hint : Integrable f volume) (ξ : ℝ) :
    ∫ t : ℝ, (avgBox h f t : ℂ) * eC (ξ * t) =
      (((1 / (2 * h) : ℝ) : ℂ) * ∫ v in (-h)..h, eC (ξ * v)) *
        ∫ u : ℝ, (f u : ℂ) * eC (ξ * u) := by
  have hstep1 : ∀ t : ℝ, (avgBox h f t : ℂ) =
      ((1 / (2 * h) : ℝ) : ℂ) * ∫ v in Set.Ioc (-h) h, (f (t - v) : ℂ) := by
    intro t
    unfold avgBox
    rw [Complex.ofReal_mul]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left (f := f) (a := -h) (b := h) t
    rw [sub_neg_eq_add] at hsub
    rw [← hsub, intervalIntegral.integral_of_le (by linarith)]
    exact (Complex.ofRealCLM.integral_comp_comm
      ((hint.comp_sub_left t).integrableOn (s := Set.Ioc (-h) h))).symm
  have hstep2 : ∀ t : ℝ, (avgBox h f t : ℂ) * eC (ξ * t) =
      ((1 / (2 * h) : ℝ) : ℂ) * ∫ v in Set.Ioc (-h) h, (f (t - v) : ℂ) * eC (ξ * t) := by
    intro t
    rw [hstep1 t, mul_assoc]
    congr 1
    rw [integral_mul_const]
  simp_rw [hstep2]
  rw [integral_const_mul]
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun t v : ℝ => (f (t - v) : ℂ) * eC (ξ * t))
      (volume.prod (volume.restrict (Set.Ioc (-h) h))) := by
    have hm1 : Measurable (fun p : ℝ × ℝ => (f (p.1 - p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hm.comp (measurable_fst.sub measurable_snd))
    have hm2 : Measurable (fun p : ℝ × ℝ => eC (ξ * p.1)) :=
      continuous_eC.measurable.comp (measurable_const.mul measurable_fst)
    exact (hm1.mul hm2).aestronglyMeasurable
  have hint_prod : Integrable
      (Function.uncurry fun t v : ℝ => (f (t - v) : ℂ) * eC (ξ * t))
      (volume.prod (volume.restrict (Set.Ioc (-h) h))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · refine Filter.Eventually.of_forall fun v => ?_
      have h1 : Integrable (fun t : ℝ => (f (t - v) : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp (hint.comp_sub_right v)
      have h2 : AEStronglyMeasurable (fun t : ℝ => (f (t - v) : ℂ) * eC (ξ * t)) volume :=
        (Complex.continuous_ofReal.measurable.comp (hm.comp (measurable_id.sub measurable_const))
          |>.mul (continuous_eC.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
      refine h1.norm.mono' h2 (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_eC, mul_one]
    · have hnorm_eq : ∀ v : ℝ, (∫ t : ℝ, ‖(f (t - v) : ℂ) * eC (ξ * t)‖) = ∫ u : ℝ, ‖f u‖ := by
        intro v
        have hpt : ∀ t : ℝ, ‖(f (t - v) : ℂ) * eC (ξ * t)‖ = ‖f (t - v)‖ := fun t => by
          rw [norm_mul, norm_eC, mul_one, Complex.norm_real]
        simp_rw [hpt]
        exact integral_sub_right_eq_self (fun u => ‖f u‖) v
      change Integrable (fun v : ℝ => ∫ t : ℝ, ‖(f (t - v) : ℂ) * eC (ξ * t)‖)
        (volume.restrict (Set.Ioc (-h) h))
      simp_rw [hnorm_eq]
      exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  rw [integral_integral_swap hint_prod]
  have hinner : ∀ v : ℝ,
      (∫ t : ℝ, (f (t - v) : ℂ) * eC (ξ * t)) =
        eC (ξ * v) * ∫ u : ℝ, (f u : ℂ) * eC (ξ * u) := by
    intro v
    have hshift := integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ => (f u : ℂ) * eC (ξ * (u + v))) v
    have hrew : (fun t : ℝ => (f (t - v) : ℂ) * eC (ξ * t)) =
        (fun t : ℝ => (f (t - v) : ℂ) * eC (ξ * ((t - v) + v))) := by
      ext t; congr 2; ring
    rw [hrew, hshift]
    have hmul : (fun u : ℝ => (f u : ℂ) * eC (ξ * (u + v))) =
        (fun u : ℝ => eC (ξ * v) * ((f u : ℂ) * eC (ξ * u))) := by
      ext u; rw [mul_add, eC_add]; ring
    rw [hmul, integral_const_mul]
  simp_rw [hinner]
  rw [integral_mul_const, ← intervalIntegral.integral_of_le (by linarith), mul_assoc]

lemma norm_fourier_iter_avgBox_le {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h) (k : ℕ)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    let box := Set.indicator (Set.Icc a b) (fun _ : ℝ => (1 : ℝ))
    ‖∫ t : ℝ, (((avgBox h)^[k] box) t : ℂ) * eC (ξ * t)‖ ≤
      (b - a) * (1 / (2 * Real.pi * h * |ξ|)) ^ k := by
  intro box
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    have hgen := iter_avgBox_general hab hh 0
    simp only [Function.iterate_zero, id_eq] at hgen
    calc ‖∫ t : ℝ, (box t : ℂ) * eC (ξ * t)‖
        ≤ ∫ t : ℝ, ‖(box t : ℂ) * eC (ξ * t)‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, box t := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgen.1 t)]
      _ = b - a := hgen.2.2.2.2.2.2
  | succ n ih =>
    have hgen := iter_avgBox_general hab hh n
    have hstep : (avgBox h)^[n + 1] box = avgBox h ((avgBox h)^[n] box) :=
      Function.iterate_succ_apply' (avgBox h) n box
    rw [hstep, avgBox_fourier_eq hh hgen.2.2.2.2.1 hgen.2.2.2.2.2.1 ξ, norm_mul, pow_succ']
    calc ‖(((1 / (2 * h) : ℝ) : ℂ) * ∫ v in (-h)..h, eC (ξ * v))‖ *
          ‖∫ u : ℝ, (((avgBox h)^[n] box) u : ℂ) * eC (ξ * u)‖
        ≤ (1 / (2 * Real.pi * h * |ξ|)) * ((b - a) * (1 / (2 * Real.pi * h * |ξ|)) ^ n) :=
          mul_le_mul (integral_eC_Icc_bound hh hξ) ih (norm_nonneg _) (by positivity)
      _ = (b - a) * ((1 / (2 * Real.pi * h * |ξ|)) * (1 / (2 * Real.pi * h * |ξ|)) ^ n) := by ring

lemma norm_fourier_unitBump_le {r : ℕ} (hr : 1 ≤ r) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ u : ℝ, (unitBump r u : ℂ) * eC (ξ * u)‖ ≤
      (1 / 2) * (2 * (r : ℝ) / (Real.pi * |ξ|)) ^ r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hh : (0 : ℝ) < 1 / (4 * (r : ℝ)) := by positivity
  have h1 := norm_fourier_iter_avgBox_le (a := 1 / 4) (b := 3 / 4) (by norm_num) hh r hξ
  have hfactor : 1 / (2 * Real.pi * (1 / (4 * (r : ℝ))) * |ξ|) = 2 * (r : ℝ) / (Real.pi * |ξ|) := by
    field_simp [hrpos.ne', Real.pi_ne_zero, abs_ne_zero.mpr hξ]
    ring
  rw [hfactor] at h1
  have hba : (3 / 4 : ℝ) - 1 / 4 = 1 / 2 := by norm_num
  rw [hba] at h1
  exact h1

lemma norm_fourier_fWeight_le {r : ℕ} (hr : 1 ≤ r) {x y ξ : ℝ} (hy : 0 < y) (hξ : ξ ≠ 0) :
    ‖∫ t : ℝ, (fWeight r x y t : ℂ) * eC (ξ * t)‖ ≤
      y * (2 * (r : ℝ) / (Real.pi * y * |ξ|)) ^ r := by
  have hrew : (fun t : ℝ => (fWeight r x y t : ℂ) * eC (ξ * t)) =
      fun t => eC (ξ * (x - y)) *
        ((unitBump r (y⁻¹ * t + (-(x - y) / y)) : ℂ) *
          eC ((y * ξ) * (y⁻¹ * t + (-(x - y) / y)))) := by
    ext t
    unfold fWeight
    have harg : (t - (x - y)) / y = y⁻¹ * t + (-(x - y) / y) := by
      field_simp [hy.ne']; ring
    have hphase : ξ * t = ξ * (x - y) + (y * ξ) * (y⁻¹ * t + (-(x - y) / y)) := by
      field_simp [hy.ne']; ring
    rw [harg, hphase, eC_add]
    ring
  rw [hrew, integral_const_mul,
    Measure.integral_comp_mul_left
      (fun u : ℝ => (unitBump r (u + (-(x - y) / y)) : ℂ) * eC ((y * ξ) * (u + (-(x - y) / y)))) y⁻¹,
    integral_add_right_eq_self (fun u : ℝ => (unitBump r u : ℂ) * eC ((y * ξ) * u)),
    norm_mul, norm_eC, one_mul, norm_smul, Real.norm_eq_abs]
  simp only [inv_inv, abs_of_pos hy]
  have hyξ : y * ξ ≠ 0 := mul_ne_zero hy.ne' hξ
  have hbm := norm_fourier_unitBump_le hr hyξ
  rw [abs_mul, abs_of_pos hy] at hbm
  have hhalf : (1 / 2 : ℝ) * (2 * (r : ℝ) / (Real.pi * (y * |ξ|))) ^ r ≤
      (2 * (r : ℝ) / (Real.pi * y * |ξ|)) ^ r := by
    rw [mul_assoc Real.pi y |ξ|]
    have hnn : 0 ≤ (2 * (r : ℝ) / (Real.pi * (y * |ξ|))) ^ r := by positivity
    linarith
  exact mul_le_mul_of_nonneg_left (hbm.trans hhalf) hy.le

lemma norm_fourier_fWeight_le_four {r : ℕ} (hr : 1 ≤ r) {x y ξ : ℝ} (hy : 0 < y) (hξ : ξ ≠ 0) :
    ‖∫ t : ℝ, (fWeight r x y t : ℂ) * eC (ξ * t)‖ ≤
      y * (4 * (r : ℝ) / (Real.pi * y * |ξ|)) ^ r := by
  refine (norm_fourier_fWeight_le hr hy hξ).trans ?_
  gcongr
  linarith

/-! ### 2. Smooth Poisson summation truncation for `remA (fWeight r x y)` -/

private lemma sum_inv_pow_Icc_le {r H N : ℕ} (hr : 2 ≤ r) (hH : 1 ≤ H) (hHN : H ≤ N) :
    ∑ n ∈ Finset.Icc H N, ((n : ℝ)⁻¹) ^ r ≤ 2 * (H : ℝ) * ((H : ℝ)⁻¹) ^ r := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hsplit : Finset.Icc H N = insert H (Finset.Ioc H N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hfirst : ((H : ℝ)⁻¹) ^ r ≤ (H : ℝ) * ((H : ℝ)⁻¹) ^ r := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    nlinarith [pow_nonneg (inv_nonneg.mpr hHpos.le) r]
  have hterm : ∀ n ∈ Finset.Ioc H N,
      ((n : ℝ)⁻¹) ^ r ≤ ((H : ℝ)⁻¹) ^ (r - 2) * (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
    intro n hn
    have hn1 : H + 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hH_le_n : (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show H ≤ n by omega)
    have hr2 : r = (r - 2) + 2 := by omega
    have hpow : ((n : ℝ)⁻¹) ^ r = ((n : ℝ)⁻¹) ^ (r - 2) * (((n : ℝ)⁻¹) * ((n : ℝ)⁻¹)) := by
      conv_lhs => rw [hr2, pow_add, pow_two]
    rw [hpow]
    have hinv_le : ((n : ℝ)⁻¹) ^ (r - 2) ≤ ((H : ℝ)⁻¹) ^ (r - 2) :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hHpos hH_le_n) (r - 2)
    have hdiff : ((n : ℝ)⁻¹) * ((n : ℝ)⁻¹) ≤ ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
      have hsub : ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hcast]
        field_simp [hn_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]
        ring
      rw [hsub, one_div, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      nlinarith
    exact mul_le_mul hinv_le hdiff (by positivity) (by positivity)
  have htele : ∑ n ∈ Finset.Ioc H N, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
      (H : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
    clear hsplit hterm
    induction N, hHN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIoc : Finset.Ioc H (k + 1) = insert (k + 1) (Finset.Ioc H k) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hrest : ∑ n ∈ Finset.Ioc H N, ((n : ℝ)⁻¹) ^ r ≤ (H : ℝ) * ((H : ℝ)⁻¹) ^ r := by
    calc ∑ n ∈ Finset.Ioc H N, ((n : ℝ)⁻¹) ^ r
        ≤ ∑ n ∈ Finset.Ioc H N, ((H : ℝ)⁻¹) ^ (r - 2) * (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) :=
          Finset.sum_le_sum hterm
      _ = ((H : ℝ)⁻¹) ^ (r - 2) * ∑ n ∈ Finset.Ioc H N, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
          rw [← Finset.mul_sum]
      _ = ((H : ℝ)⁻¹) ^ (r - 2) * ((H : ℝ)⁻¹ - (N : ℝ)⁻¹) := by rw [htele]
      _ ≤ ((H : ℝ)⁻¹) ^ (r - 2) * (H : ℝ)⁻¹ := by
          gcongr; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)]
      _ = (H : ℝ) * ((H : ℝ)⁻¹) ^ r := by
          have hr1 : r = (r - 2) + 2 := by omega
          conv_rhs => rw [hr1, pow_add, pow_two]
          field_simp [hHpos.ne']
  linarith

lemma summable_and_tsum_inv_pow_tail {r H : ℕ} (hr : 2 ≤ r) (hH : 1 ≤ H) :
    Summable (fun h : ℤ => if (H : ℤ) ≤ |h| then ((|h| : ℝ)⁻¹) ^ r else 0) ∧
    (∑' h : ℤ, (if (H : ℤ) ≤ |h| then ((|h| : ℝ)⁻¹) ^ r else 0)) ≤
      4 * (H : ℝ) * ((H : ℝ)⁻¹) ^ r := by
  let fn : ℕ → ℝ := fun n => if H ≤ n then ((n : ℝ)⁻¹) ^ r else 0
  have hfn_nn : ∀ n, 0 ≤ fn n := fun n => by dsimp [fn]; split_ifs <;> positivity
  have hfn_bound : ∀ s : Finset ℕ, ∑ n ∈ s, fn n ≤ 2 * (H : ℝ) * ((H : ℝ)⁻¹) ^ r := by
    intro s
    let N := max H (s.sup id)
    have hsub : s.filter (fun n => H ≤ n) ⊆ Finset.Icc H N := by
      intro n hn
      obtain ⟨hns, hHn⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨hHn, le_trans (Finset.le_sup (f := id) hns) (le_max_right H _)⟩
    calc ∑ n ∈ s, fn n
        = ∑ n ∈ s.filter (fun n => H ≤ n), ((n : ℝ)⁻¹) ^ r := by
          simp [fn, Finset.sum_filter]
      _ ≤ ∑ n ∈ Finset.Icc H N, ((n : ℝ)⁻¹) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 * (H : ℝ) * ((H : ℝ)⁻¹) ^ r := sum_inv_pow_Icc_le hr hH (le_max_left H _)
  have hfn_sum : Summable fn := summable_of_sum_le hfn_nn hfn_bound
  have hfn_tsum : ∑' n : ℕ, fn n ≤ 2 * (H : ℝ) * ((H : ℝ)⁻¹) ^ r :=
    hfn_sum.tsum_le_of_sum_le hfn_bound
  let gz : ℤ → ℝ := fun h => if (H : ℤ) ≤ |h| then ((|h| : ℝ)⁻¹) ^ r else 0
  have hgz_pos : (fun n : ℕ => gz (n : ℤ)) = fn := by
    ext n; simp [gz, fn]
  have hgz_neg : (fun n : ℕ => gz (-(n + 1 : ℕ) : ℤ)) = fun n => fn (n + 1) := by
    ext n
    simp only [gz, fn, abs_neg, Int.abs_natCast, Int.ofNat_le, Int.cast_neg,
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
  have hgz_sum : Summable gz := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa [hgz_pos] using hfn_sum
    · have : (fun n : ℕ => gz (-(n : ℤ))) = fn := by
        ext n
        simp only [gz, fn, abs_neg, Int.abs_natCast, Int.ofNat_le, Int.cast_neg,
          Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      simpa [this] using hfn_sum
  refine ⟨hgz_sum, ?_⟩
  rw [hgz_sum.tsum_eq_add_tsum_ite (0 : ℤ)]
  have h0 : gz 0 = 0 := by simp [gz]; omega
  rw [h0, zero_add]
  have hsplit : ∑' h : ℤ, gz h = (∑' n : ℕ, gz (n : ℤ)) + ∑' n : ℕ, gz (-(n + 1 : ℕ) : ℤ) := by
    have hp : Summable (fun n : ℕ => gz (n : ℤ)) := by simpa [hgz_pos] using hfn_sum
    have hn : Summable (fun n : ℕ => gz (-(n + 1 : ℕ) : ℤ)) := by
      have heq : (fun n : ℕ => gz (-(n + 1 : ℕ) : ℤ)) = fn ∘ Nat.succ := hgz_neg
      rw [heq]
      exact hfn_sum.comp_injective Nat.succ_injective
    exact tsum_of_nat_of_neg_add_one hp hn
  have hle_all : ∑' h : ℤ, (if h = 0 then (0 : ℝ) else gz h) = ∑' h : ℤ, gz h := by
    congr 1; ext h; split_ifs with hh
    · subst hh; exact h0.symm
    · rfl
  rw [hle_all, hsplit, hgz_pos, hgz_neg]
  have hsucc_le : ∑' n : ℕ, fn (n + 1) ≤ ∑' n : ℕ, fn n := by
    have h0fn : fn 0 = 0 := by simp [fn]; omega
    rw [hfn_sum.tsum_eq_zero_add, h0fn, zero_add]
  linarith

private lemma tsum_fWeight_mul_eq_multSum {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    {x y : ℝ} (hx : 16 ≤ x) (hy1 : 1 ≤ y) (hy2 : y ≤ x / 2) :
    (∑' n : ℤ, (fWeight r x y ((d : ℝ) * (n : ℝ)) : ℂ)) =
      (multSum (fWeight r x y) ⌊x⌋₊ d : ℂ) := by
  have hypos : 0 < y := by linarith
  have hfp := fWeight_props hr (x := x) hypos
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let S : Finset ℤ := (Finset.Icc 1 (⌊x⌋₊ / d)).image (fun k : ℕ => (k : ℤ))
  have hsupp : ∀ n : ℤ, n ∉ S → (fWeight r x y ((d : ℝ) * (n : ℝ)) : ℂ) = 0 := by
    intro n hn
    suffices h0 : fWeight r x y ((d : ℝ) * (n : ℝ)) = 0 by simp [h0]
    refine hfp.2.2.1 _ ?_
    by_cases hle0 : n ≤ 0
    · left
      have hmul : (d : ℝ) * (n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hdpos.le (by exact_mod_cast hle0)
      linarith
    · right
      push Not at hle0
      have hkpos : 1 ≤ n.toNat := by omega
      have hneq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
      have hgt : ⌊x⌋₊ / d < n.toNat := by
        by_contra hle; push Not at hle
        exact hn (Finset.mem_image.mpr ⟨n.toNat, Finset.mem_Icc.mpr ⟨hkpos, hle⟩, hneq⟩)
      have hmul_gt : ⌊x⌋₊ < d * n.toNat := by
        have h1 : d * (⌊x⌋₊ / d) + ⌊x⌋₊ % d = ⌊x⌋₊ := Nat.div_add_mod ⌊x⌋₊ d
        have h2 : ⌊x⌋₊ % d < d := Nat.mod_lt ⌊x⌋₊ hd
        have h3 : ⌊x⌋₊ / d + 1 ≤ n.toNat := hgt
        nlinarith
      have hlt_x : x < ((d * n.toNat : ℕ) : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hmul_gt)
      have hcast : ((d * n.toNat : ℕ) : ℝ) = (d : ℝ) * (n : ℝ) := by
        rw [Nat.cast_mul, ← hneq]; norm_cast
      linarith
  rw [tsum_eq_sum hsupp, Finset.sum_image (by intro a _ b _ hab; exact Int.ofNat.inj hab)]
  unfold multSum
  rw [Complex.ofReal_sum]
  refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d k⟩
    · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    · exact (Nat.le_div_iff_mul_le hd).mp hk2 |> fun h => by rwa [mul_comm] at h
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro m hm
    obtain ⟨hmIcc, hdm⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hmIcc
    obtain ⟨k, rfl⟩ := hdm
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hk0; push Not at hk0; interval_cases k; simp at hm1
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
  · intro k _
    simp [Nat.cast_mul]

/-- Smooth Poisson truncation for `remA (fWeight r x y) ⌊x⌋₊ d (y / 2)` (p. 45 of IL81). -/
theorem remA_fWeight_poisson_trunc {r d H : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hH : 1 ≤ H)
    {x y : ℝ} (hx : 16 ≤ x) (hy1 : 1 ≤ y) (hy2 : y ≤ x / 2) :
    ‖(remA (fWeight r x y) ⌊x⌋₊ d (y / 2) : ℂ) -
      ((d : ℝ)⁻¹ : ℂ) *
        ∑ h ∈ (Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
          ∫ t in (x - y)..x, (fWeight r x y t : ℂ) * eC ((h : ℝ) * t / (d : ℝ))‖ ≤
      4 * (2 * (r : ℝ) / Real.pi) ^ r *
        ((d : ℝ)⁻¹ * y * (H : ℝ) * ((d : ℝ) / ((H : ℝ) * y)) ^ r) := by
  have hypos : 0 < y := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr1 : 1 ≤ r := by omega
  have hfp := fWeight_props hr1 (x := x) hypos
  let gFun : ℝ → ℂ := fun u => (fWeight r x y ((d : ℝ) * u) : ℂ)
  have hg_cont : Continuous gFun :=
    Complex.continuous_ofReal.comp (hfp.2.2.2.1.comp (continuous_const.mul continuous_id))
  let g : C(ℝ, ℂ) := ⟨gFun, hg_cont⟩
  have hg_supp : ∀ u : ℝ, u ≤ 0 ∨ x / (d : ℝ) ≤ u → gFun u = 0 := by
    intro u hu
    suffices fWeight r x y ((d : ℝ) * u) = 0 by simp [gFun, this]
    refine hfp.2.2.1 _ ?_
    rcases hu with h1 | h2
    · left; nlinarith
    · right; rwa [div_le_iff₀' hdpos] at h2
  have h_norm : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ => ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ := by
    intro K
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
    have hR0 : 0 ≤ max R 0 := le_max_right R 0
    let B : ℤ := ⌈max R 0 + x / (d : ℝ) + 1⌉
    refine summable_of_ne_finset_zero (s := Finset.Icc (-B) B) fun n hn => ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    suffices hzero : (g.comp (ContinuousMap.addRight n)).restrict K = 0 by simp [hzero]
    ext ⟨u, hu⟩
    have habs : |u| ≤ R := by
      have := hR hu; rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have hu_le : |u| ≤ max R 0 := habs.trans (le_max_left R 0)
    have hBn : max R 0 + x / (d : ℝ) + 1 ≤ (B : ℝ) := Int.le_ceil _
    change gFun (u + (n : ℝ)) = 0
    refine hg_supp (u + (n : ℝ)) ?_
    rcases hn with hlt | hgt
    · left
      have hn_le : (n : ℝ) ≤ -(B : ℝ) := by exact_mod_cast hlt.le
      have hxd : 0 ≤ x / (d : ℝ) := by positivity
      linarith [le_abs_self u]
    · right
      have hn_ge : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt.le
      linarith [neg_abs_le u]
  have hFg_eq : ∀ h : ℤ,
      𝓕 gFun (h : ℝ) =
        ((d : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, (fWeight r x y t : ℂ) * eC (-(h : ℝ) * t / (d : ℝ)) := by
    intro h
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hrew : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * (h : ℝ)) * Complex.I) • gFun v) =
        fun v => (fWeight r x y ((d : ℝ) * v) : ℂ) * eC (-(h : ℝ) * ((d : ℝ) * v) / (d : ℝ)) := by
      ext v
      simp only [gFun, smul_eq_mul, eC]
      rw [mul_comm]
      congr 2
      have harg : (-(h : ℝ) * ((d : ℝ) * v) / (d : ℝ)) = -(h : ℝ) * v := by
        field_simp [hdpos.ne']
      rw [harg]
      push_cast; ring
    rw [hrew, Measure.integral_comp_mul_left
      (fun t : ℝ => (fWeight r x y t : ℂ) * eC (-(h : ℝ) * t / (d : ℝ))) (d : ℝ),
      abs_of_pos (inv_pos.mpr hdpos), Complex.real_smul, Complex.ofReal_inv]
  have hFg_bound : ∀ h : ℤ, h ≠ 0 →
      ‖𝓕 gFun (h : ℝ)‖ ≤
        (d : ℝ)⁻¹ * y * (2 * (r : ℝ) * (d : ℝ) / (Real.pi * y)) ^ r * ((|h| : ℝ)⁻¹) ^ r := by
    intro h hh
    rw [hFg_eq h, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdpos]
    have hξ : -(h : ℝ) / (d : ℝ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hh)) hdpos.ne'
    have harg : (fun t : ℝ => (fWeight r x y t : ℂ) * eC (-(h : ℝ) * t / (d : ℝ))) =
        fun t => (fWeight r x y t : ℂ) * eC ((-(h : ℝ) / (d : ℝ)) * t) := by
      ext t; congr 2; ring
    rw [harg]
    have hb := norm_fourier_fWeight_le hr1 (x := x) hypos hξ
    rw [abs_div, abs_neg, abs_of_pos hdpos] at hb
    have hsimp : (2 * (r : ℝ) / (Real.pi * y * (|(h : ℝ)| / (d : ℝ)))) ^ r =
        (2 * (r : ℝ) * (d : ℝ) / (Real.pi * y)) ^ r * ((|h| : ℝ)⁻¹) ^ r := by
      rw [← mul_pow]
      congr 1
      have habs : |(h : ℝ)| = (|h| : ℝ) := by simp
      rw [habs]
      have habs_ne : (|h| : ℝ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hh
      field_simp [Real.pi_ne_zero, hypos.ne', hdpos.ne', habs_ne]
    rw [hsimp] at hb
    calc (d : ℝ)⁻¹ * ‖∫ t : ℝ, (fWeight r x y t : ℂ) * eC ((-(h : ℝ) / (d : ℝ)) * t)‖
        ≤ (d : ℝ)⁻¹ * (y * ((2 * (r : ℝ) * (d : ℝ) / (Real.pi * y)) ^ r * ((|h| : ℝ)⁻¹) ^ r)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (d : ℝ)⁻¹ * y * (2 * (r : ℝ) * (d : ℝ) / (Real.pi * y)) ^ r * ((|h| : ℝ)⁻¹) ^ r := by ring
  have htail1 := summable_and_tsum_inv_pow_tail hr (H := 1) le_rfl
  have h_sum_norm : Summable (fun h : ℤ => ‖𝓕 gFun (h : ℝ)‖) := by
    let C0 : ℝ := (d : ℝ)⁻¹ * y * (2 * (r : ℝ) * (d : ℝ) / (Real.pi * y)) ^ r
    have hdom : Summable (fun h : ℤ => if h = 0 then ‖𝓕 gFun 0‖ else C0 * ((|h| : ℝ)⁻¹) ^ r) := by
      have h1 : Summable (fun h : ℤ => C0 * (if (1 : ℤ) ≤ |h| then ((|h| : ℝ)⁻¹) ^ r else 0)) :=
        htail1.1.mul_left C0
      refine h1.congr_cofinite ?_
      have hfin : ({h : ℤ | ¬ h ≠ 0} : Set ℤ).Finite := by
        simp
      filter_upwards [Filter.eventually_cofinite.mpr hfin] with h hh
      have h1h : (1 : ℤ) ≤ |h| := Int.one_le_abs hh
      simp [hh, h1h]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) hdom
    split_ifs with hh
    · subst hh; simp
    · exact hFg_bound h hh
  have h_sum : Summable (fun h : ℤ => 𝓕 gFun (h : ℝ)) := h_sum_norm.of_norm
  have hpois := Real.tsum_eq_tsum_fourier (f := g) h_norm h_sum 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one, g,
    ContinuousMap.coe_mk] at hpois
  have hlhs : (∑' n : ℤ, gFun (n : ℝ)) = (multSum (fWeight r x y) ⌊x⌋₊ d : ℂ) :=
    tsum_fWeight_mul_eq_multSum hr1 hd hx hy1 hy2
  rw [hlhs] at hpois
  have hneg_tsum : (∑' h : ℤ, 𝓕 gFun (h : ℝ)) = ∑' h : ℤ, 𝓕 gFun ((-h : ℤ) : ℝ) :=
    (Equiv.neg ℤ).tsum_eq (fun h : ℤ => 𝓕 gFun (h : ℝ)) |>.symm
  rw [hneg_tsum] at hpois
  have hneg_sum : Summable (fun h : ℤ => 𝓕 gFun ((-h : ℤ) : ℝ)) :=
    h_sum.comp_injective neg_injective
  have hneg_sum_norm : Summable (fun h : ℤ => ‖𝓕 gFun ((-h : ℤ) : ℝ)‖) :=
    h_sum_norm.comp_injective neg_injective
  let S_mid : Finset ℤ := Finset.Ioo (-(H : ℤ)) (H : ℤ)
  have hsplit_tsum :
      (∑' h : ℤ, 𝓕 gFun ((-h : ℤ) : ℝ)) =
        (∑ h ∈ S_mid, 𝓕 gFun ((-h : ℤ) : ℝ)) +
        (∑' h : ℤ, if h ∈ S_mid then (0 : ℂ) else 𝓕 gFun ((-h : ℤ) : ℝ)) := by
    have h1 := hneg_sum.sum_add_tsum_compl (s := S_mid)
    rw [← h1]
    congr 1
    rw [tsum_subtype (S_mid : Set ℤ)ᶜ (fun h : ℤ => 𝓕 gFun ((-h : ℤ) : ℝ))]
    congr 1; ext h
    by_cases hh : h ∈ S_mid <;> simp [hh]
  rw [hsplit_tsum] at hpois
  have h0_mem : (0 : ℤ) ∈ S_mid := by
    simp only [S_mid, Finset.mem_Ioo]; omega
  have hS_split : (∑ h ∈ S_mid, 𝓕 gFun ((-h : ℤ) : ℝ)) =
      𝓕 gFun 0 + ∑ h ∈ S_mid.filter (· ≠ 0), 𝓕 gFun ((-h : ℤ) : ℝ) := by
    have h0eq : S_mid = insert 0 (S_mid.filter (· ≠ 0)) := by
      ext h; simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hh; by_cases h0 : h = 0 <;> simp [h0, hh]
      · rintro (rfl | ⟨hh, _⟩); exact h0_mem; exact hh
    conv_lhs => rw [h0eq]
    rw [Finset.sum_insert (by simp)]
    simp
  have hF0 : 𝓕 gFun 0 = (((y / 2) / (d : ℝ) : ℝ) : ℂ) := by
    have h := hFg_eq 0
    simp only [Int.cast_zero, neg_zero, zero_mul, zero_div, eC_zero, mul_one] at h
    have hintC : (∫ t : ℝ, (fWeight r x y t : ℂ)) = ((∫ t : ℝ, fWeight r x y t : ℝ) : ℂ) :=
      integral_ofReal
    rw [h, hintC, hfp.2.2.2.2.2]
    push_cast; ring
  have hF_interval : ∀ h : ℤ,
      𝓕 gFun ((-h : ℤ) : ℝ) =
        ((d : ℝ)⁻¹ : ℂ) *
          ∫ t in (x - y)..x, (fWeight r x y t : ℂ) * eC ((h : ℝ) * t / (d : ℝ)) := by
    intro h
    rw [hFg_eq (-h)]
    simp only [Int.cast_neg, neg_neg]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hout : t ≤ x - y ∨ x ≤ t := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2.le
    simp [hfp.2.2.1 t hout]
  have hrem_eq :
      (remA (fWeight r x y) ⌊x⌋₊ d (y / 2) : ℂ) -
        ((d : ℝ)⁻¹ : ℂ) *
          ∑ h ∈ S_mid.filter (· ≠ 0),
            ∫ t in (x - y)..x, (fWeight r x y t : ℂ) * eC ((h : ℝ) * t / (d : ℝ)) =
      ∑' h : ℤ, if h ∈ S_mid then (0 : ℂ) else 𝓕 gFun ((-h : ℤ) : ℝ) := by
    unfold remA
    rw [Complex.ofReal_sub, hpois, hS_split, hF0, Finset.mul_sum]
    have hsum_eq : ∑ h ∈ S_mid.filter (· ≠ 0), 𝓕 gFun ((-h : ℤ) : ℝ) =
        ∑ h ∈ S_mid.filter (· ≠ 0),
          ((d : ℝ)⁻¹ : ℂ) *
            ∫ t in (x - y)..x, (fWeight r x y t : ℂ) * eC ((h : ℝ) * t / (d : ℝ)) :=
      Finset.sum_congr rfl fun h _ => hF_interval h
    rw [hsum_eq]
    ring
  rw [hrem_eq]
  have htail_norm_sum : Summable (fun h : ℤ => ‖if h ∈ S_mid then (0 : ℂ) else 𝓕 gFun ((-h : ℤ) : ℝ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) hneg_sum_norm
    split_ifs <;> simp
  have htailH := summable_and_tsum_inv_pow_tail hr hH
  let C0 : ℝ := (d : ℝ)⁻¹ * y * (2 * (r : ℝ) * (d : ℝ) / (Real.pi * y)) ^ r
  have hterm_le : ∀ h : ℤ,
      ‖if h ∈ S_mid then (0 : ℂ) else 𝓕 gFun ((-h : ℤ) : ℝ)‖ ≤
        C0 * (if (H : ℤ) ≤ |h| then ((|h| : ℝ)⁻¹) ^ r else 0) := by
    intro h
    by_cases hh : h ∈ S_mid
    · simp [hh]; split_ifs <;> positivity
    · have habsH : (H : ℤ) ≤ |h| := by
        simp only [S_mid, Finset.mem_Ioo, not_and_or, not_lt] at hh
        rcases hh with h1 | h2
        · rw [abs_of_nonpos (by omega)]; omega
        · rw [abs_of_nonneg (by omega)]; omega
      have hne0 : (-h : ℤ) ≠ 0 := by
        intro heq
        have hh0 : h = 0 := by omega
        subst hh0
        simp at habsH
        omega
      simp only [hh, ↓reduceIte, habsH]
      have hb := hFg_bound (-h) hne0
      simpa [C0, abs_neg] using hb
  calc ‖∑' h : ℤ, if h ∈ S_mid then (0 : ℂ) else 𝓕 gFun ((-h : ℤ) : ℝ)‖
      ≤ ∑' h : ℤ, ‖if h ∈ S_mid then (0 : ℂ) else 𝓕 gFun ((-h : ℤ) : ℝ)‖ :=
        norm_tsum_le_tsum_norm htail_norm_sum
    _ ≤ ∑' h : ℤ, C0 * (if (H : ℤ) ≤ |h| then ((|h| : ℝ)⁻¹) ^ r else 0) :=
        htail_norm_sum.tsum_le_tsum hterm_le (htailH.1.mul_left C0)
    _ = C0 * ∑' h : ℤ, (if (H : ℤ) ≤ |h| then ((|h| : ℝ)⁻¹) ^ r else 0) := tsum_mul_left
    _ ≤ C0 * (4 * (H : ℝ) * ((H : ℝ)⁻¹) ^ r) :=
        mul_le_mul_of_nonneg_left htailH.2 (by positivity)
    _ = 4 * (2 * (r : ℝ) / Real.pi) ^ r *
        ((d : ℝ)⁻¹ * y * (H : ℝ) * ((d : ℝ) / ((H : ℝ) * y)) ^ r) := by
        dsimp [C0]
        have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
        have hpow_eq : (2 * (r : ℝ) * (d : ℝ) / (Real.pi * y)) ^ r * ((H : ℝ)⁻¹) ^ r =
            (2 * (r : ℝ) / Real.pi) ^ r * ((d : ℝ) / ((H : ℝ) * y)) ^ r := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          field_simp [Real.pi_ne_zero, hypos.ne', hHpos.ne']
        calc (d : ℝ)⁻¹ * y * (2 * (r : ℝ) * (d : ℝ) / (Real.pi * y)) ^ r *
              (4 * (H : ℝ) * ((H : ℝ)⁻¹) ^ r)
            = 4 * ((d : ℝ)⁻¹ * y * (H : ℝ)) *
              ((2 * (r : ℝ) * (d : ℝ) / (Real.pi * y)) ^ r * ((H : ℝ)⁻¹) ^ r) := by ring
          _ = 4 * ((d : ℝ)⁻¹ * y * (H : ℝ)) *
              ((2 * (r : ℝ) / Real.pi) ^ r * ((d : ℝ) / ((H : ℝ) * y)) ^ r) := by rw [hpow_eq]
          _ = 4 * (2 * (r : ℝ) / Real.pi) ^ r *
              ((d : ℝ)⁻¹ * y * (H : ℝ) * ((d : ℝ) / ((H : ℝ) * y)) ^ r) := by ring

lemma abs_remA_fWeight_le_of_H1 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    {x y : ℝ} (hx : 16 ≤ x) (hy1 : 1 ≤ y) (hy2 : y ≤ x / 2) :
    |remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| ≤
      4 * (2 * (r : ℝ) / Real.pi) ^ r * ((d : ℝ) / y) ^ (r - 1) := by
  have h1 := remA_fWeight_poisson_trunc hr hd (H := 1) le_rfl hx hy1 hy2
  have hempty : (Finset.Ioo (-(1 : ℤ)) (1 : ℤ)).filter (· ≠ 0) = ∅ := by
    ext h; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
  simp only [Nat.cast_one, mul_one, one_mul] at h1
  rw [hempty, Finset.sum_empty, mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs] at h1
  refine h1.trans_eq ?_
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hypos : 0 < y := by linarith
  have hr1 : r = (r - 1) + 1 := by omega
  have hpow : (d : ℝ)⁻¹ * y * ((d : ℝ) / y) ^ r = ((d : ℝ) / y) ^ (r - 1) := by
    conv_lhs => rw [hr1, pow_succ]
    field_simp [hdpos.ne', hypos.ne']
  rw [hpow]

/-! ### 4. Circle method orthogonality and discrete Abel summation -/

lemma integral_eC_int (m : ℤ) :
    ∫ α in (0 : ℝ)..1, eC (α * (m : ℝ)) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp [eC_zero]
  · have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hden : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hmR
    let F : ℝ → ℂ := fun α => (2 * Real.pi * Complex.I * (m : ℂ))⁻¹ * eC (α * (m : ℝ))
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (eC (α * (m : ℝ))) α := by
      intro α _
      have h1 : HasDerivAt (fun t : ℝ => t * (m : ℝ)) (m : ℝ) α := by
        simpa using (hasDerivAt_id α).mul_const (m : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => eC (t * (m : ℝ)))
          (2 * Real.pi * Complex.I * eC (α * (m : ℝ)) * (m : ℂ)) α := by
        have hc := (hasDerivAt_eC (α * (m : ℝ))).scomp α h1
        simpa [Function.comp_def, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using hc
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hmR
      convert h2.const_mul (2 * Real.pi * Complex.I * (m : ℂ))⁻¹ using 1
      field_simp [hden, hmC]
    have hint : IntervalIntegrable (fun α : ℝ => eC (α * (m : ℝ))) volume 0 1 :=
      (continuous_eC.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, one_mul, zero_mul, eC_int, eC_zero, sub_self]

lemma abel_summation_Ioc {K K₁ : ℕ} (hK : K < K₁) (f g : ℕ → ℂ)
    {M_f D_f B_g : ℝ} (hMf : 0 ≤ M_f) (hDf : 0 ≤ D_f) (hBg : 0 ≤ B_g)
    (hf : ‖f K₁‖ ≤ M_f)
    (hdiff : ∀ k ∈ Finset.Ico (K + 1) K₁, ‖f (k + 1) - f k‖ ≤ D_f)
    (hg : ∀ j ∈ Finset.Ioc K K₁, ‖∑ k ∈ Finset.Ioc K j, g k‖ ≤ B_g) :
    ‖∑ k ∈ Finset.Ioc K K₁, f k * g k‖ ≤ (M_f + ((K₁ - K : ℕ) : ℝ) * D_f) * B_g := by
  let G : ℕ → ℂ := fun j => ∑ k ∈ Finset.Ioc K j, g k
  have hG0 : G K = 0 := by simp [G]
  have hGstep : ∀ k, K + 1 ≤ k → g k = G k - G (k - 1) := by
    intro k hk
    dsimp [G]
    have hIoc : Finset.Ioc K k = insert k (Finset.Ioc K (k - 1)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp; omega)]
    ring
  have hid : ∑ k ∈ Finset.Ioc K K₁, f k * g k =
      f K₁ * G K₁ - ∑ k ∈ Finset.Ico (K + 1) K₁, (f (k + 1) - f k) * G k := by
    have hrew : ∑ k ∈ Finset.Ioc K K₁, f k * g k =
        ∑ k ∈ Finset.Ioc K K₁, f k * (G k - G (k - 1)) :=
      Finset.sum_congr rfl fun k hk => by
        rw [hGstep k (by have := (Finset.mem_Ioc.mp hk).1; omega)]
    rw [hrew]
    clear hf hdiff hg hrew
    induction K₁, hK using Nat.le_induction with
    | base =>
      have hIoc : Finset.Ioc K (K + 1) = {K + 1} := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [hIoc, Finset.sum_singleton, Nat.add_sub_cancel, hG0, sub_zero]
      simp
    | succ m hm ih =>
      have hIoc : Finset.Ioc K (m + 1) = insert (m + 1) (Finset.Ioc K m) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Finset.Ico (K + 1) (m + 1) = insert m (Finset.Ico (K + 1) m) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      ring
  rw [hid]
  calc ‖f K₁ * G K₁ - ∑ k ∈ Finset.Ico (K + 1) K₁, (f (k + 1) - f k) * G k‖
      ≤ ‖f K₁ * G K₁‖ + ‖∑ k ∈ Finset.Ico (K + 1) K₁, (f (k + 1) - f k) * G k‖ := norm_sub_le _ _
    _ ≤ ‖f K₁‖ * ‖G K₁‖ + ∑ k ∈ Finset.Ico (K + 1) K₁, ‖(f (k + 1) - f k) * G k‖ := by
        rw [norm_mul]; gcongr; exact norm_sum_le _ _
    _ ≤ M_f * B_g + ∑ _k ∈ Finset.Ico (K + 1) K₁, (D_f * B_g) := by
        refine add_le_add (mul_le_mul hf (hg K₁ (Finset.mem_Ioc.mpr ⟨hK, le_rfl⟩))
          (norm_nonneg _) hMf) (Finset.sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        have hkmem : k ∈ Finset.Ioc K K₁ := by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
          exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        exact mul_le_mul (hdiff k hk) (hg k hkmem) (norm_nonneg _) hDf
    _ = M_f * B_g + ((K₁ - (K + 1) : ℕ) : ℝ) * (D_f * B_g) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ M_f * B_g + ((K₁ - K : ℕ) : ℝ) * (D_f * B_g) := by
        gcongr
        exact Nat.le_succ K
    _ = (M_f + ((K₁ - K : ℕ) : ℝ) * D_f) * B_g := by ring

end

end IwaniecLaborde
