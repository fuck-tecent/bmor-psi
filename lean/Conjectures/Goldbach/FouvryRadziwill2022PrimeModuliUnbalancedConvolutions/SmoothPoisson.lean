import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common

open Finset BigOperators MeasureTheory
open scoped FourierTransform

namespace FouvryRadziwill

private noncomputable def box0 : ℝ → ℝ :=
  Set.indicator (Set.Icc (3 / 4 : ℝ) (9 / 4 : ℝ)) (fun _ => (1 : ℝ))

private noncomputable def avgBox (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * h)) * ∫ u in (x - h)..(x + h), f u

noncomputable def psiBump (r : ℕ) : ℝ → ℝ :=
  (avgBox (1 / (4 * (r : ℝ))))^[r] box0

noncomputable def psiHat (r : ℕ) (ξ : ℝ) : ℂ :=
  ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ), (psiBump r t : ℂ) * BettinChandee.eC (-ξ * t)

private lemma box0_nonneg (t : ℝ) : 0 ≤ box0 t := by
  unfold box0 Set.indicator
  split_ifs <;> norm_num

private lemma box0_le_one (t : ℝ) : box0 t ≤ 1 := by
  unfold box0 Set.indicator
  split_ifs <;> norm_num

private lemma box0_eq_one {t : ℝ} (ht1 : 3 / 4 ≤ t) (ht2 : t ≤ 9 / 4) : box0 t = 1 := by
  unfold box0
  exact Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht1, ht2⟩) _

private lemma box0_eq_zero {t : ℝ} (ht : t < 3 / 4 ∨ 9 / 4 < t) : box0 t = 0 := by
  unfold box0
  apply Set.indicator_of_notMem
  intro hmem
  rcases ht with h | h <;> linarith [hmem.1, hmem.2]

private lemma box0_measurable : Measurable box0 := by
  unfold box0
  exact measurable_const.indicator measurableSet_Icc

private lemma box0_integrable : Integrable box0 volume := by
  unfold box0
  exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

private lemma box0_intervalIntegrable (a b : ℝ) : IntervalIntegrable box0 volume a b :=
  box0_integrable.intervalIntegrable

private lemma box0_integral : ∫ t : ℝ, box0 t = 3 / 2 := by
  unfold box0
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc]
  norm_num

private lemma avgBox_nonneg {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (x : ℝ) :
    0 ≤ avgBox h f x := by
  unfold avgBox
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg (by linarith) fun u _ => hf u

private lemma avgBox_le_one {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hint : ∀ a b, IntervalIntegrable f volume a b) (hf : ∀ t, f t ≤ 1) (x : ℝ) :
    avgBox h f x ≤ 1 := by
  unfold avgBox
  have hle : ∫ u in (x - h)..(x + h), f u ≤ ∫ _ in (x - h)..(x + h), (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
      fun u _ => hf u
  have hconst : (∫ _ in (x - h)..(x + h), (1 : ℝ)) = 2 * h := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  rw [hconst] at hle
  have h2h : 0 < 2 * h := by positivity
  calc
    1 / (2 * h) * ∫ u in (x - h)..(x + h), f u ≤ 1 / (2 * h) * (2 * h) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := by field_simp [h2h.ne']

private lemma avgBox_eq_one {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} {c d : ℝ}
    (hf : ∀ u, c ≤ u → u ≤ d → f u = 1) {x : ℝ} (hx1 : c + h ≤ x) (hx2 : x ≤ d - h) :
    avgBox h f x = 1 := by
  unfold avgBox
  have hcongr : ∫ u in (x - h)..(x + h), f u = ∫ _ in (x - h)..(x + h), (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact hf u (by linarith [hu.1]) (by linarith [hu.2])
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h2h : (2 * h) ≠ 0 := by positivity
  field_simp [h2h]
  ring

private lemma avgBox_eq_zero {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ u, u < a ∨ b < u → f u = 0) {x : ℝ} (hx : x < a - h ∨ b + h < x) :
    avgBox h f x = 0 := by
  unfold avgBox
  have hcongr : ∫ u in (x - h)..(x + h), f u = ∫ _ in (x - h)..(x + h), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    rcases hx with hlt | hgt
    · exact hf u (Or.inl (by linarith [hu.2]))
    · exact hf u (Or.inr (by linarith [hu.1]))
  rw [hcongr, intervalIntegral.integral_zero, mul_zero]

private lemma avgBox_continuous {h : ℝ} {f : ℝ → ℝ}
    (hint : ∀ a b, IntervalIntegrable f volume a b) : Continuous (avgBox h f) := by
  have hprim : Continuous (fun y : ℝ => ∫ u in (0 : ℝ)..y, f u) :=
    intervalIntegral.continuous_primitive hint 0
  have heq : avgBox h f = fun x =>
      (1 / (2 * h)) * ((∫ u in (0 : ℝ)..(x + h), f u) - (∫ u in (0 : ℝ)..(x - h), f u)) := by
    ext x
    unfold avgBox
    congr 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (x - h)) (hint (x - h) (x + h))
    linarith
  rw [heq]
  exact continuous_const.mul
    ((hprim.comp (continuous_id.add continuous_const)).sub
      (hprim.comp (continuous_id.sub continuous_const)))

private lemma integrable_of_bounded_support {f : ℝ → ℝ} (hm : Measurable f)
    (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) {a b : ℝ}
    (hsupp : ∀ t, t < a ∨ b < t → f t = 0) : Integrable f volume := by
  have hind : Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  refine hind.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]
  by_cases ht : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem ht]
    exact h1 t
  · rw [Set.indicator_of_notMem ht]
    have hout : t < a ∨ b < t := by
      by_contra hcon
      push Not at hcon
      exact ht ⟨hcon.1, hcon.2⟩
    rw [hsupp t hout]

private lemma iter_avgBox_props {h : ℝ} (hh : 0 < h) (k : ℕ) :
    (∀ t, 0 ≤ (avgBox h)^[k] box0 t) ∧
    (∀ t, (avgBox h)^[k] box0 t ≤ 1) ∧
    (∀ t, 3 / 4 + (k : ℝ) * h ≤ t → t ≤ 9 / 4 - (k : ℝ) * h → (avgBox h)^[k] box0 t = 1) ∧
    (∀ t, t < 3 / 4 - (k : ℝ) * h ∨ 9 / 4 + (k : ℝ) * h < t → (avgBox h)^[k] box0 t = 0) ∧
    Measurable ((avgBox h)^[k] box0) ∧
    Integrable ((avgBox h)^[k] box0) volume ∧
    (∀ a b, IntervalIntegrable ((avgBox h)^[k] box0) volume a b) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero, sub_zero]
    exact ⟨box0_nonneg, box0_le_one, fun _ h1 h2 => box0_eq_one h1 h2,
      fun _ ht => box0_eq_zero ht, box0_measurable, box0_integrable, box0_intervalIntegrable⟩
  | succ n ih =>
    rcases ih with ⟨hnn, hle1, hone, hzero, _, _, hint⟩
    have hstep : (avgBox h)^[n + 1] box0 = avgBox h ((avgBox h)^[n] box0) :=
      Function.iterate_succ_apply' (avgBox h) n box0
    rw [hstep]
    have hnn' : ∀ t, 0 ≤ avgBox h ((avgBox h)^[n] box0) t := avgBox_nonneg hh hnn
    have hle1' : ∀ t, avgBox h ((avgBox h)^[n] box0) t ≤ 1 := avgBox_le_one hh hint hle1
    have hone' : ∀ t, 3 / 4 + ((n + 1 : ℕ) : ℝ) * h ≤ t →
        t ≤ 9 / 4 - ((n + 1 : ℕ) : ℝ) * h → avgBox h ((avgBox h)^[n] box0) t = 1 := by
      intro t ht1 ht2
      push_cast at ht1 ht2
      exact avgBox_eq_one hh hone (by linarith) (by linarith)
    have hzero' : ∀ t, t < 3 / 4 - ((n + 1 : ℕ) : ℝ) * h ∨
        9 / 4 + ((n + 1 : ℕ) : ℝ) * h < t → avgBox h ((avgBox h)^[n] box0) t = 0 := by
      intro t ht
      push_cast at ht
      refine avgBox_eq_zero hh hzero ?_
      rcases ht with hlt | hgt
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hcont' : Continuous (avgBox h ((avgBox h)^[n] box0)) := avgBox_continuous hint
    have hmeas' : Measurable (avgBox h ((avgBox h)^[n] box0)) := hcont'.measurable
    have hinteg' : Integrable (avgBox h ((avgBox h)^[n] box0)) volume :=
      integrable_of_bounded_support hmeas' hnn' hle1' hzero'
    exact ⟨hnn', hle1', hone', hzero', hmeas', hinteg', fun a b => hinteg'.intervalIntegrable⟩

lemma psiBump_nonneg (r : ℕ) (t : ℝ) : 0 ≤ psiBump r t := by
  by_cases hr : r = 0
  · subst hr; exact box0_nonneg t
  · have hpos : (0 : ℝ) < 1 / (4 * (r : ℝ)) := by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
      positivity
    exact (iter_avgBox_props hpos r).1 t

lemma psiBump_le_one (r : ℕ) (t : ℝ) : psiBump r t ≤ 1 := by
  by_cases hr : r = 0
  · subst hr; exact box0_le_one t
  · have hpos : (0 : ℝ) < 1 / (4 * (r : ℝ)) := by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
      positivity
    exact (iter_avgBox_props hpos r).2.1 t

lemma psiBump_eq_one {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    psiBump r t = 1 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hpos : (0 : ℝ) < 1 / (4 * (r : ℝ)) := by positivity
  have hprod : (r : ℝ) * (1 / (4 * (r : ℝ))) = 1 / 4 := by
    field_simp [hrpos.ne']
  exact (iter_avgBox_props hpos r).2.2.1 t (by linarith) (by linarith)

private lemma psiBump_eq_zero_all (r : ℕ) {t : ℝ} (ht : t < 1 / 2 ∨ 5 / 2 < t) :
    psiBump r t = 0 := by
  by_cases hr : r = 0
  · subst hr
    apply box0_eq_zero
    rcases ht with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  · have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hpos : (0 : ℝ) < 1 / (4 * (r : ℝ)) := by positivity
    have hprod : (r : ℝ) * (1 / (4 * (r : ℝ))) = 1 / 4 := by
      field_simp [hrpos.ne']
    refine (iter_avgBox_props hpos r).2.2.2.1 t ?_
    rcases ht with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]

lemma psiBump_eq_zero {r : ℕ} (_hr : 1 ≤ r) {t : ℝ} (ht : t < 1 / 2 ∨ 5 / 2 < t) :
    psiBump r t = 0 :=
  psiBump_eq_zero_all r ht

lemma psiBump_continuous {r : ℕ} (hr : 1 ≤ r) : Continuous (psiBump r) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hpos : (0 : ℝ) < 1 / (4 * (r : ℝ)) := by positivity
  have heq : psiBump r =
      avgBox (1 / (4 * (r : ℝ))) ((avgBox (1 / (4 * (r : ℝ))))^[r - 1] box0) := by
    unfold psiBump
    rw [← Function.iterate_succ_apply' (avgBox (1 / (4 * (r : ℝ)))) (r - 1) box0]
    congr 1
    omega
  rw [heq]
  exact avgBox_continuous (iter_avgBox_props hpos (r - 1)).2.2.2.2.2.2

private lemma psiBump_integrable (r : ℕ) : Integrable (psiBump r) volume := by
  by_cases hr : r = 0
  · subst hr; exact box0_integrable
  · have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hpos : (0 : ℝ) < 1 / (4 * (r : ℝ)) := by positivity
    exact (iter_avgBox_props hpos r).2.2.2.2.2.1

lemma psiHat_eq_integral (r : ℕ) (ξ : ℝ) :
    psiHat r ξ = ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      (psiBump r t : ℂ) * BettinChandee.eC (-ξ * t) := rfl

private lemma psiHat_eq_full_integral (r : ℕ) (ξ : ℝ) :
    psiHat r ξ = ∫ t : ℝ, (psiBump r t : ℂ) * BettinChandee.eC (-ξ * t) := by
  unfold psiHat
  rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 2 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with t ht
  by_cases hmem : t ∈ Set.Ioc (1 / 2 : ℝ) (5 / 2 : ℝ)
  · rw [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem]
    have hout : t < 1 / 2 ∨ 5 / 2 < t := by
      by_contra hcon
      push Not at hcon
      have hgt : 1 / 2 < t := lt_of_le_of_ne hcon.1 ht.symm
      exact hmem ⟨hgt, hcon.2⟩
    rw [psiBump_eq_zero_all r hout, Complex.ofReal_zero, zero_mul]

private lemma fourier_avgBox {h : ℝ} (_hh : 0 < h) {f : ℝ → ℝ}
    (hm : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (hint : Integrable f volume) (ξ : ℝ) :
    ∫ t : ℝ, (avgBox h f t : ℂ) * BettinChandee.eC (-ξ * t) =
      ((1 / (2 * (h : ℂ))) * ∫ v in (-h)..h, BettinChandee.eC (-ξ * v)) *
        (∫ u : ℝ, (f u : ℂ) * BettinChandee.eC (-ξ * u)) := by
  have hstep1 : ∀ t : ℝ, (avgBox h f t : ℂ) * BettinChandee.eC (-ξ * t) =
      (1 / (2 * (h : ℂ))) *
        ∫ v in (-h)..h, (f (t - v) : ℂ) * BettinChandee.eC (-ξ * t) := by
    intro t
    unfold avgBox
    have hcomp : (∫ u in (t - h)..(t + h), f u) = ∫ v in (-h)..h, f (t - v) := by
      have hsub := intervalIntegral.integral_comp_sub_left (f := f) (a := -h) (b := h) t
      rw [sub_neg_eq_add] at hsub
      exact hsub.symm
    rw [hcomp]
    push_cast
    rw [← intervalIntegral.integral_ofReal, mul_assoc, ← intervalIntegral.integral_mul_const]
  simp_rw [hstep1]
  rw [integral_const_mul]
  have hcont_eC : Continuous (fun x : ℝ => BettinChandee.eC x) := by
    unfold BettinChandee.eC
    fun_prop
  have hprod_meas : Measurable (Function.uncurry fun v t : ℝ =>
      (f (t - v) : ℂ) * BettinChandee.eC (-ξ * t)) := by
    refine (Complex.continuous_ofReal.measurable.comp
      (hm.comp (measurable_snd.sub measurable_fst))).mul ?_
    exact hcont_eC.measurable.comp (measurable_const.mul measurable_snd)
  have hslice_int : ∀ v : ℝ, Integrable (fun t : ℝ =>
      (f (t - v) : ℂ) * BettinChandee.eC (-ξ * t)) volume := by
    intro v
    have hft : Integrable (fun t : ℝ => f (t - v)) volume := hint.comp_sub_right v
    refine hft.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact ((Complex.continuous_ofReal.measurable.comp
        (hm.comp (measurable_id.sub measurable_const))).mul
        (hcont_eC.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 _),
        BettinChandee.norm_eC, mul_one]
  have hprod_int : Integrable
      (Function.uncurry fun v t : ℝ => (f (t - v) : ℂ) * BettinChandee.eC (-ξ * t))
      ((volume.restrict (Set.uIoc (-h) h)).prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hprod_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hslice_int, ?_⟩
    have hconst_fn : (fun v : ℝ => ∫ t : ℝ,
        ‖(f (t - v) : ℂ) * BettinChandee.eC (-ξ * t)‖) = fun _ => ∫ u : ℝ, f u := by
      ext v
      have heq : (fun t : ℝ => ‖(f (t - v) : ℂ) * BettinChandee.eC (-ξ * t)‖) =
          fun t : ℝ => f (t - v) := by
        ext t
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 _),
          BettinChandee.norm_eC, mul_one]
      rw [heq, integral_sub_right_eq_self f v]
    dsimp only [Function.uncurry]
    rw [hconst_fn]
    have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (-h) h)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact measure_Ioc_lt_top
    exact integrable_const _
  rw [← MeasureTheory.intervalIntegral_integral_swap hprod_int]
  have hinner : ∀ v : ℝ,
      ∫ t : ℝ, (f (t - v) : ℂ) * BettinChandee.eC (-ξ * t) =
        BettinChandee.eC (-ξ * v) * ∫ u : ℝ, (f u : ℂ) * BettinChandee.eC (-ξ * u) := by
    intro v
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun t : ℝ => (f (t - v) : ℂ) * BettinChandee.eC (-ξ * t)) v
    rw [← hshift]
    have hsimp : (fun u : ℝ => (f (u + v - v) : ℂ) * BettinChandee.eC (-ξ * (u + v))) =
        fun u : ℝ => BettinChandee.eC (-ξ * v) * ((f u : ℂ) * BettinChandee.eC (-ξ * u)) := by
      ext u
      rw [add_sub_cancel_right]
      have harg : -ξ * (u + v) = -ξ * v + -ξ * u := by ring
      rw [harg, BettinChandee.eC_add]
      ring
    rw [hsimp, integral_const_mul]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, mul_assoc]

private lemma norm_box_multiplier_le {h : ℝ} (hh : 0 < h) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖(1 / (2 * (h : ℂ))) * ∫ v in (-h)..h, BettinChandee.eC (-ξ * v)‖ ≤
      1 / (2 * h * Real.pi * |ξ|) := by
  let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))
  have hc0 : c ≠ 0 := by
    dsimp [c]
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hξ]
  have hderiv : ∀ v ∈ Set.uIcc (-h) h,
      HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
        (BettinChandee.eC (-ξ * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) v := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c v := by
      simpa using h1.const_mul c
    have h3 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        (Complex.exp (c * (v : ℂ)) * c) v := h2.cexp
    have h4 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (c * (v : ℂ)) * c / c) v := h3.div_const c
    rw [mul_div_cancel_right₀ _ hc0] at h4
    convert h4 using 1
    unfold BettinChandee.eC
    dsimp [c]
    congr 1
    push_cast
    ring
  have hint : IntervalIntegrable (fun v : ℝ => BettinChandee.eC (-ξ * v)) volume (-h) h := by
    have hcont : Continuous (fun v : ℝ => BettinChandee.eC (-ξ * v)) := by
      unfold BettinChandee.eC
      fun_prop
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hnorm_c : ‖c‖ = 2 * Real.pi * |ξ| := by
    dsimp [c]
    rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one]
  have hnorm_num : ‖Complex.exp (c * (h : ℂ)) - Complex.exp (c * ((-h : ℝ) : ℂ))‖ ≤ 2 := by
    have he1 : Complex.exp (c * (h : ℂ)) = BettinChandee.eC (-ξ * h) := by
      unfold BettinChandee.eC; dsimp [c]; congr 1; push_cast; ring
    have he2 : Complex.exp (c * ((-h : ℝ) : ℂ)) = BettinChandee.eC (ξ * h) := by
      unfold BettinChandee.eC; dsimp [c]; congr 1; push_cast; ring
    rw [he1, he2]
    calc
      ‖BettinChandee.eC (-ξ * h) - BettinChandee.eC (ξ * h)‖
        ≤ ‖BettinChandee.eC (-ξ * h)‖ + ‖BettinChandee.eC (ξ * h)‖ := norm_sub_le _ _
      _ = 2 := by rw [BettinChandee.norm_eC, BettinChandee.norm_eC]; norm_num
  have hsub : Complex.exp (c * (h : ℂ)) / c - Complex.exp (c * ((-h : ℝ) : ℂ)) / c =
      (Complex.exp (c * (h : ℂ)) - Complex.exp (c * ((-h : ℝ) : ℂ))) / c := by
    rw [sub_div]
  rw [hsub, norm_mul, norm_div, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, hnorm_c]
  have hpiξ : 0 < 2 * Real.pi * |ξ| := mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hξ)
  have h2h : 0 < 2 * h := by positivity
  calc
    1 / (2 * h) * (‖Complex.exp (c * (h : ℂ)) - Complex.exp (c * ((-h : ℝ) : ℂ))‖ /
        (2 * Real.pi * |ξ|))
      ≤ 1 / (2 * h) * (2 / (2 * Real.pi * |ξ|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right hnorm_num hpiξ.le
    _ = 1 / (2 * h * Real.pi * |ξ|) := by
        field_simp [h2h.ne', hpiξ.ne']

private lemma iter_avgBox_integral {h : ℝ} (hh : 0 < h) (k : ℕ) :
    ∫ t : ℝ, (avgBox h)^[k] box0 t = 3 / 2 := by
  induction k with
  | zero => exact box0_integral
  | succ n ih =>
    have hstep : (avgBox h)^[n + 1] box0 = avgBox h ((avgBox h)^[n] box0) :=
      Function.iterate_succ_apply' (avgBox h) n box0
    rw [hstep]
    have hprops := iter_avgBox_props hh n
    have hfour := fourier_avgBox hh hprops.2.2.2.2.1 hprops.1 hprops.2.2.2.2.2.1 0
    simp only [neg_zero, zero_mul, BettinChandee.eC_zero, mul_one,
      intervalIntegral.integral_const, Complex.real_smul] at hfour
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hmul1 : (1 / (2 * (h : ℂ))) * ((h - -h : ℝ) : ℂ) = 1 := by
      push_cast
      field_simp [hhC]
      ring
    rw [hmul1, one_mul, integral_complex_ofReal, integral_complex_ofReal] at hfour
    exact (Complex.ofReal_injective hfour).trans ih

private lemma psiBump_integral (r : ℕ) : ∫ t : ℝ, psiBump r t = 3 / 2 := by
  by_cases hr : r = 0
  · subst hr; exact box0_integral
  · have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hpos : (0 : ℝ) < 1 / (4 * (r : ℝ)) := by positivity
    exact iter_avgBox_integral hpos r

lemma psiHat_zero {r : ℕ} (_hr : 1 ≤ r) : psiHat r 0 = (3 / 2 : ℂ) := by
  rw [psiHat_eq_full_integral]
  simp only [neg_zero, zero_mul, BettinChandee.eC_zero, mul_one, integral_complex_ofReal]
  rw [psiBump_integral r]
  norm_num

lemma norm_psiHat_le (r : ℕ) (ξ : ℝ) : ‖psiHat r ξ‖ ≤ 3 / 2 := by
  rw [psiHat_eq_full_integral]
  calc
    ‖∫ t : ℝ, (psiBump r t : ℂ) * BettinChandee.eC (-ξ * t)‖
      ≤ ∫ t : ℝ, ‖(psiBump r t : ℂ) * BettinChandee.eC (-ξ * t)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, psiBump r t := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiBump_nonneg r t),
          BettinChandee.norm_eC, mul_one]
    _ = 3 / 2 := psiBump_integral r

private lemma iter_avgBox_fourier_decay {h : ℝ} (hh : 0 < h) (k : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ t : ℝ, ((avgBox h)^[k] box0 t : ℂ) * BettinChandee.eC (-ξ * t)‖ ≤
      (3 / 2) * (1 / (2 * h * Real.pi * |ξ|)) ^ k := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    calc
      ‖∫ t : ℝ, (box0 t : ℂ) * BettinChandee.eC (-ξ * t)‖
        ≤ ∫ t : ℝ, ‖(box0 t : ℂ) * BettinChandee.eC (-ξ * t)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, box0 t := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (box0_nonneg t),
            BettinChandee.norm_eC, mul_one]
      _ = 3 / 2 := box0_integral
  | succ n ih =>
    have hstep : (avgBox h)^[n + 1] box0 = avgBox h ((avgBox h)^[n] box0) :=
      Function.iterate_succ_apply' (avgBox h) n box0
    rw [hstep]
    have hprops := iter_avgBox_props hh n
    rw [fourier_avgBox hh hprops.2.2.2.2.1 hprops.1 hprops.2.2.2.2.2.1 ξ, norm_mul, pow_succ]
    calc
      ‖(1 / (2 * (h : ℂ))) * ∫ v in (-h)..h, BettinChandee.eC (-ξ * v)‖ *
          ‖∫ u : ℝ, ((avgBox h)^[n] box0 u : ℂ) * BettinChandee.eC (-ξ * u)‖
        ≤ (1 / (2 * h * Real.pi * |ξ|)) *
            ((3 / 2) * (1 / (2 * h * Real.pi * |ξ|)) ^ n) :=
          mul_le_mul (norm_box_multiplier_le hh hξ) ih (norm_nonneg _) (by positivity)
      _ = (3 / 2) * ((1 / (2 * h * Real.pi * |ξ|)) ^ n * (1 / (2 * h * Real.pi * |ξ|))) := by
          ring

lemma norm_psiHat_decay {r : ℕ} (hr : 1 ≤ r) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖psiHat r ξ‖ ≤ (3 / 2) * ((2 * (r : ℝ)) / (Real.pi * |ξ|)) ^ r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hpos : (0 : ℝ) < 1 / (4 * (r : ℝ)) := by positivity
  rw [psiHat_eq_full_integral]
  have hdec := iter_avgBox_fourier_decay hpos r hξ
  have hsimp : 1 / (2 * (1 / (4 * (r : ℝ))) * Real.pi * |ξ|) =
      (2 * (r : ℝ)) / (Real.pi * |ξ|) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have habs : |ξ| ≠ 0 := abs_ne_zero.mpr hξ
    field_simp [hrpos.ne', hpi, habs]
    ring
  rw [hsimp] at hdec
  exact hdec

private lemma pow_sub_pow_ge_mul_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ m : ℕ, 1 ≤ m → (m : ℝ) * a ^ (m - 1) * (b - a) ≤ b ^ m - a ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have h1 : (k - 1) + 1 = k := by omega
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hpow_ge : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha hab k
    have hmul : a * ((k : ℝ) * a ^ (k - 1) * (b - a)) ≤ b * (b ^ k - a ^ k) := by
      calc
        a * ((k : ℝ) * a ^ (k - 1) * (b - a))
          ≤ a * (b ^ k - a ^ k) := mul_le_mul_of_nonneg_left ih ha
        _ ≤ b * (b ^ k - a ^ k) := mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr hpow_ge)
    have hak : a * a ^ (k - 1) = a ^ k := by
      rw [mul_comm, ← pow_succ, h1]
    have hident : b ^ (k + 1) - a ^ (k + 1) = b * (b ^ k - a ^ k) + a ^ k * (b - a) := by
      ring
    rw [hident]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have h2 : ((k : ℝ) + 1) * a ^ k * (b - a) =
        a * ((k : ℝ) * a ^ (k - 1) * (b - a)) + a ^ k * (b - a) := by
      calc
        ((k : ℝ) + 1) * a ^ k * (b - a)
          = (k : ℝ) * (a * a ^ (k - 1)) * (b - a) + a ^ k * (b - a) := by rw [hak]; ring
        _ = a * ((k : ℝ) * a ^ (k - 1) * (b - a)) + a ^ k * (b - a) := by ring
    linarith

private lemma inv_pow_le_telescope {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    1 / (k : ℝ) ^ r ≤
      (1 / ((r - 1 : ℕ) : ℝ)) *
        (1 / ((k - 1 : ℕ) : ℝ) ^ (r - 1) - 1 / (k : ℝ) ^ (r - 1)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hr1pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  let a : ℝ := 1 / (k : ℝ)
  let b : ℝ := 1 / ((k - 1 : ℕ) : ℝ)
  have ha : 0 ≤ a := by positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    exact one_div_le_one_div_of_le hk1pos (by linarith [hk1_eq])
  have hstep := pow_sub_pow_ge_mul_sub ha hab (r - 1) (by omega)
  have hba : a ^ 2 ≤ b - a := by
    dsimp [a, b]
    have heq : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
        1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by
      field_simp [hkpos.ne', hk1pos.ne']
      linarith [hk1_eq]
    rw [heq, one_div_pow]
    exact one_div_le_one_div_of_le (mul_pos hkpos hk1pos)
      (by nlinarith [hk1_eq])
  have hpow_r : a ^ (r - 1 - 1) * a ^ 2 = a ^ r := by
    rw [← pow_add]
    congr 1
    omega
  have hmain : ((r - 1 : ℕ) : ℝ) * a ^ r ≤ b ^ (r - 1) - a ^ (r - 1) := by
    calc
      ((r - 1 : ℕ) : ℝ) * a ^ r
        = ((r - 1 : ℕ) : ℝ) * a ^ (r - 1 - 1) * a ^ 2 := by rw [← hpow_r]; ring
      _ ≤ ((r - 1 : ℕ) : ℝ) * a ^ (r - 1 - 1) * (b - a) :=
          mul_le_mul_of_nonneg_left hba (by positivity)
      _ ≤ b ^ (r - 1) - a ^ (r - 1) := hstep
  have ha_pow : a ^ r = 1 / (k : ℝ) ^ r := by dsimp [a]; rw [one_div_pow]
  have ha_pow' : a ^ (r - 1) = 1 / (k : ℝ) ^ (r - 1) := by dsimp [a]; rw [one_div_pow]
  have hb_pow' : b ^ (r - 1) = 1 / ((k - 1 : ℕ) : ℝ) ^ (r - 1) := by dsimp [b]; rw [one_div_pow]
  rw [ha_pow, ha_pow', hb_pow'] at hmain
  rw [one_div_mul_eq_div, le_div_iff₀ hr1pos]
  linarith

private lemma tsum_inv_pow_tail_le {r H : ℕ} (hr : 2 ≤ r) (hH : 1 ≤ H) :
    ∑' n : ℕ, (1 / ((n + H + 1 : ℕ) : ℝ) ^ r) ≤
      (1 / ((r - 1 : ℕ) : ℝ)) * (1 / (H : ℝ) ^ (r - 1)) := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
  have htele : ∀ n ∈ Finset.range N,
      1 / ((n + H + 1 : ℕ) : ℝ) ^ r ≤
        (1 / ((r - 1 : ℕ) : ℝ)) *
          (1 / ((n + H : ℕ) : ℝ) ^ (r - 1) - 1 / ((n + H + 1 : ℕ) : ℝ) ^ (r - 1)) := by
    intro n _
    have h := inv_pow_le_telescope hr (by omega : 2 ≤ n + H + 1)
    simpa [Nat.add_sub_cancel] using h
  calc
    ∑ n ∈ Finset.range N, 1 / ((n + H + 1 : ℕ) : ℝ) ^ r
      ≤ ∑ n ∈ Finset.range N, (1 / ((r - 1 : ℕ) : ℝ)) *
          (1 / ((n + H : ℕ) : ℝ) ^ (r - 1) - 1 / ((n + H + 1 : ℕ) : ℝ) ^ (r - 1)) :=
        Finset.sum_le_sum htele
    _ = (1 / ((r - 1 : ℕ) : ℝ)) *
          ∑ n ∈ Finset.range N,
            (1 / ((n + H : ℕ) : ℝ) ^ (r - 1) - 1 / ((n + H + 1 : ℕ) : ℝ) ^ (r - 1)) := by
        rw [← Finset.mul_sum]
    _ = (1 / ((r - 1 : ℕ) : ℝ)) *
          (1 / ((0 + H : ℕ) : ℝ) ^ (r - 1) - 1 / ((N + H : ℕ) : ℝ) ^ (r - 1)) := by
        congr 1
        have h := Finset.sum_range_sub' (fun n : ℕ => 1 / ((n + H : ℕ) : ℝ) ^ (r - 1)) N
        simpa [Nat.add_right_comm] using h
    _ ≤ (1 / ((r - 1 : ℕ) : ℝ)) * (1 / (H : ℝ) ^ (r - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp only [zero_add]
        have hnonneg : (0 : ℝ) ≤ 1 / ((N + H : ℕ) : ℝ) ^ (r - 1) := by positivity
        linarith

private lemma poisson_ap_identity {r : ℕ} (hr : 2 ≤ r) {q : ℕ} (hq : 1 ≤ q) (r0 : ℤ)
    {M : ℝ} (hM : 1 ≤ M) :
    (∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
        (psiBump r ((m : ℝ) / M) : ℂ)) =
      ∑' h : ℤ, ((M : ℂ) / (q : ℂ)) *
        BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
        psiHat r ((h : ℝ) * M / (q : ℝ)) ∧
    Summable (fun h : ℤ => ‖((M : ℂ) / (q : ℂ)) *
      BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
      psiHat r ((h : ℝ) * M / (q : ℝ))‖) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hMpos : (0 : ℝ) < M := by linarith
  have hqmpos : (0 : ℝ) < (q : ℝ) / M := div_pos hqpos hMpos
  let g : ℝ → ℂ := fun u => (psiBump r ((q : ℝ) / M * u) : ℂ)
  have hg_cont : Continuous g := by
    dsimp [g]
    exact Complex.continuous_ofReal.comp
      ((psiBump_continuous (by omega : 1 ≤ r)).comp (continuous_const.mul continuous_id))
  have hg_fourier : ∀ ξ : ℝ, 𝓕 g ξ = ((M : ℂ) / (q : ℂ)) * psiHat r (ξ * M / (q : ℝ)) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hintegrand : ∀ u : ℝ,
        Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) • g u =
          (psiBump r ((q : ℝ) / M * u) : ℂ) *
            BettinChandee.eC (-(ξ * M / (q : ℝ)) * ((q : ℝ) / M * u)) := by
      intro u
      rw [smul_eq_mul]
      dsimp [g]
      rw [mul_comm]
      congr 1
      unfold BettinChandee.eC
      congr 1
      have harg : -(ξ * M / (q : ℝ)) * ((q : ℝ) / M * u) = -u * ξ := by
        field_simp [hqpos.ne', hMpos.ne']
      rw [harg]
      push_cast
      ring
    simp_rw [hintegrand]
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ => (psiBump r t : ℂ) * BettinChandee.eC (-(ξ * M / (q : ℝ)) * t))
      ((q : ℝ) / M)
    rw [hcomp, Complex.real_smul, abs_of_pos (inv_pos.mpr hqmpos), inv_div,
      ← psiHat_eq_full_integral r (ξ * M / (q : ℝ))]
    push_cast
    rfl
  have hF_norm_bound : ∀ h : ℤ, h ≠ 0 →
      ‖((M : ℂ) / (q : ℂ)) * BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
        psiHat r ((h : ℝ) * M / (q : ℝ))‖ ≤
        (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r * ((q : ℝ) / M) ^ (r - 1) *
          (|(h : ℝ)| ^ (-(r : ℝ))) := by
    intro h hh
    have hhR : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
    have hξ0 : (h : ℝ) * M / (q : ℝ) ≠ 0 := by
      exact div_ne_zero (mul_ne_zero hhR hMpos.ne') hqpos.ne'
    have hdec := norm_psiHat_decay (by omega : 1 ≤ r) hξ0
    rw [norm_mul, norm_mul, BettinChandee.norm_eC, mul_one, norm_div, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hMpos]
    have habs_ξ : |(h : ℝ) * M / (q : ℝ)| = |(h : ℝ)| * M / (q : ℝ) := by
      rw [abs_div, abs_mul, abs_of_pos hMpos, abs_of_pos hqpos]
    rw [habs_ξ] at hdec
    have hrat : (2 * (r : ℝ)) / (Real.pi * (|(h : ℝ)| * M / (q : ℝ))) =
        (2 * (r : ℝ) / Real.pi) * ((q : ℝ) / M) * |(h : ℝ)|⁻¹ := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have habs : |(h : ℝ)| ≠ 0 := abs_ne_zero.mpr hhR
      field_simp [hpi, habs, hMpos.ne', hqpos.ne']
    rw [hrat, mul_pow, mul_pow] at hdec
    have hinv_pow : (|(h : ℝ)|⁻¹) ^ r = |(h : ℝ)| ^ (-(r : ℝ)) := by
      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, inv_pow]
    rw [hinv_pow] at hdec
    have hqm_pow : M / (q : ℝ) * ((q : ℝ) / M) ^ r = ((q : ℝ) / M) ^ (r - 1) := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr1, pow_succ]
      field_simp [hqpos.ne', hMpos.ne']
    calc
      M / (q : ℝ) * ‖psiHat r ((h : ℝ) * M / (q : ℝ))‖
        ≤ M / (q : ℝ) * ((3 / 2) *
            ((2 * (r : ℝ) / Real.pi) ^ r * ((q : ℝ) / M) ^ r * |(h : ℝ)| ^ (-(r : ℝ)))) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r *
            (M / (q : ℝ) * ((q : ℝ) / M) ^ r) * |(h : ℝ)| ^ (-(r : ℝ)) := by ring
      _ = (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r *
            ((q : ℝ) / M) ^ (r - 1) * |(h : ℝ)| ^ (-(r : ℝ)) := by rw [hqm_pow]
  have hsum_norm : Summable (fun h : ℤ => ‖((M : ℂ) / (q : ℂ)) *
      BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
      psiHat r ((h : ℝ) * M / (q : ℝ))‖) := by
    have hbase : Summable (fun h : ℤ =>
        ((3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r * ((q : ℝ) / M) ^ (r - 1)) *
          (|(h : ℝ)| ^ (-(r : ℝ)))) :=
      (Real.summable_abs_int_rpow (by exact_mod_cast (by omega : 1 < r))).mul_left _
    refine Summable.of_norm_bounded_eventually hbase ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset ?_
    intro h hh
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hh ⊢
    by_contra hne
    exact hh (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hF_norm_bound h hne)
  have hsum_F : Summable (fun h : ℤ => 𝓕 g (h : ℝ)) := by
    have hnorm_eq : ∀ h : ℤ, ‖𝓕 g (h : ℝ)‖ = ‖((M : ℂ) / (q : ℂ)) *
        BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
        psiHat r ((h : ℝ) * M / (q : ℝ))‖ := by
      intro h
      rw [hg_fourier, norm_mul, norm_mul, norm_mul, BettinChandee.norm_eC, mul_one]
    exact Summable.of_norm (by simpa [hnorm_eq] using hsum_norm)
  have hg_bigo : g =O[Filter.cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    rw [Filter.Eventually, Filter.mem_cocompact]
    refine ⟨Set.Icc (M / (2 * (q : ℝ))) (5 * M / (2 * (q : ℝ))), isCompact_Icc, fun u hu => ?_⟩
    have hout : (q : ℝ) / M * u < 1 / 2 ∨ 5 / 2 < (q : ℝ) / M * u := by
      by_contra hcon
      push Not at hcon
      have h1 : M / (2 * (q : ℝ)) ≤ u := by
        have h1' : (1 / 2 : ℝ) / ((q : ℝ) / M) ≤ u :=
          (div_le_iff₀ hqmpos).mpr (by rw [mul_comm]; exact hcon.1)
        have hcalc : (1 / 2 : ℝ) / ((q : ℝ) / M) = M / (2 * (q : ℝ)) := by
          field_simp [hqpos.ne', hMpos.ne']
        linarith
      have h2 : u ≤ 5 * M / (2 * (q : ℝ)) := by
        have h2' : u ≤ (5 / 2 : ℝ) / ((q : ℝ) / M) :=
          (le_div_iff₀ hqmpos).mpr (by rw [mul_comm]; exact hcon.2)
        have hcalc : (5 / 2 : ℝ) / ((q : ℝ) / M) = 5 * M / (2 * (q : ℝ)) := by
          field_simp [hqpos.ne', hMpos.ne']
        linarith
      exact hu ⟨h1, h2⟩
    have hgu : g u = 0 := by
      dsimp [g]
      rw [psiBump_eq_zero_all r hout, Complex.ofReal_zero]
    change ‖g u‖ ≤ 1 * ‖|u| ^ (-(2 : ℝ))‖
    rw [hgu, norm_zero]
    positivity
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    hg_cont one_lt_two hg_bigo hsum_F ((r0 : ℝ) / (q : ℝ))
  have hrhs : (∑' h : ℤ, 𝓕 g (h : ℝ) * fourier h (((r0 : ℝ) / (q : ℝ)) : UnitAddCircle)) =
      ∑' h : ℤ, ((M : ℂ) / (q : ℂ)) *
        BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
        psiHat r ((h : ℝ) * M / (q : ℝ)) := by
    refine tsum_congr fun h => ?_
    rw [hg_fourier, fourier_coe_apply]
    have hf : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) *
        (((r0 : ℝ) / (q : ℝ) : ℝ) : ℂ) / (1 : ℝ)) =
        BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) := by
      unfold BettinChandee.eC
      congr 1
      push_cast
      ring
    rw [hf]
    ring
  have hlhs : (∑' n : ℤ, g ((r0 : ℝ) / (q : ℝ) + (n : ℝ))) =
      ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
        (psiBump r ((m : ℝ) / M) : ℂ) := by
    let S_nat : Finset ℕ := (Finset.Icc 1 ⌊3 * M⌋₊).filter
      (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)]))
    let φ : ℕ → ℤ := fun m => ((m : ℤ) - r0) / (q : ℤ)
    have hφ_prop : ∀ m ∈ S_nat, r0 + (q : ℤ) * φ m = (m : ℤ) := by
      intro m hm
      have hmod : (m : ℤ) ≡ r0 [ZMOD (q : ℤ)] := (Finset.mem_filter.mp hm).2
      have hdvd : (q : ℤ) ∣ ((m : ℤ) - r0) := Int.modEq_iff_dvd.mp hmod.symm
      have hmul : (q : ℤ) * (((m : ℤ) - r0) / (q : ℤ)) = (m : ℤ) - r0 :=
        Int.mul_ediv_cancel' hdvd
      dsimp [φ]
      linarith
    have hφ_inj : Set.InjOn φ (S_nat : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 := hφ_prop m₁ hm₁
      have h2 := hφ_prop m₂ hm₂
      rw [heq] at h1
      omega
    have hsupp : ∀ n : ℤ, n ∉ S_nat.image φ → g ((r0 : ℝ) / (q : ℝ) + (n : ℝ)) = 0 := by
      intro n hn
      dsimp [g]
      have harg : (q : ℝ) / M * ((r0 : ℝ) / (q : ℝ) + (n : ℝ)) =
          ((r0 + (q : ℤ) * n : ℤ) : ℝ) / M := by
        push_cast
        field_simp [hqpos.ne', hMpos.ne']
      rw [harg]
      by_contra hne
      have hnonz : psiBump r (((r0 + (q : ℤ) * n : ℤ) : ℝ) / M) ≠ 0 := by
        intro h0
        exact hne (by rw [h0, Complex.ofReal_zero])
      have hbounds : 1 / 2 ≤ ((r0 + (q : ℤ) * n : ℤ) : ℝ) / M ∧
          ((r0 + (q : ℤ) * n : ℤ) : ℝ) / M ≤ 5 / 2 := by
        by_contra hcon
        push Not at hcon
        have hout : ((r0 + (q : ℤ) * n : ℤ) : ℝ) / M < 1 / 2 ∨
            5 / 2 < ((r0 + (q : ℤ) * n : ℤ) : ℝ) / M := by
          by_cases h1 : ((r0 + (q : ℤ) * n : ℤ) : ℝ) / M < 1 / 2
          · exact Or.inl h1
          · exact Or.inr (hcon (not_lt.mp h1))
        exact hnonz (psiBump_eq_zero_all r hout)
      have hlow : (1 / 2 : ℝ) ≤ ((r0 + (q : ℤ) * n : ℤ) : ℝ) := by
        have := (le_div_iff₀ hMpos).mp hbounds.1
        nlinarith
      have hpos_int : (1 : ℤ) ≤ r0 + (q : ℤ) * n := by
        have h0 : (0 : ℝ) < ((r0 + (q : ℤ) * n : ℤ) : ℝ) := by linarith
        have h0z : (0 : ℤ) < r0 + (q : ℤ) * n := by exact_mod_cast h0
        omega
      let m : ℕ := (r0 + (q : ℤ) * n).toNat
      have hm_eq : (m : ℤ) = r0 + (q : ℤ) * n := Int.toNat_of_nonneg (by omega)
      have hm1 : 1 ≤ m := by omega
      have hm_hi : (m : ℝ) ≤ 3 * M := by
        have h1 : ((r0 + (q : ℤ) * n : ℤ) : ℝ) ≤ (5 / 2) * M :=
          (div_le_iff₀ hMpos).mp hbounds.2
        have h2 : (m : ℝ) = ((r0 + (q : ℤ) * n : ℤ) : ℝ) := by exact_mod_cast hm_eq
        linarith
      have hm_fl : m ≤ ⌊3 * M⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hm_hi
      have hm_mod : (m : ℤ) ≡ r0 [ZMOD (q : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-n, ?_⟩
        linarith [hm_eq]
      have hm_mem : m ∈ S_nat := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_fl⟩, hm_mod⟩
      have hφm : φ m = n := by
        dsimp [φ]
        rw [hm_eq, add_sub_cancel_left]
        exact Int.mul_ediv_cancel_left n (by omega)
      exact hn (Finset.mem_image.mpr ⟨m, hm_mem, hφm⟩)
    rw [tsum_eq_sum hsupp, Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun m hm => ?_
    dsimp [g]
    have harg : (q : ℝ) / M * ((r0 : ℝ) / (q : ℝ) + (φ m : ℝ)) = (m : ℝ) / M := by
      have hm_eq : (r0 : ℝ) + (q : ℝ) * (φ m : ℝ) = (m : ℝ) := by
        exact_mod_cast hφ_prop m hm
      field_simp [hqpos.ne', hMpos.ne']
      linarith
    rw [harg]
  exact ⟨by rw [← hlhs, hpois, hrhs], hsum_norm⟩

theorem poisson_ap_truncated (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (r0 : ℤ) (M : ℝ) (H : ℕ),
      1 ≤ q → 1 ≤ M → 1 ≤ H →
      ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
          (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ)) -
        ((M : ℂ) / (q : ℂ)) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0),
            BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
              psiHat r ((h : ℝ) * M / (q : ℝ))‖ ≤
        C * (((q : ℝ) / (M * (H : ℝ))) ^ (r - 1)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  refine ⟨3 * (2 * (r : ℝ) / Real.pi) ^ r / ((r - 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro q r0 M H hq hM hH
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hMpos : (0 : ℝ) < M := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  obtain ⟨hid, hsum_norm⟩ := poisson_ap_identity hr hq r0 hM
  let F : ℤ → ℂ := fun h => ((M : ℂ) / (q : ℂ)) *
    BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
    psiHat r ((h : ℝ) * M / (q : ℝ))
  have hF0 : F 0 = ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ)) := by
    dsimp [F]
    simp only [mul_zero, zero_mul, Int.cast_zero, zero_div, BettinChandee.eC_zero, mul_one]
    rw [psiHat_zero (by omega : 1 ≤ r)]
    ring
  have hsum_F : Summable F := Summable.of_norm hsum_norm
  have hsum_pos : Summable (fun n : ℕ => F ((n : ℤ) + 1)) :=
    hsum_F.comp_injective (fun a b h => by omega)
  have hsum_neg : Summable (fun n : ℕ => F (-((n : ℤ) + 1))) :=
    hsum_F.comp_injective (fun a b h => by omega)
  have htsum_split := tsum_of_add_one_of_neg_add_one hsum_pos hsum_neg
  have hpos_split := hsum_pos.sum_add_tsum_nat_add H
  have hneg_split := hsum_neg.sum_add_tsum_nat_add H
  have hmid : (∑ n ∈ Finset.range H, F ((n : ℤ) + 1)) +
      (∑ n ∈ Finset.range H, F (-((n : ℤ) + 1))) =
      ((M : ℂ) / (q : ℂ)) *
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0),
          BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
            psiHat r ((h : ℝ) * M / (q : ℝ)) := by
    rw [Finset.mul_sum]
    have hpart : (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0) =
        (Finset.range H).image (fun n : ℕ => (n : ℤ) + 1) ∪
        (Finset.range H).image (fun n : ℕ => -((n : ℤ) + 1)) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hne⟩
        by_cases hgt : 0 < h
        · left; exact ⟨(h - 1).toNat, by omega, by omega⟩
        · right; exact ⟨(-h - 1).toNat, by omega, by omega⟩
      · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint ((Finset.range H).image (fun n : ℕ => (n : ℤ) + 1))
        ((Finset.range H).image (fun n : ℕ => -((n : ℤ) + 1))) := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      obtain ⟨n1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨n2, _, heq⟩ := Finset.mem_image.mp h2
      omega
    rw [hpart, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega)]
    congr 1 <;> refine Finset.sum_congr rfl fun n _ => by dsimp [F]; ring
  have hdiff : (∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
        (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
        (psiBump r ((m : ℝ) / M) : ℂ)) -
      ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ)) -
      ((M : ℂ) / (q : ℂ)) *
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0),
          BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
            psiHat r ((h : ℝ) * M / (q : ℝ)) =
      (∑' n : ℕ, F (((n + H : ℕ) : ℤ) + 1)) +
        (∑' n : ℕ, F (-(((n + H : ℕ) : ℤ) + 1))) := by
    rw [hid]
    change (∑' h : ℤ, F h) - ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ)) -
      ((M : ℂ) / (q : ℂ)) * _ = _
    rw [← hF0, ← hmid, htsum_split, ← hpos_split, ← hneg_split]
    ring
  rw [hdiff]
  have hF_bound_nat : ∀ (s : ℤ) (n : ℕ), s = 1 ∨ s = -1 →
      ‖F (s * ((n + H + 1 : ℕ) : ℤ))‖ ≤
        ((3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r * ((q : ℝ) / M) ^ (r - 1)) *
          (1 / ((n + H + 1 : ℕ) : ℝ) ^ r) := by
    intro s n hs
    have hnpos : (0 : ℝ) < ((n + H + 1 : ℕ) : ℝ) := by positivity
    have habs_s : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hξ0 : ((s * ((n + H + 1 : ℕ) : ℤ) : ℤ) : ℝ) * M / (q : ℝ) ≠ 0 := by
      rw [Int.cast_mul, Int.cast_natCast]
      have hs0 : (s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hs0 hnpos.ne') hMpos.ne') hqpos.ne'
    have hdec := norm_psiHat_decay (by omega : 1 ≤ r) hξ0
    dsimp [F]
    rw [norm_mul, norm_mul, BettinChandee.norm_eC, mul_one, norm_div, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hMpos]
    have habs_ξ : |((s * ((n + H + 1 : ℕ) : ℤ) : ℤ) : ℝ) * M / (q : ℝ)| =
        ((n + H + 1 : ℕ) : ℝ) * M / (q : ℝ) := by
      rw [Int.cast_mul, Int.cast_natCast, abs_div, abs_mul, abs_mul, habs_s, one_mul,
        abs_of_pos hnpos, abs_of_pos hMpos, abs_of_pos hqpos]
    rw [habs_ξ] at hdec
    have hrat : (2 * (r : ℝ)) / (Real.pi * (((n + H + 1 : ℕ) : ℝ) * M / (q : ℝ))) =
        (2 * (r : ℝ) / Real.pi) * ((q : ℝ) / M) * (1 / ((n + H + 1 : ℕ) : ℝ)) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, hnpos.ne', hMpos.ne', hqpos.ne']
    rw [hrat, mul_pow, mul_pow, one_div_pow] at hdec
    have hqm_pow : M / (q : ℝ) * ((q : ℝ) / M) ^ r = ((q : ℝ) / M) ^ (r - 1) := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr1, pow_succ]
      field_simp [hqpos.ne', hMpos.ne']
    calc
      M / (q : ℝ) * ‖psiHat r (((s * ((n + H + 1 : ℕ) : ℤ) : ℤ) : ℝ) * M / (q : ℝ))‖
        ≤ M / (q : ℝ) * ((3 / 2) * ((2 * (r : ℝ) / Real.pi) ^ r *
            ((q : ℝ) / M) ^ r * (1 / ((n + H + 1 : ℕ) : ℝ) ^ r))) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r *
            (M / (q : ℝ) * ((q : ℝ) / M) ^ r) * (1 / ((n + H + 1 : ℕ) : ℝ) ^ r) := by ring
      _ = ((3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r * ((q : ℝ) / M) ^ (r - 1)) *
            (1 / ((n + H + 1 : ℕ) : ℝ) ^ r) := by rw [hqm_pow]
  have hsum_inv_pow : Summable (fun n : ℕ => 1 / ((n + H + 1 : ℕ) : ℝ) ^ r) := by
    refine summable_of_sum_range_le (fun _ => by positivity) (c := (1 / ((r - 1 : ℕ) : ℝ)) *
        (1 / (H : ℝ) ^ (r - 1))) fun N => ?_
    have htele : ∀ n ∈ Finset.range N,
        1 / ((n + H + 1 : ℕ) : ℝ) ^ r ≤
          (1 / ((r - 1 : ℕ) : ℝ)) *
            (1 / ((n + H : ℕ) : ℝ) ^ (r - 1) - 1 / ((n + H + 1 : ℕ) : ℝ) ^ (r - 1)) := by
      intro n _
      simpa [Nat.add_sub_cancel] using inv_pow_le_telescope hr (by omega : 2 ≤ n + H + 1)
    calc
      ∑ n ∈ Finset.range N, 1 / ((n + H + 1 : ℕ) : ℝ) ^ r
        ≤ (1 / ((r - 1 : ℕ) : ℝ)) *
            ∑ n ∈ Finset.range N,
              (1 / ((n + H : ℕ) : ℝ) ^ (r - 1) - 1 / ((n + H + 1 : ℕ) : ℝ) ^ (r - 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum htele
      _ = (1 / ((r - 1 : ℕ) : ℝ)) *
            (1 / ((0 + H : ℕ) : ℝ) ^ (r - 1) - 1 / ((N + H : ℕ) : ℝ) ^ (r - 1)) := by
          congr 1
          simpa [Nat.add_right_comm] using
            Finset.sum_range_sub' (fun n : ℕ => 1 / ((n + H : ℕ) : ℝ) ^ (r - 1)) N
      _ ≤ (1 / ((r - 1 : ℕ) : ℝ)) * (1 / (H : ℝ) ^ (r - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [zero_add]
          have : (0 : ℝ) ≤ 1 / ((N + H : ℕ) : ℝ) ^ (r - 1) := by positivity
          linarith
  have hsum_pos_norm : Summable (fun n : ℕ => ‖F (((n + H : ℕ) : ℤ) + 1)‖) :=
    hsum_norm.comp_injective (fun a b h => by omega)
  have hsum_neg_norm : Summable (fun n : ℕ => ‖F (-(((n + H : ℕ) : ℤ) + 1))‖) :=
    hsum_norm.comp_injective (fun a b h => by omega)
  let K : ℝ := (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r * ((q : ℝ) / M) ^ (r - 1)
  have htail1 : ‖∑' n : ℕ, F (((n + H : ℕ) : ℤ) + 1)‖ ≤
      K * ((1 / ((r - 1 : ℕ) : ℝ)) * (1 / (H : ℝ) ^ (r - 1))) := by
    calc
      ‖∑' n : ℕ, F (((n + H : ℕ) : ℤ) + 1)‖
        ≤ ∑' n : ℕ, ‖F (((n + H : ℕ) : ℤ) + 1)‖ := norm_tsum_le_tsum_norm hsum_pos_norm
      _ ≤ ∑' n : ℕ, K * (1 / ((n + H + 1 : ℕ) : ℝ) ^ r) := by
          refine Summable.tsum_le_tsum (fun n => ?_) hsum_pos_norm (hsum_inv_pow.mul_left K)
          simpa [K, one_mul, Nat.cast_add, Nat.cast_one] using hF_bound_nat 1 n (Or.inl rfl)
      _ = K * ∑' n : ℕ, (1 / ((n + H + 1 : ℕ) : ℝ) ^ r) := tsum_mul_left
      _ ≤ K * ((1 / ((r - 1 : ℕ) : ℝ)) * (1 / (H : ℝ) ^ (r - 1))) :=
          mul_le_mul_of_nonneg_left (tsum_inv_pow_tail_le hr hH) (by positivity)
  have htail2 : ‖∑' n : ℕ, F (-(((n + H : ℕ) : ℤ) + 1))‖ ≤
      K * ((1 / ((r - 1 : ℕ) : ℝ)) * (1 / (H : ℝ) ^ (r - 1))) := by
    calc
      ‖∑' n : ℕ, F (-(((n + H : ℕ) : ℤ) + 1))‖
        ≤ ∑' n : ℕ, ‖F (-(((n + H : ℕ) : ℤ) + 1))‖ := norm_tsum_le_tsum_norm hsum_neg_norm
      _ ≤ ∑' n : ℕ, K * (1 / ((n + H + 1 : ℕ) : ℝ) ^ r) := by
          refine Summable.tsum_le_tsum (fun n => ?_) hsum_neg_norm (hsum_inv_pow.mul_left K)
          have heq : (-1 : ℤ) * ((n + H + 1 : ℕ) : ℤ) = -(((n + H : ℕ) : ℤ) + 1) := by
            push_cast; ring
          simpa [K, heq] using hF_bound_nat (-1) n (Or.inr rfl)
      _ = K * ∑' n : ℕ, (1 / ((n + H + 1 : ℕ) : ℝ) ^ r) := tsum_mul_left
      _ ≤ K * ((1 / ((r - 1 : ℕ) : ℝ)) * (1 / (H : ℝ) ^ (r - 1))) :=
          mul_le_mul_of_nonneg_left (tsum_inv_pow_tail_le hr hH) (by positivity)
  have hpow_combine : ((q : ℝ) / M) ^ (r - 1) * (1 / (H : ℝ) ^ (r - 1)) =
      ((q : ℝ) / (M * (H : ℝ))) ^ (r - 1) := by
    rw [← one_div_pow, ← mul_pow]
    congr 1
    field_simp [hMpos.ne', hHpos.ne']
  calc
    ‖(∑' n : ℕ, F (((n + H : ℕ) : ℤ) + 1)) +
        (∑' n : ℕ, F (-(((n + H : ℕ) : ℤ) + 1)))‖
      ≤ ‖∑' n : ℕ, F (((n + H : ℕ) : ℤ) + 1)‖ +
          ‖∑' n : ℕ, F (-(((n + H : ℕ) : ℤ) + 1))‖ := norm_add_le _ _
    _ ≤ 2 * (K * ((1 / ((r - 1 : ℕ) : ℝ)) * (1 / (H : ℝ) ^ (r - 1)))) := by linarith
    _ = (3 * (2 * (r : ℝ) / Real.pi) ^ r / ((r - 1 : ℕ) : ℝ)) *
          (((q : ℝ) / M) ^ (r - 1) * (1 / (H : ℝ) ^ (r - 1))) := by
        dsimp [K]; ring
    _ = (3 * (2 * (r : ℝ) / Real.pi) ^ r / ((r - 1 : ℕ) : ℝ)) *
          ((q : ℝ) / (M * (H : ℝ))) ^ (r - 1) := by rw [hpow_combine]

private lemma card_ap_Icc_le (N q : ℕ) (r0 : ℤ) (hq : 1 ≤ q) :
    (((Finset.Icc 1 N).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)]))).card : ℝ) ≤
      (N : ℝ) / (q : ℝ) + 1 := by
  let S := (Finset.Icc 1 N).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)]))
  have hinj : Set.InjOn (fun m : ℕ => m / q) (S : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hdiv
    have h1 : (m₁ : ℤ) ≡ r0 [ZMOD (q : ℤ)] := (Finset.mem_filter.mp hm₁).2
    have h2 : (m₂ : ℤ) ≡ r0 [ZMOD (q : ℤ)] := (Finset.mem_filter.mp hm₂).2
    have h12 : (m₁ : ℤ) ≡ (m₂ : ℤ) [ZMOD (q : ℤ)] := h1.trans h2.symm
    have hmod : m₁ % q = m₂ % q := Int.natCast_modEq_iff.mp h12
    have hd1 := Nat.div_add_mod m₁ q
    have hd2 := Nat.div_add_mod m₂ q
    dsimp only at hdiv
    rw [hdiv, hmod] at hd1
    omega
  have hsub : S.image (fun m : ℕ => m / q) ⊆ Finset.range (N / q + 1) := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    have hmN : m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hle : m / q ≤ N / q := Nat.div_le_div_right hmN
    exact Finset.mem_range.mpr (by omega)
  have hcard : S.card ≤ N / q + 1 := by
    calc
      S.card = (S.image (fun m : ℕ => m / q)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (N / q + 1)).card := Finset.card_le_card hsub
      _ = N / q + 1 := Finset.card_range _
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hcardR : (S.card : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith

theorem poisson_ap_real_sum_bound (r : ℕ) (hr : 2 ≤ r) (q : ℕ) (r0 : ℤ) (M : ℝ)
    (hq : 1 ≤ q) (hM : 1 ≤ M) :
    ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
        psiBump r ((m : ℝ) / M) ≤ 3 * M / (q : ℝ) + 1 := by
  have _ := hr
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  calc
    ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
        psiBump r ((m : ℝ) / M)
      ≤ ∑ _ ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
          (1 : ℝ) := Finset.sum_le_sum fun m _ => psiBump_le_one r _
    _ = (((Finset.Icc 1 ⌊3 * M⌋₊).filter
          (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)]))).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (⌊3 * M⌋₊ : ℝ) / (q : ℝ) + 1 := card_ap_Icc_le ⌊3 * M⌋₊ q r0 hq
    _ ≤ 3 * M / (q : ℝ) + 1 := by
        gcongr
        exact Nat.floor_le (by linarith)

theorem poisson_ap_const_err (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (r0 : ℤ) (M : ℝ),
      1 ≤ q → 1 ≤ M →
      ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
          (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ))‖ ≤ C := by
  obtain ⟨C0, hC0pos, htrunc⟩ := poisson_ap_truncated r hr
  let C1 : ℝ := C0 + 3 * (2 * (r : ℝ) / Real.pi) ^ r
  refine ⟨max (11 / 2) C1, by positivity, ?_⟩
  intro q r0 M hq hM
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hMpos : (0 : ℝ) < M := by linarith
  by_cases hqm : (q : ℝ) ≤ M
  · have htr := htrunc q r0 M 1 hq hM le_rfl
    have hratio : (q : ℝ) / (M * ((1 : ℕ) : ℝ)) ≤ 1 := by
      rw [Nat.cast_one, mul_one, div_le_one hMpos]
      exact hqm
    have hpow1 : ((q : ℝ) / (M * ((1 : ℕ) : ℝ))) ^ (r - 1) ≤ 1 :=
      pow_le_one₀ (by positivity) hratio
    have htr1 : ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
          (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
          (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ)) -
        ((M : ℂ) / (q : ℂ)) *
          ∑ h ∈ (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).filter (fun h => h ≠ 0),
            BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
              psiHat r ((h : ℝ) * M / (q : ℝ))‖ ≤ C0 := by
      calc
        _ ≤ C0 * ((q : ℝ) / (M * ((1 : ℕ) : ℝ))) ^ (r - 1) := htr
        _ ≤ C0 * 1 := mul_le_mul_of_nonneg_left hpow1 hC0pos.le
        _ = C0 := mul_one C0
    have hfilt : (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).filter (fun h => h ≠ 0) =
        ({-1, 1} : Finset ℤ) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hmid_term : ∀ h : ℤ, h = -1 ∨ h = 1 →
        ‖((M : ℂ) / (q : ℂ)) * (BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
          psiHat r ((h : ℝ) * M / (q : ℝ)))‖ ≤
          (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r := by
      intro h hh
      have habsh : |(h : ℝ)| = 1 := by rcases hh with rfl | rfl <;> norm_num
      have hξ0 : (h : ℝ) * M / (q : ℝ) ≠ 0 := by
        have hh0 : (h : ℝ) ≠ 0 := by rcases hh with rfl | rfl <;> norm_num
        exact div_ne_zero (mul_ne_zero hh0 hMpos.ne') hqpos.ne'
      have hdec := norm_psiHat_decay (by omega : 1 ≤ r) hξ0
      have habs_ξ : |(h : ℝ) * M / (q : ℝ)| = M / (q : ℝ) := by
        rw [abs_div, abs_mul, habsh, one_mul, abs_of_pos hMpos, abs_of_pos hqpos]
      rw [habs_ξ] at hdec
      rw [norm_mul, norm_mul, BettinChandee.norm_eC, one_mul, norm_div, Complex.norm_real,
        Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hMpos]
      have hrat : (2 * (r : ℝ)) / (Real.pi * (M / (q : ℝ))) =
          (2 * (r : ℝ) / Real.pi) * ((q : ℝ) / M) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi, hMpos.ne', hqpos.ne']
      rw [hrat, mul_pow] at hdec
      have hqm_pow : M / (q : ℝ) * ((q : ℝ) / M) ^ r = ((q : ℝ) / M) ^ (r - 1) := by
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1, pow_succ]
        field_simp [hqpos.ne', hMpos.ne']
      have hqm_le1 : ((q : ℝ) / M) ^ (r - 1) ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one hMpos).mpr hqm)
      calc
        M / (q : ℝ) * ‖psiHat r ((h : ℝ) * M / (q : ℝ))‖
          ≤ M / (q : ℝ) * ((3 / 2) * ((2 * (r : ℝ) / Real.pi) ^ r * ((q : ℝ) / M) ^ r)) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r * (M / (q : ℝ) * ((q : ℝ) / M) ^ r) := by ring
        _ = (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r * ((q : ℝ) / M) ^ (r - 1) := by rw [hqm_pow]
        _ ≤ (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r * 1 :=
            mul_le_mul_of_nonneg_left hqm_le1 (by positivity)
        _ = (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r := mul_one _
    have hmid_le : ‖((M : ℂ) / (q : ℂ)) *
        ∑ h ∈ (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).filter (fun h => h ≠ 0),
          BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
            psiHat r ((h : ℝ) * M / (q : ℝ))‖ ≤ 3 * (2 * (r : ℝ) / Real.pi) ^ r := by
      rw [hfilt, Finset.mul_sum, Finset.sum_pair (by omega : (-1 : ℤ) ≠ 1)]
      calc
        ‖((M : ℂ) / (q : ℂ)) * (BettinChandee.eC (((r0 * (-1 : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
            psiHat r (((-1 : ℤ) : ℝ) * M / (q : ℝ))) +
          ((M : ℂ) / (q : ℂ)) * (BettinChandee.eC (((r0 * (1 : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
            psiHat r (((1 : ℤ) : ℝ) * M / (q : ℝ)))‖
          ≤ ‖((M : ℂ) / (q : ℂ)) * (BettinChandee.eC (((r0 * (-1 : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
              psiHat r (((-1 : ℤ) : ℝ) * M / (q : ℝ)))‖ +
            ‖((M : ℂ) / (q : ℂ)) * (BettinChandee.eC (((r0 * (1 : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
              psiHat r (((1 : ℤ) : ℝ) * M / (q : ℝ)))‖ := norm_add_le _ _
        _ ≤ (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r + (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r := by
            exact add_le_add (hmid_term (-1) (Or.inl rfl)) (hmid_term 1 (Or.inr rfl))
        _ = 3 * (2 * (r : ℝ) / Real.pi) ^ r := by ring
    have htri : ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
          (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
          (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ))‖ ≤ C1 := by
      have hdecomp : (∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
            (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
            (psiBump r ((m : ℝ) / M) : ℂ)) -
          ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ)) =
          ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
            (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
            (psiBump r ((m : ℝ) / M) : ℂ)) -
          ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ)) -
          ((M : ℂ) / (q : ℂ)) *
            ∑ h ∈ (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).filter (fun h => h ≠ 0),
              BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
                psiHat r ((h : ℝ) * M / (q : ℝ))) +
          ((M : ℂ) / (q : ℂ)) *
            ∑ h ∈ (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).filter (fun h => h ≠ 0),
              BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
                psiHat r ((h : ℝ) * M / (q : ℝ)) := by ring
      rw [hdecomp]
      exact (norm_add_le _ _).trans (by dsimp [C1]; linarith)
    exact htri.trans (le_max_right _ _)
  · push Not at hqm
    have hMq : M / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr hqm.le
    have hsum_le : ‖∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
        (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
        (psiBump r ((m : ℝ) / M) : ℂ)‖ ≤ 4 := by
      calc
        ‖∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
            (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
            (psiBump r ((m : ℝ) / M) : ℂ)‖
          ≤ ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
              (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
              ‖(psiBump r ((m : ℝ) / M) : ℂ)‖ := norm_sum_le _ _
        _ = ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
              (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
              psiBump r ((m : ℝ) / M) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiBump_nonneg r _)]
        _ ≤ 3 * M / (q : ℝ) + 1 := poisson_ap_real_sum_bound r hr q r0 M hq hM
        _ ≤ 4 := by
            have : 3 * M / (q : ℝ) = 3 * (M / (q : ℝ)) := by ring
            linarith
    have hmain_le : ‖((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ))‖ ≤ 3 / 2 := by
      rw [norm_mul, norm_div, norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hMpos]
      linarith
    calc
      ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
          (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ))‖
        ≤ ‖∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
            (psiBump r ((m : ℝ) / M) : ℂ)‖ +
          ‖((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ))‖ := norm_sub_le _ _
      _ ≤ 11 / 2 := by linarith
      _ ≤ max (11 / 2) C1 := le_max_left _ _

theorem poisson_ap_coprime_prime (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (q₁ q₂ : ℕ) (r0 : ℤ) (M : ℝ),
      q₁.Prime → q₂.Prime → q₁ ≠ q₂ → 1 ≤ M →
      ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
          (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q₁ : ℤ)]) ∧ Nat.Coprime m q₂),
          (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) * (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ))‖ ≤ C := by
  obtain ⟨C0, hC0pos, hconst⟩ := poisson_ap_const_err r hr
  refine ⟨2 * C0, by positivity, ?_⟩
  intro q₁ q₂ r0 M hq₁ hq₂ hne hM
  have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
  have hbez : (1 : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ := by
    have h := Nat.gcd_eq_gcd_ab q₁ q₂
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  let r1 : ℤ := r0 * ((q₂ : ℤ) * Nat.gcdB q₁ q₂)
  have hr1_q1 : r1 ≡ r0 [ZMOD (q₁ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨r0 * Nat.gcdA q₁ q₂, ?_⟩
    dsimp [r1]
    have hmul : r0 * (1 : ℤ) = r0 * ((q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂) :=
      congrArg (fun x => r0 * x) hbez
    linarith
  have hr1_q2 : (q₂ : ℤ) ∣ r1 := ⟨r0 * Nat.gcdB q₁ q₂, by dsimp [r1]; ring⟩
  have hiff_div : ∀ m : ℕ,
      (((m : ℤ) ≡ r0 [ZMOD (q₁ : ℤ)]) ∧ q₂ ∣ m) ↔
        ((m : ℤ) ≡ r1 [ZMOD ((q₁ * q₂ : ℕ) : ℤ)]) := by
    intro m
    constructor
    · rintro ⟨hm1, hm2⟩
      have hd1 : (q₁ : ℤ) ∣ (r1 - (m : ℤ)) := Int.modEq_iff_dvd.mp (hm1.trans hr1_q1.symm)
      have hd2 : (q₂ : ℤ) ∣ (r1 - (m : ℤ)) := dvd_sub hr1_q2 (Int.ofNat_dvd.mpr hm2)
      have hcopZ : IsCoprime (q₁ : ℤ) (q₂ : ℤ) :=
        ⟨Nat.gcdA q₁ q₂, Nat.gcdB q₁ q₂, by linarith [hbez]⟩
      rw [Int.modEq_iff_dvd, Nat.cast_mul]
      exact hcopZ.mul_dvd hd1 hd2
    · intro hm
      rw [Int.modEq_iff_dvd, Nat.cast_mul] at hm
      have hd1 : (q₁ : ℤ) ∣ (r1 - (m : ℤ)) := dvd_trans (dvd_mul_right _ _) hm
      have hd2 : (q₂ : ℤ) ∣ (r1 - (m : ℤ)) := dvd_trans (dvd_mul_left _ _) hm
      refine ⟨(Int.modEq_iff_dvd.mpr hd1).trans hr1_q1, ?_⟩
      have hdm : (q₂ : ℤ) ∣ (m : ℤ) := by
        have h := dvd_sub hr1_q2 hd2
        simpa using h
      exact Int.ofNat_dvd.mp hdm
  let I := Finset.Icc 1 ⌊3 * M⌋₊
  let S_all := I.filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q₁ : ℤ)]))
  let S_cop := I.filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q₁ : ℤ)]) ∧ Nat.Coprime m q₂)
  let S_div := I.filter (fun m : ℕ => ((m : ℤ) ≡ r1 [ZMOD ((q₁ * q₂ : ℕ) : ℤ)]))
  have hpart : ∑ m ∈ S_cop, (psiBump r ((m : ℝ) / M) : ℂ) +
      ∑ m ∈ S_div, (psiBump r ((m : ℝ) / M) : ℂ) =
      ∑ m ∈ S_all, (psiBump r ((m : ℝ) / M) : ℂ) := by
    have hcop_iff : ∀ m : ℕ, Nat.Coprime m q₂ ↔ ¬ (q₂ ∣ m) := fun m => by
      rw [Nat.coprime_comm, hq₂.coprime_iff_not_dvd]
    have hdisj : Disjoint S_cop S_div := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      have hcopm := (Finset.mem_filter.mp h1).2.2
      have hdivm := ((hiff_div m).mpr (Finset.mem_filter.mp h2).2).2
      exact (hcop_iff m).mp hcopm hdivm
    have hunion : S_cop ∪ S_div = S_all := by
      ext m
      simp only [S_cop, S_div, S_all, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hmI, hm1, _⟩ | ⟨hmI, hm12⟩)
        · exact ⟨hmI, hm1⟩
        · exact ⟨hmI, ((hiff_div m).mpr hm12).1⟩
      · rintro ⟨hmI, hm1⟩
        by_cases hd : q₂ ∣ m
        · exact Or.inr ⟨hmI, (hiff_div m).mp ⟨hm1, hd⟩⟩
        · exact Or.inl ⟨hmI, hm1, (hcop_iff m).mpr hd⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hS_cop_eq : ∑ m ∈ S_cop, (psiBump r ((m : ℝ) / M) : ℂ) =
      (∑ m ∈ S_all, (psiBump r ((m : ℝ) / M) : ℂ)) -
        ∑ m ∈ S_div, (psiBump r ((m : ℝ) / M) : ℂ) := eq_sub_of_add_eq hpart
  have hq₁0 : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne_zero
  have hq₂0 : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂.ne_zero
  have hmain_eq : ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) * (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ)) =
      ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) := by
    rw [Nat.cast_sub hq₂.one_le, Nat.cast_one, Nat.cast_mul]
    field_simp [hq₁0, hq₂0]
  have hb1 := hconst q₁ r0 M hq₁.one_le hM
  have hb2 := hconst (q₁ * q₂) r1 M (Nat.mul_pos hq₁.pos hq₂.pos) hM
  have hsub_eq : (∑ m ∈ S_cop, (psiBump r ((m : ℝ) / M) : ℂ)) -
      ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) * (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ)) =
      ((∑ m ∈ S_all, (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ))) -
      ((∑ m ∈ S_div, (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))) := by
    rw [hS_cop_eq, hmain_eq]
    ring
  change ‖(∑ m ∈ S_cop, (psiBump r ((m : ℝ) / M) : ℂ)) -
      ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) * (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ))‖ ≤ 2 * C0
  rw [hsub_eq]
  exact (norm_sub_le _ _).trans (by linarith)

theorem poisson_coprime_two_primes (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (q₁ q₂ : ℕ) (M : ℝ),
      q₁.Prime → q₂.Prime → q₁ ≠ q₂ → 1 ≤ M →
      ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m (q₁ * q₂)),
          (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * (M : ℂ) * (((q₁ - 1 : ℕ) : ℂ) / (q₁ : ℂ)) *
          (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ))‖ ≤ C := by
  obtain ⟨C0, hC0pos, hconst⟩ := poisson_ap_const_err r hr
  refine ⟨4 * C0, by positivity, ?_⟩
  intro q₁ q₂ M hq₁ hq₂ hne hM
  have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
  let I := Finset.Icc 1 ⌊3 * M⌋₊
  let f : ℕ → ℂ := fun m => (psiBump r ((m : ℝ) / M) : ℂ)
  let S_cop := I.filter (fun m : ℕ => Nat.Coprime m (q₁ * q₂))
  let S_1 := I.filter (fun m : ℕ => ((m : ℤ) ≡ 0 [ZMOD ((1 : ℕ) : ℤ)]))
  let S_q1 := I.filter (fun m : ℕ => ((m : ℤ) ≡ 0 [ZMOD (q₁ : ℤ)]))
  let S_q2 := I.filter (fun m : ℕ => ((m : ℤ) ≡ 0 [ZMOD (q₂ : ℤ)]))
  let S_q12 := I.filter (fun m : ℕ => ((m : ℤ) ≡ 0 [ZMOD ((q₁ * q₂ : ℕ) : ℤ)]))
  have hmod0 : ∀ (d m : ℕ), ((m : ℤ) ≡ 0 [ZMOD (d : ℤ)]) ↔ d ∣ m := fun d m => by
    rw [Int.modEq_zero_iff_dvd, Int.ofNat_dvd]
  have hie : ∑ m ∈ S_cop, f m =
      (∑ m ∈ S_1, f m) - (∑ m ∈ S_q1, f m) - (∑ m ∈ S_q2, f m) + (∑ m ∈ S_q12, f m) := by
    simp only [S_cop, S_1, S_q1, S_q2, S_q12, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : (m : ℤ) ≡ 0 [ZMOD ((1 : ℕ) : ℤ)] := by rw [hmod0]; exact one_dvd m
    have hc1 : Nat.Coprime m q₁ ↔ ¬ q₁ ∣ m := by rw [Nat.coprime_comm, hq₁.coprime_iff_not_dvd]
    have hc2 : Nat.Coprime m q₂ ↔ ¬ q₂ ∣ m := by rw [Nat.coprime_comm, hq₂.coprime_iff_not_dvd]
    have hcc : Nat.Coprime m (q₁ * q₂) ↔ ¬ q₁ ∣ m ∧ ¬ q₂ ∣ m := by
      rw [Nat.coprime_mul_iff_right, hc1, hc2]
    have hd12 : q₁ * q₂ ∣ m ↔ q₁ ∣ m ∧ q₂ ∣ m :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    simp only [h1, ite_true, hmod0, hcc, hd12]
    by_cases hm1 : q₁ ∣ m <;> by_cases hm2 : q₂ ∣ m <;> simp [hm1, hm2]
  have hq₁0 : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne_zero
  have hq₂0 : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂.ne_zero
  have hmain_eq : ((3 : ℂ) / 2) * (M : ℂ) * (((q₁ - 1 : ℕ) : ℂ) / (q₁ : ℂ)) *
        (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ)) =
      ((3 : ℂ) / 2) * ((M : ℂ) / ((1 : ℕ) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q₂ : ℂ)) +
        ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) := by
    rw [Nat.cast_sub hq₁.one_le, Nat.cast_sub hq₂.one_le, Nat.cast_one, Nat.cast_mul]
    field_simp [hq₁0, hq₂0]
    ring
  have hb1 : ‖(∑ m ∈ S_1, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / ((1 : ℕ) : ℂ))‖ ≤ C0 :=
    hconst 1 0 M le_rfl hM
  have hb2 : ‖(∑ m ∈ S_q1, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ))‖ ≤ C0 :=
    hconst q₁ 0 M hq₁.one_le hM
  have hb3 : ‖(∑ m ∈ S_q2, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / (q₂ : ℂ))‖ ≤ C0 :=
    hconst q₂ 0 M hq₂.one_le hM
  have hb4 : ‖(∑ m ∈ S_q12, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))‖ ≤ C0 :=
    hconst (q₁ * q₂) 0 M (Nat.mul_pos hq₁.pos hq₂.pos) hM
  have hdecomp : (∑ m ∈ S_cop, f m) -
      ((3 : ℂ) / 2) * (M : ℂ) * (((q₁ - 1 : ℕ) : ℂ) / (q₁ : ℂ)) *
        (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ)) =
      (((∑ m ∈ S_1, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / ((1 : ℕ) : ℂ))) -
        ((∑ m ∈ S_q1, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)))) -
      (((∑ m ∈ S_q2, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / (q₂ : ℂ))) -
        ((∑ m ∈ S_q12, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)))) := by
    rw [hie, hmain_eq]
    ring
  change ‖(∑ m ∈ S_cop, f m) -
      ((3 : ℂ) / 2) * (M : ℂ) * (((q₁ - 1 : ℕ) : ℂ) / (q₁ : ℂ)) *
        (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ))‖ ≤ 4 * C0
  rw [hdecomp]
  have ht1 : ‖((∑ m ∈ S_1, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / ((1 : ℕ) : ℂ))) -
      ((∑ m ∈ S_q1, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)))‖ ≤ 2 * C0 :=
    (norm_sub_le _ _).trans (by linarith)
  have ht2 : ‖((∑ m ∈ S_q2, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / (q₂ : ℂ))) -
      ((∑ m ∈ S_q12, f m) - ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)))‖ ≤ 2 * C0 :=
    (norm_sub_le _ _).trans (by linarith)
  exact (norm_sub_le _ _).trans (by linarith)

end FouvryRadziwill
