import Mathlib

open Finset BigOperators MeasureTheory
open scoped FourierTransform

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Exponential kernel `e(t) = exp(2πi t)` -/

def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eC_neg (t : ℝ) : eC (-t) = (eC t)⁻¹ := by
  unfold eC
  rw [← Complex.exp_neg]
  congr 1; push_cast; ring

lemma eC_sub (s t : ℝ) : eC (s - t) = eC s * (eC t)⁻¹ := by
  rw [sub_eq_add_neg, eC_add, eC_neg]

lemma conj_eC (t : ℝ) : starRingEnd ℂ (eC t) = eC (-t) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eC_add_int (t : ℝ) (k : ℤ) : eC (t + k) = eC t := by
  rw [eC_add, eC_int, mul_one]

lemma continuous_eC : Continuous eC := by
  unfold eC; fun_prop

lemma hasDerivAt_eC (t : ℝ) :
    HasDerivAt eC (2 * Real.pi * Complex.I * eC t) t := by
  unfold eC
  have h1 : HasDerivAt (fun x : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
      (2 * Real.pi * Complex.I) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  simpa [mul_comm] using h1.cexp

/-! ### 2. Iterated box-average smooth bumps -/

def avgBox (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * h)) * ∫ u in (x - h)..(x + h), f u

def unitBox0 : ℝ → ℝ :=
  Set.indicator (Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ)) (fun _ => (1 : ℝ))

def unitBump (r : ℕ) : ℝ → ℝ :=
  (avgBox (1 / (4 * (r : ℝ))))^[r] unitBox0

def phiBox0 : ℝ → ℝ :=
  Set.indicator (Set.Icc (9 / 10 : ℝ) (21 / 10 : ℝ)) (fun _ => (1 : ℝ))

def phiUnit (r : ℕ) : ℝ → ℝ :=
  (avgBox (1 / (10 * (r : ℝ))))^[r] phiBox0

/-- Smooth weight supported on `[x - y, x]` with `0 ≤ fWeight ≤ 1` and integral `y / 2`. -/
def fWeight (r : ℕ) (x y t : ℝ) : ℝ :=
  unitBump r ((t - (x - y)) / y)

/-- Smooth majorant of `(M, 2M]` supported on `[4/5 * M, 11/5 * M]`. -/
def phiWeight (r : ℕ) (M t : ℝ) : ℝ :=
  phiUnit r (t / M)

lemma avgBox_nonneg {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (x : ℝ) :
    0 ≤ avgBox h f x :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun u _ => hf u)

lemma avgBox_le_one {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hint : ∀ a b, IntervalIntegrable f volume a b) (hf : ∀ t, f t ≤ 1) (x : ℝ) :
    avgBox h f x ≤ 1 := by
  unfold avgBox
  have hle : ∫ u in (x - h)..(x + h), f u ≤ ∫ _ in (x - h)..(x + h), (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
      fun u _ => hf u
  have hconst : (∫ _ in (x - h)..(x + h), (1 : ℝ)) = 2 * h := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  rw [hconst] at hle
  have h2h : 0 < 2 * h := by positivity
  calc 1 / (2 * h) * ∫ u in (x - h)..(x + h), f u ≤ 1 / (2 * h) * (2 * h) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := by field_simp [h2h.ne']

lemma avgBox_eq_one {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} {c d : ℝ}
    (hf : ∀ u, c ≤ u → u ≤ d → f u = 1) {x : ℝ} (hx1 : c + h ≤ x) (hx2 : x ≤ d - h) :
    avgBox h f x = 1 := by
  unfold avgBox
  have hcongr : ∫ u in (x - h)..(x + h), f u = ∫ _ in (x - h)..(x + h), (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact hf u (by linarith [hu.1]) (by linarith [hu.2])
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h2h : (2 * h) ≠ 0 := by positivity
  field_simp [h2h]; ring

lemma avgBox_eq_zero {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} {a b : ℝ}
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

lemma avgBox_continuous {h : ℝ} {f : ℝ → ℝ}
    (hint : ∀ a b, IntervalIntegrable f volume a b) : Continuous (avgBox h f) := by
  have hprim : Continuous (fun y : ℝ => ∫ u in (0 : ℝ)..y, f u) :=
    intervalIntegral.continuous_primitive hint 0
  have heq : avgBox h f = fun x =>
      (1 / (2 * h)) * ((∫ u in (0 : ℝ)..(x + h), f u) - (∫ u in (0 : ℝ)..(x - h), f u)) := by
    ext x; unfold avgBox; congr 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (x - h)) (hint (x - h) (x + h))
    linarith
  rw [heq]
  exact continuous_const.mul
    ((hprim.comp (continuous_id.add continuous_const)).sub
      (hprim.comp (continuous_id.sub continuous_const)))

lemma hasDerivAt_avgBox {h : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (avgBox h f) ((1 / (2 * h)) * (f (x + h) - f (x - h))) x := by
  have hint : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have heq : avgBox h f = fun y =>
      (1 / (2 * h)) * ((∫ u in (0 : ℝ)..(y + h), f u) - (∫ u in (0 : ℝ)..(y - h), f u)) := by
    ext y; unfold avgBox; congr 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (y - h)) (hint (y - h) (y + h))
    linarith
  rw [heq]
  have h1 : HasDerivAt (fun y : ℝ => ∫ u in (0 : ℝ)..(y + h), f u) (f (x + h)) x := by
    have hp := intervalIntegral.integral_hasDerivAt_right (hint 0 (x + h))
      (hf.stronglyMeasurableAtFilter volume (nhds (x + h))) hf.continuousAt
    have hc := hp.comp x ((hasDerivAt_id x).add_const h)
    simpa [Function.comp_def] using hc
  have h2 : HasDerivAt (fun y : ℝ => ∫ u in (0 : ℝ)..(y - h), f u) (f (x - h)) x := by
    have hp := intervalIntegral.integral_hasDerivAt_right (hint 0 (x - h))
      (hf.stronglyMeasurableAtFilter volume (nhds (x - h))) hf.continuousAt
    have hc := hp.comp x ((hasDerivAt_id x).sub_const h)
    simpa [Function.comp_def] using hc
  exact (h1.sub h2).const_mul (1 / (2 * h))

lemma integrable_of_bounded_support {f : ℝ → ℝ} (hm : Measurable f)
    (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) {a b : ℝ}
    (hsupp : ∀ t, t < a ∨ b < t → f t = 0) : Integrable f volume := by
  have hind : Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  refine hind.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]
  by_cases ht : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem ht]; exact h1 t
  · rw [Set.indicator_of_notMem ht]
    have hout : t < a ∨ b < t := by
      by_contra hcon; push Not at hcon; exact ht ⟨hcon.1, hcon.2⟩
    rw [hsupp t hout]

lemma avgBox_integral {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hm : Measurable f)
    (_hf0 : ∀ t, 0 ≤ f t) (hint : Integrable f volume) :
    ∫ x : ℝ, avgBox h f x = ∫ u : ℝ, f u := by
  have hstep1 : ∀ x : ℝ, avgBox h f x =
      (1 / (2 * h)) * ∫ v in (-h)..h, f (x - v) := by
    intro x; unfold avgBox; congr 1
    have hsub := intervalIntegral.integral_comp_sub_left (f := f) (a := -h) (b := h) x
    rw [sub_neg_eq_add] at hsub; exact hsub.symm
  simp_rw [hstep1]
  rw [integral_const_mul]
  have hIoc : ∀ x : ℝ, (∫ v in (-h)..h, f (x - v)) = ∫ v in Set.Ioc (-h) h, f (x - v) :=
    fun x => intervalIntegral.integral_of_le (by linarith)
  simp_rw [hIoc]
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x v : ℝ => f (x - v))
      (volume.prod (volume.restrict (Set.Ioc (-h) h))) :=
    (hm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hint_prod : Integrable (Function.uncurry fun x v : ℝ => f (x - v))
      (volume.prod (volume.restrict (Set.Ioc (-h) h))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · refine Filter.Eventually.of_forall fun v => ?_
      exact hint.comp_sub_right v
    · have hconst : ∀ v : ℝ, ∫ x : ℝ, ‖f (x - v)‖ = ∫ u : ℝ, ‖f u‖ := fun v =>
        integral_sub_right_eq_self (fun u => ‖f u‖) v
      change Integrable (fun v : ℝ => ∫ x : ℝ, ‖f (x - v)‖) (volume.restrict (Set.Ioc (-h) h))
      simp_rw [hconst]
      exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  rw [integral_integral_swap hint_prod]
  have hinner : ∀ v : ℝ, (∫ x : ℝ, f (x - v)) = ∫ u : ℝ, f u :=
    fun v => integral_sub_right_eq_self f v
  simp_rw [hinner]
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
  have h2h : 2 * h ≠ 0 := by positivity
  field_simp [h2h]; ring

lemma iter_avgBox_general {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h) (k : ℕ) :
    let box := Set.indicator (Set.Icc a b) (fun _ : ℝ => (1 : ℝ))
    (∀ t, 0 ≤ (avgBox h)^[k] box t) ∧
    (∀ t, (avgBox h)^[k] box t ≤ 1) ∧
    (∀ t, a + (k : ℝ) * h ≤ t → t ≤ b - (k : ℝ) * h → (avgBox h)^[k] box t = 1) ∧
    (∀ t, t < a - (k : ℝ) * h ∨ b + (k : ℝ) * h < t → (avgBox h)^[k] box t = 0) ∧
    Measurable ((avgBox h)^[k] box) ∧
    Integrable ((avgBox h)^[k] box) volume ∧
    (∫ t : ℝ, (avgBox h)^[k] box t) = b - a := by
  intro box
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero, sub_zero]
    have hnn : ∀ t, 0 ≤ box t := fun t => by unfold box Set.indicator; split_ifs <;> norm_num
    have hle1 : ∀ t, box t ≤ 1 := fun t => by unfold box Set.indicator; split_ifs <;> norm_num
    have hone : ∀ t, a ≤ t → t ≤ b → box t = 1 := fun t h1 h2 =>
      Set.indicator_of_mem (Set.mem_Icc.mpr ⟨h1, h2⟩) _
    have hzero : ∀ t, t < a ∨ b < t → box t = 0 := fun t ht =>
      Set.indicator_of_notMem (fun hm => by rcases ht with h1 | h2 <;> linarith [hm.1, hm.2]) _
    have hm : Measurable box := measurable_const.indicator measurableSet_Icc
    have hint : Integrable box volume := (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hvol : ∫ t : ℝ, box t = b - a := by
      unfold box
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le hab]
    exact ⟨hnn, hle1, hone, hzero, hm, hint, hvol⟩
  | succ n ih =>
    rcases ih with ⟨hnn, hle1, hone, hzero, hm, hint, hvol⟩
    have hstep : (avgBox h)^[n + 1] box = avgBox h ((avgBox h)^[n] box) :=
      Function.iterate_succ_apply' (avgBox h) n box
    rw [hstep]
    have hiint : ∀ u v, IntervalIntegrable ((avgBox h)^[n] box) volume u v :=
      fun u v => hint.intervalIntegrable
    have hnn' := avgBox_nonneg hh hnn
    have hle1' := avgBox_le_one hh hiint hle1
    have hone' : ∀ t, a + ((n + 1 : ℕ) : ℝ) * h ≤ t → t ≤ b - ((n + 1 : ℕ) : ℝ) * h →
        avgBox h ((avgBox h)^[n] box) t = 1 := fun t h1 h2 => by
      push_cast at h1 h2; exact avgBox_eq_one hh hone (by linarith) (by linarith)
    have hzero' : ∀ t, t < a - ((n + 1 : ℕ) : ℝ) * h ∨ b + ((n + 1 : ℕ) : ℝ) * h < t →
        avgBox h ((avgBox h)^[n] box) t = 0 := fun t ht => by
      push_cast at ht
      refine avgBox_eq_zero hh hzero ?_
      rcases ht with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hm' : Measurable (avgBox h ((avgBox h)^[n] box)) := (avgBox_continuous hiint).measurable
    have hint' : Integrable (avgBox h ((avgBox h)^[n] box)) volume :=
      integrable_of_bounded_support hm' hnn' hle1' hzero'
    have hvol' : ∫ t : ℝ, avgBox h ((avgBox h)^[n] box) t = b - a := by
      rw [avgBox_integral hh hm hnn hint, hvol]
    exact ⟨hnn', hle1', hone', hzero', hm', hint', hvol'⟩

lemma unitBump_props {r : ℕ} (hr : 1 ≤ r) :
    (∀ t, 0 ≤ unitBump r t) ∧
    (∀ t, unitBump r t ≤ 1) ∧
    (∀ t, t < 0 ∨ 1 < t → unitBump r t = 0) ∧
    Continuous (unitBump r) ∧
    Integrable (unitBump r) volume ∧
    (∫ t : ℝ, unitBump r t) = 1 / 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hh : (0 : ℝ) < 1 / (4 * (r : ℝ)) := by positivity
  have hprod : (r : ℝ) * (1 / (4 * (r : ℝ))) = 1 / 4 := by field_simp [hrpos.ne']
  have hgen := iter_avgBox_general (a := 1 / 4) (b := 3 / 4) (by norm_num) hh r
  have hprev := iter_avgBox_general (a := 1 / 4) (b := 3 / 4) (by norm_num) hh (r - 1)
  have hcont : Continuous (unitBump r) := by
    have heq : unitBump r = avgBox (1 / (4 * (r : ℝ)))
        ((avgBox (1 / (4 * (r : ℝ))))^[r - 1] unitBox0) := by
      unfold unitBump
      rw [← Function.iterate_succ_apply' (avgBox (1 / (4 * (r : ℝ)))) (r - 1) unitBox0]
      congr 1; omega
    rw [heq]
    exact avgBox_continuous (fun u v => hprev.2.2.2.2.2.1.intervalIntegrable)
  refine ⟨hgen.1, hgen.2.1, fun t ht => hgen.2.2.2.1 t ?_, hcont, hgen.2.2.2.2.2.1, ?_⟩
  · rcases ht with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · unfold unitBump unitBox0; linarith [hgen.2.2.2.2.2.2]

lemma unitBump_zero_endpoints {r : ℕ} (hr : 1 ≤ r) :
    unitBump r 0 = 0 ∧ unitBump r 1 = 0 := by
  have hp := unitBump_props hr
  have h0 : unitBump r 0 = 0 := by
    have hlim : Filter.Tendsto (fun n : ℕ => unitBump r (-(1 / ((n + 1 : ℕ) : ℝ))))
        Filter.atTop (nhds (unitBump r 0)) := by
      refine hp.2.2.2.1.continuousAt.tendsto.comp ?_
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have hconst : (fun n : ℕ => unitBump r (-(1 / ((n + 1 : ℕ) : ℝ)))) = fun _ => 0 := by
      ext n; exact hp.2.2.1 _ (Or.inl (neg_lt_zero.mpr (by positivity)))
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have h1 : unitBump r 1 = 0 := by
    have hlim : Filter.Tendsto (fun n : ℕ => unitBump r (1 + 1 / ((n + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds (unitBump r 1)) := by
      refine hp.2.2.2.1.continuousAt.tendsto.comp ?_
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hconst : (fun n : ℕ => unitBump r (1 + 1 / ((n + 1 : ℕ) : ℝ))) = fun _ => 0 := by
      ext n; exact hp.2.2.1 _ (Or.inr (lt_add_of_pos_right 1 (by positivity)))
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  exact ⟨h0, h1⟩

lemma phiUnit_props {r : ℕ} (hr : 1 ≤ r) :
    (∀ t, 0 ≤ phiUnit r t) ∧
    (∀ t, phiUnit r t ≤ 1) ∧
    (∀ t, 1 ≤ t → t ≤ 2 → phiUnit r t = 1) ∧
    (∀ t, t < 4 / 5 ∨ 11 / 5 < t → phiUnit r t = 0) ∧
    Continuous (phiUnit r) ∧
    Integrable (phiUnit r) volume := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hh : (0 : ℝ) < 1 / (10 * (r : ℝ)) := by positivity
  have hprod : (r : ℝ) * (1 / (10 * (r : ℝ))) = 1 / 10 := by field_simp [hrpos.ne']
  have hgen := iter_avgBox_general (a := 9 / 10) (b := 21 / 10) (by norm_num) hh r
  have hprev := iter_avgBox_general (a := 9 / 10) (b := 21 / 10) (by norm_num) hh (r - 1)
  have hcont : Continuous (phiUnit r) := by
    have heq : phiUnit r = avgBox (1 / (10 * (r : ℝ)))
        ((avgBox (1 / (10 * (r : ℝ))))^[r - 1] phiBox0) := by
      unfold phiUnit
      rw [← Function.iterate_succ_apply' (avgBox (1 / (10 * (r : ℝ)))) (r - 1) phiBox0]
      congr 1; omega
    rw [heq]
    exact avgBox_continuous (fun u v => hprev.2.2.2.2.2.1.intervalIntegrable)
  refine ⟨hgen.1, hgen.2.1, fun t h1 h2 => hgen.2.2.1 t (by linarith) (by linarith),
    fun t ht => hgen.2.2.2.1 t ?_, hcont, hgen.2.2.2.2.2.1⟩
  rcases ht with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

lemma fWeight_props {r : ℕ} (hr : 1 ≤ r) {x y : ℝ} (hy : 0 < y) :
    (∀ t, 0 ≤ fWeight r x y t) ∧
    (∀ t, fWeight r x y t ≤ 1) ∧
    (∀ t, t ≤ x - y ∨ x ≤ t → fWeight r x y t = 0) ∧
    Continuous (fWeight r x y) ∧
    Integrable (fWeight r x y) volume ∧
    (∫ t : ℝ, fWeight r x y t) = y / 2 := by
  have hp := unitBump_props hr
  have hend := unitBump_zero_endpoints hr
  refine ⟨fun t => hp.1 _, fun t => hp.2.1 _, fun t ht => ?_, ?_, ?_, ?_⟩
  · unfold fWeight
    rcases ht with h1 | h2
    · rcases eq_or_lt_of_le h1 with rfl | hlt
      · simp [hend.1]
      · exact hp.2.2.1 _ (Or.inl (div_neg_of_neg_of_pos (by linarith) hy))
    · rcases eq_or_lt_of_le h2 with rfl | hgt
      · have : (x - (x - y)) / y = 1 := by field_simp [hy.ne']; ring
        rw [this, hend.2]
      · refine hp.2.2.1 _ (Or.inr ?_)
        rw [one_lt_div hy]; linarith
  · unfold fWeight; exact hp.2.2.2.1.comp (by fun_prop)
  · unfold fWeight
    have hcomp : (fun t : ℝ => unitBump r ((t - (x - y)) / y)) =
        (fun t : ℝ => unitBump r (y⁻¹ * t + (-(x - y) / y))) := by
      ext t; congr 1; ring
    rw [hcomp]
    exact (hp.2.2.2.2.1.comp_add_right (-(x - y) / y)).comp_mul_left' (inv_ne_zero hy.ne')
  · unfold fWeight
    have hcomp : (fun t : ℝ => unitBump r ((t - (x - y)) / y)) =
        (fun t : ℝ => unitBump r (y⁻¹ * t + (-(x - y) / y))) := by
      ext t; congr 1; ring
    rw [hcomp, Measure.integral_comp_mul_left (fun u => unitBump r (u + (-(x - y) / y))) y⁻¹,
      integral_add_right_eq_self (unitBump r), hp.2.2.2.2.2]
    rw [inv_inv, abs_of_pos hy, smul_eq_mul]; ring

/-! ### 3. Primorial, sifted sums, and remainders -/

def primorial (z : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range z).filter Nat.Prime, p

lemma primorial_pos (z : ℕ) : 0 < primorial z :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs : Squarefree (∏ p ∈ s, p) :=
      ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha (hS p (Finset.mem_insert_of_mem hp))).mpr
          (fun heq => has (heq ▸ hp))
    exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, hs⟩

lemma primorial_squarefree (z : ℕ) : Squarefree (primorial z) :=
  squarefree_prod_primes _ (fun _ hp => (Finset.mem_filter.mp hp).2)

private lemma prime_dvd_finset_prod_iff' {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
    p ∣ ∏ x ∈ S, f x ↔ ∃ x ∈ S, p ∣ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, hp.dvd_mul, ih]
    simp

lemma prime_dvd_primorial_iff {z p : ℕ} (hp : p.Prime) :
    p ∣ primorial z ↔ p < z := by
  unfold primorial
  rw [prime_dvd_finset_prod_iff' hp]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have hq' := Finset.mem_filter.mp hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.2).mp hqp
    rw [heq]; exact Finset.mem_range.mp hq'.1
  · intro hlt
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩, dvd_rfl⟩

lemma coprime_primorial_iff {m z : ℕ} :
    Nat.Coprime m (primorial z) ↔ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p := by
  constructor
  · intro hcop p hp hpm
    by_contra hlt; push Not at hlt
    have hpP : p ∣ primorial z := (prime_dvd_primorial_iff hp).mpr hlt
    have h1 : p ∣ Nat.gcd m (primorial z) := Nat.dvd_gcd hpm hpP
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  · intro h
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hpP : p ∣ primorial z := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hlt : p < z := (prime_dvd_primorial_iff hp).mp hpP
    exact (not_le_of_gt hlt) (h p hp hpm)

def multSum (f : ℝ → ℝ) (Nmax d : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 Nmax).filter (fun m : ℕ => d ∣ m), f (m : ℝ)

def siftSum (f : ℝ → ℝ) (Nmax d z : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 Nmax).filter (fun m : ℕ => d ∣ m ∧ Nat.Coprime m (primorial z)),
    f (m : ℝ)

def remA (f : ℝ → ℝ) (Nmax d : ℕ) (mass : ℝ) : ℝ :=
  multSum f Nmax d - mass / (d : ℝ)

/-! ### 4. Standard divisor bound `τ(n) ≤ C_ε n^ε` -/

private lemma rpow_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma tau_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ + 1
  let B : ℝ := ∏ p ∈ (Finset.range K).filter Nat.Prime, ((2 : ℝ) / ((p : ℝ) ^ ε - 1) + 2)
  have hBpos : 0 < B := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have h1 : (1 : ℝ) < (p : ℝ) ^ ε := Real.one_lt_rpow (by linarith) hε
    positivity
  refine ⟨B, hBpos, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hfactor : ((n.divisors.card : ℕ) : ℝ) / (n : ℝ) ^ ε =
      ∏ p ∈ n.primeFactors,
        (((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ ε) := by
    have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
      Nat.card_divisors hn0
    have hval : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      have h1 : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
      exact h1.symm
    rw [hcard, Nat.cast_prod]
    conv_lhs => rhs; rw [hval, Nat.cast_prod]
    rw [rpow_finset_prod _ _ (fun p _ => by positivity), ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    push_cast; rfl
  have hpos_n : (0 : ℝ) < (n : ℝ) ^ ε := Real.rpow_pos_of_pos (by exact_mod_cast hn) ε
  rw [← div_le_iff₀ hpos_n, hfactor]
  have hterm : ∀ p ∈ n.primeFactors,
      (((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ ε) ≤
        if p < K then ((2 : ℝ) / ((p : ℝ) ^ ε - 1) + 2) else 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    set a := n.factorization p
    have hpow : ((p : ℝ) ^ a) ^ ε = ((p : ℝ) ^ ε) ^ a := by
      rw [← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hpow]
    split_ifs with hlt
    · have h1 : (1 : ℝ) < (p : ℝ) ^ ε := Real.one_lt_rpow (by linarith) hε
      have hber : (1 : ℝ) + (a : ℝ) * ((p : ℝ) ^ ε - 1) ≤ ((p : ℝ) ^ ε) ^ a := by
        have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ (p : ℝ) ^ ε - 1 by linarith) a
        simpa [add_sub_cancel] using hb
      have hden_pos : (0 : ℝ) < ((p : ℝ) ^ ε) ^ a := by positivity
      rw [div_le_iff₀ hden_pos]
      have hdpos : (0 : ℝ) < (p : ℝ) ^ ε - 1 := by linarith
      have h1le : (1 : ℝ) ≤ ((p : ℝ) ^ ε) ^ a := one_le_pow₀ h1.le
      have hstep : (a : ℝ) ≤ (((p : ℝ) ^ ε) ^ a) / ((p : ℝ) ^ ε - 1) := by
        rw [le_div_iff₀ hdpos]; linarith
      have hqnn : (0 : ℝ) ≤ (((p : ℝ) ^ ε) ^ a) / ((p : ℝ) ^ ε - 1) := by positivity
      have hdist : (2 / ((p : ℝ) ^ ε - 1) + 2) * ((p : ℝ) ^ ε) ^ a =
          2 * ((((p : ℝ) ^ ε) ^ a) / ((p : ℝ) ^ ε - 1)) + 2 * ((p : ℝ) ^ ε) ^ a := by ring
      push_cast
      rw [hdist]
      linarith
    · push Not at hlt
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have hK : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
          have : (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p by omega)
          exact (Nat.le_ceil _).trans this
        have := Real.rpow_le_rpow (by positivity) hK hε.le
        rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at this
      have hden_pos : (0 : ℝ) < ((p : ℝ) ^ ε) ^ a := by positivity
      rw [div_le_one hden_pos]
      have h2a : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
        have : a + 1 ≤ 2 ^ a := by
          induction a with
          | zero => simp
          | succ m ihm =>
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp
            · have : 2 ≤ 2 ^ m := Nat.le_self_pow hm.ne' 2
              calc m + 1 + 1 ≤ 2 ^ m + 2 ^ m := by omega
                _ = 2 ^ (m + 1) := by ring
        exact_mod_cast this
      exact h2a.trans (pow_le_pow_left₀ (by norm_num) h2le a)
  have hprod_le : ∀ (S : Finset ℕ) (f g : ℕ → ℝ),
      (∀ p ∈ S, 0 ≤ f p) → (∀ p ∈ S, f p ≤ g p) → ∏ p ∈ S, f p ≤ ∏ p ∈ S, g p := by
    intro S f g
    induction S using Finset.induction_on with
    | empty => intros; simp
    | @insert a s has ih =>
      intro hf hfg
      rw [Finset.prod_insert has, Finset.prod_insert has]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
          (fun p hp => hfg p (Finset.mem_insert_of_mem hp)))
        (Finset.prod_nonneg fun p hp => hf p (Finset.mem_insert_of_mem hp))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
  calc ∏ p ∈ n.primeFactors,
        (((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ ε)
      ≤ ∏ p ∈ n.primeFactors, (if p < K then ((2 : ℝ) / ((p : ℝ) ^ ε - 1) + 2) else 1) :=
        hprod_le _ _ _ (fun p _ => by positivity) hterm
    _ = ∏ p ∈ n.primeFactors.filter (fun p => p < K), ((2 : ℝ) / ((p : ℝ) ^ ε - 1) + 2) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ ≤ ∏ p ∈ (Finset.range K).filter Nat.Prime, ((2 : ℝ) / ((p : ℝ) ^ ε - 1) + 2) := by
        refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_ ?_ ?_
        · intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp2, Nat.prime_of_mem_primeFactors hp1⟩
        · intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          have h1 : (1 : ℝ) < (p : ℝ) ^ ε := Real.one_lt_rpow (by linarith) hε
          positivity
        · intro p hp _
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have h1 : (1 : ℝ) < (p : ℝ) ^ ε := Real.one_lt_rpow (by linarith) hε
          have : (0 : ℝ) ≤ 2 / ((p : ℝ) ^ ε - 1) := by positivity
          linarith

/-! ### 5. Exact Iwaniec-Laborde (1981) rational parameters -/

def ilTheta : ℝ := 9 / 20
def ilDelta : ℝ := 19 / 35
def ilD1Exp : ℝ := 7 / 40
def ilA : ℝ := 6
def ilB : ℝ := 4871 / 1000
def ilC : ℝ := 210 / 19 - 1 - 4871 / 1000

lemma il_params_basic :
    ilB + ilC + 1 = ilA / ilDelta ∧
    1 ≤ ilB ∧ ilB ≤ ilC ∧ ilC ≤ ilA ∧
    ilB / ilA < ilTheta / ilDelta ∧ ilTheta / ilDelta < ilC / ilA ∧
    0 < 2 * ilC - ilB - 1 := by
  unfold ilTheta ilDelta ilA ilB ilC
  norm_num

end

end IwaniecLaborde
