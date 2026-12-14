import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.ComplementaryWindows
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.BochnerWeilExplicitFormula
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.CitedPremisesK2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.MellinSpectral (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

open Complex MeasureTheory Set Filter Topology Metric ArithmeticFunction

open BuchstabSwitchingK2.SmoothExplicitFormula

noncomputable section

def quadKernelC (u : ℝ) : ℂ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) u -
    (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (2 : ℂ)) u

def mellinQuad (s : ℂ) : ℂ :=
  1 / ((s + 1) * (s + 2))

def cesaroKernelC (u : ℝ) : ℂ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (0 : ℂ)) u -
    (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) u

def quadMajorantKernelC (J : ℕ) (L : ℝ) (u : ℝ) : ℂ :=
  quadKernelC u -
    (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc 1 J,
      (1 / ((j : ℂ))) *
        ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
         (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)

def mellinQuadMajorant (J : ℕ) (L : ℝ) (s : ℂ) : ℂ :=
  mellinQuad s -
    (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc 1 J,
      1 / ((j : ℂ) * (s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ)))

def logSmoothLinearKernelC (Δ : ℝ) (u : ℝ) : ℂ :=
  if 0 < u then
    if u ≤ 1 then (u : ℂ)
    else if u ≤ Real.exp Δ then ((u * (1 - Real.log u / Δ) : ℝ) : ℂ)
    else 0
  else 0

def mellinLogSmoothLinear (Δ : ℝ) (s : ℂ) : ℂ :=
  (Complex.exp ((s + 1) * (Δ : ℂ)) - 1) / ((Δ : ℂ) * (s + 1) ^ 2)

theorem quadKernelC_eq_of_pos {u : ℝ} (hu : 0 < u) :
    quadKernelC u = if u ≤ 1 then ((u * (1 - u) : ℝ) : ℂ) else 0 := by
  unfold quadKernelC
  by_cases hu1 : u ≤ 1
  · have hmem : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, hu1⟩
    simp only [Set.indicator_of_mem hmem, hu1, ↓reduceIte, cpow_one]
    have h2 : (u : ℂ) ^ (2 : ℂ) = (u : ℂ) ^ (2 : ℕ) := Complex.cpow_natCast (u : ℂ) 2
    rw [h2]
    push_cast
    ring
  · have hnot : u ∉ Set.Ioc (0 : ℝ) 1 := fun h => hu1 h.2
    simp [hu1]

theorem continuousAt_quadKernelC {u : ℝ} (hu : 0 < u) : ContinuousAt quadKernelC u := by
  let g : ℝ → ℂ := fun t => ((t * max (1 - t) 0 : ℝ) : ℂ)
  have hg : Continuous g :=
    Complex.continuous_ofReal.comp
      (continuous_id.mul ((continuous_const.sub continuous_id).max continuous_const))
  have hev : g =ᶠ[𝓝 u] quadKernelC := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
    rw [quadKernelC_eq_of_pos ht]
    dsimp [g]
    by_cases ht1 : t ≤ 1
    · simp [ht1]
    · simp [ht1, max_eq_right (by linarith : 1 - t ≤ 0)]
  exact hg.continuousAt.congr hev

theorem continuousAt_cesaroKernelC {u : ℝ} (hu : 0 < u) : ContinuousAt cesaroKernelC u := by
  let g : ℝ → ℂ := fun t => ((max (1 - t) 0 : ℝ) : ℂ)
  have hg : Continuous g :=
    Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)
  have hev : g =ᶠ[𝓝 u] cesaroKernelC := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
    unfold cesaroKernelC
    dsimp [g]
    by_cases ht1 : t ≤ 1
    · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
      simp [Set.indicator_of_mem hmem, max_eq_left (by linarith : 0 ≤ 1 - t), cpow_zero, cpow_one]
    · have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h => ht1 h.2
      simp [Set.indicator_of_notMem hnot, max_eq_right (by linarith : 1 - t ≤ 0)]
  exact hg.continuousAt.congr hev

theorem continuousAt_quadMajorantKernelC (J : ℕ) (L : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (quadMajorantKernelC J L) u := by
  have hterm : ∀ j : ℕ, ContinuousAt
      (fun t : ℝ =>
        (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 1 : ℕ) : ℂ)) t -
        (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 2 : ℕ) : ℂ)) t) u := by
    intro j
    let g : ℝ → ℂ := fun t => ((t ^ (j + 1) * max (1 - t) 0 : ℝ) : ℂ)
    have hg : Continuous g :=
      Complex.continuous_ofReal.comp
        ((continuous_pow (j + 1)).mul ((continuous_const.sub continuous_id).max continuous_const))
    have hev : g =ᶠ[𝓝 u] fun t : ℝ =>
        (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 1 : ℕ) : ℂ)) t -
        (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 2 : ℕ) : ℂ)) t := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
      dsimp [g]
      by_cases ht1 : t ≤ 1
      · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
        simp only [Set.indicator_of_mem hmem, max_eq_left (by linarith : 0 ≤ 1 - t)]
        rw [Complex.cpow_natCast, Complex.cpow_natCast]
        push_cast
        rw [pow_succ]
        ring
      · have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h => ht1 h.2
        simp [Set.indicator_of_notMem hnot, max_eq_right (by linarith : 1 - t ≤ 0)]
    exact hg.continuousAt.congr hev
  unfold quadMajorantKernelC
  refine (continuousAt_quadKernelC hu).sub (continuousAt_const.mul ?_)
  induction Finset.Icc 1 J using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert j s hj ih =>
    have heq : (fun t : ℝ => ∑ i ∈ insert j s, (1 / (i : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((i + 1 : ℕ) : ℂ)) t -
           (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((i + 2 : ℕ) : ℂ)) t)) =
        fun t : ℝ => (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 1 : ℕ) : ℂ)) t -
           (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 2 : ℕ) : ℂ)) t) +
        ∑ i ∈ s, (1 / (i : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((i + 1 : ℕ) : ℂ)) t -
           (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((i + 2 : ℕ) : ℂ)) t) := by
      ext t; exact Finset.sum_insert hj
    rw [heq]
    exact (continuousAt_const.mul (hterm j)).add ih

theorem continuousAt_logSmoothLinearKernelC {Δ : ℝ} (hΔ : 0 < Δ) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (logSmoothLinearKernelC Δ) u := by
  let h0 : ℝ → ℝ := fun t => 1 - Real.log t / Δ
  have hh0 : ContinuousAt h0 u :=
    continuousAt_const.sub ((Real.continuousAt_log hu.ne').div_const Δ)
  have hh1 : ContinuousAt (fun t : ℝ => max (0 : ℝ) (h0 t)) u :=
    continuousAt_const.max hh0
  have hh2 : ContinuousAt (fun t : ℝ => min (1 : ℝ) (max (0 : ℝ) (h0 t))) u :=
    continuousAt_const.min hh1
  have hg_real : ContinuousAt (fun t : ℝ => t * min (1 : ℝ) (max (0 : ℝ) (h0 t))) u :=
    continuousAt_id.mul hh2
  let g : ℝ → ℂ := fun t => ((t * min (1 : ℝ) (max (0 : ℝ) (h0 t)) : ℝ) : ℂ)
  have hg : ContinuousAt g u := Complex.continuous_ofReal.continuousAt.comp hg_real
  have hev : g =ᶠ[𝓝 u] logSmoothLinearKernelC Δ := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
    unfold logSmoothLinearKernelC
    dsimp [g, h0]
    simp only [ht, ↓reduceIte]
    by_cases ht1 : t ≤ 1
    · have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
      have hge1 : 1 ≤ 1 - Real.log t / Δ := by
        have : Real.log t / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog hΔ.le
        linarith
      simp [ht1, max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
    · push Not at ht1
      have hlog_pos : 0 < Real.log t := Real.log_pos ht1
      by_cases hte : t ≤ Real.exp Δ
      · have hlog_le : Real.log t ≤ Δ := (Real.log_le_iff_le_exp ht).mpr hte
        have hnn : 0 ≤ 1 - Real.log t / Δ := by
          have : Real.log t / Δ ≤ 1 := (div_le_one hΔ).mpr hlog_le
          linarith
        have hle1 : 1 - Real.log t / Δ ≤ 1 := by
          have : 0 ≤ Real.log t / Δ := div_nonneg hlog_pos.le hΔ.le
          linarith
        simp [not_le.mpr ht1, hte, max_eq_right hnn, min_eq_right hle1]
      · push Not at hte
        have hlog_gt : Δ < Real.log t := (Real.lt_log_iff_exp_lt ht).mpr hte
        have hnp : 1 - Real.log t / Δ ≤ 0 := by
          have : 1 < Real.log t / Δ := (one_lt_div hΔ).mpr hlog_gt
          linarith
        simp [not_le.mpr ht1, not_le.mpr hte, max_eq_left hnp]
  exact hg.congr hev

theorem hasMellin_cesaroKernelC {s : ℂ} (hs : 0 < s.re) :
    HasMellin cesaroKernelC s (mellinCesaro s) := by
  have h0 := hasMellin_cpow_Ioc (0 : ℂ) (s := s) (by simp [hs])
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have hsub := hasMellin_sub h0.1 h1.1
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  rw [h0.2, h1.2, add_zero]
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  unfold mellinCesaro
  field_simp [hs0, hs1]
  ring

theorem hasMellin_quadKernelC {s : ℂ} (hs : -1 < s.re) :
    HasMellin quadKernelC s (mellinQuad s) := by
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h2 := hasMellin_cpow_Ioc (2 : ℂ) (s := s) (by simp; linarith)
  have hsub := hasMellin_sub h1.1 h2.1
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  rw [h1.2, h2.2]
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hs2 : s + 2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  unfold mellinQuad
  field_simp [hs1, hs2]
  ring

private lemma integrable_finset_sum' {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hf_i : Integrable (f i) μ := hf i (Finset.mem_insert_self i t)
    have hf_t : ∀ j ∈ t, Integrable (f j) μ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun a => ∑ j ∈ insert i t, f j a) = fun a => f i a + ∑ j ∈ t, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [heq]
    exact hf_i.add (ih hf_t)

private lemma integral_finset_sum' {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hf_i : Integrable (f i) μ := hf i (Finset.mem_insert_self i t)
    have hf_t : ∀ j ∈ t, Integrable (f j) μ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun a => ∑ j ∈ insert i t, f j a) = fun a => f i a + ∑ j ∈ t, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [heq, integral_add hf_i (integrable_finset_sum' t hf_t), ih hf_t, Finset.sum_insert hi]

lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hf_i : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have hf_t : ∀ j ∈ t, IntervalIntegrable (f j) volume a b := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [heq]
    exact hf_i.add (ih hf_t)

private lemma continuous_finset_sum' {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i t hi ih =>
    have heq : (fun a => ∑ j ∈ insert i t, f j a) = fun a => f i a + ∑ j ∈ t, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hf_i : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have hf_t : ∀ j ∈ t, IntervalIntegrable (f j) volume a b := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [heq, intervalIntegral.integral_add hf_i (intervalIntegrable_finset_sum' t hf_t), ih hf_t, Finset.sum_insert hi]

theorem hasMellin_quadMajorantKernelC (J : ℕ) (L : ℝ) {s : ℂ} (hs : -1 < s.re) :
    HasMellin (quadMajorantKernelC J L) s (mellinQuadMajorant J L s) := by
  have hq := hasMellin_quadKernelC hs
  have hterm : ∀ j ∈ Finset.Icc 1 J,
      HasMellin
        (fun u : ℝ =>
          (1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u))
        s (1 / ((j : ℂ) * (s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ)))) := by
    intro j hj
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj_pos.ne'
    have hre1 : 0 < s.re + (((j + 1 : ℕ) : ℂ)).re := by
      simp only [Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re]; linarith
    have hre2 : 0 < s.re + (((j + 2 : ℕ) : ℂ)).re := by
      simp only [Nat.cast_add, Nat.cast_ofNat, add_re, natCast_re, re_ofNat]; linarith
    have hm1 := hasMellin_cpow_Ioc (((j + 1 : ℕ) : ℂ)) (s := s) hre1
    have hm2 := hasMellin_cpow_Ioc (((j + 2 : ℕ) : ℂ)) (s := s) hre2
    have hsub := hasMellin_sub hm1.1 hm2.1
    have hmc : MellinConvergent
        (fun u => (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s := by
      unfold MellinConvergent
      have heq : (fun u : ℝ => (u : ℂ) ^ (s - 1) • ((1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u))) =
          fun u : ℝ => (1 / (j : ℂ)) * ((u : ℂ) ^ (s - 1) •
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) := by
        ext u; simp [smul_eq_mul]; ring
      rw [heq]; exact hsub.1.const_mul (1 / (j : ℂ))
    refine ⟨hmc, ?_⟩
    rw [show mellin (fun u => (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s =
        (1 / (j : ℂ)) * mellin (fun u =>
          (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
          (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u) s from by
      unfold mellin
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp [smul_eq_mul]; ring]
    rw [hsub.2, hm1.2, hm2.2]
    have hs1 : s + ((j + 1 : ℕ) : ℂ) ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
    have hs2 : s + ((j + 2 : ℕ) : ℂ) ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
    have hdiff : s + ((j + 2 : ℕ) : ℂ) - (s + ((j + 1 : ℕ) : ℂ)) = 1 := by push_cast; ring
    field_simp [hj_ne, hs1, hs2]
    push_cast; ring
  have hsum_mc : MellinConvergent
      (fun u => ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
        ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
         (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s := by
    unfold MellinConvergent
    have heq : (fun u : ℝ => (u : ℂ) ^ (s - 1) •
        ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) =
        fun u : ℝ => ∑ j ∈ Finset.Icc 1 J, (u : ℂ) ^ (s - 1) •
          ((1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) := by
      ext u; simp [Finset.mul_sum]
    rw [heq]
    exact integrable_finset_sum' _ fun j hj => (hterm j hj).1
  have hsum_val : mellin
      (fun u => ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
        ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
         (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s =
      ∑ j ∈ Finset.Icc 1 J,
        1 / ((j : ℂ) * (s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ))) := by
    unfold mellin
    have heq : (fun u : ℝ => (u : ℂ) ^ (s - 1) •
        ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) =
        fun u : ℝ => ∑ j ∈ Finset.Icc 1 J, (u : ℂ) ^ (s - 1) •
          ((1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) := by
      ext u; simp [Finset.mul_sum]
    rw [heq, integral_finset_sum' _ fun j hj => (hterm j hj).1]
    exact Finset.sum_congr rfl fun j hj => (hterm j hj).2
  have htail_mc : MellinConvergent
      (fun u => (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
        ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
         (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s := by
    unfold MellinConvergent
    have heq : (fun u : ℝ => (u : ℂ) ^ (s - 1) • ((1 / (L : ℂ)) *
          ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u))) =
        fun u : ℝ => (1 / (L : ℂ)) * ((u : ℂ) ^ (s - 1) •
          ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) := by
      ext u; simp [smul_eq_mul]; ring
    rw [heq]; exact hsum_mc.const_mul (1 / (L : ℂ))
  have hsub := hasMellin_sub hq.1 htail_mc
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  rw [hq.2]
  unfold mellinQuadMajorant
  congr 1
  rw [show mellin (fun u => (1 / (L : ℂ)) *
        ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s =
      (1 / (L : ℂ)) * mellin (fun u =>
        ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s from by
    unfold mellin
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [smul_eq_mul]; ring]
  rw [hsum_val]

theorem hasMellin_logSmoothLinearKernelC {Δ : ℝ} (hΔ : 0 < Δ) {s : ℂ} (hs : -1 < s.re) :
    HasMellin (logSmoothLinearKernelC Δ) s (mellinLogSmoothLinear Δ s) := by
  have h1_lt_e : (1 : ℝ) < Real.exp Δ := Real.one_lt_exp_iff.mpr hΔ
  have ha_re : 0 < (s + 1).re := by simp; linarith
  have ha_ne : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos ha_re
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) • logSmoothLinearKernelC Δ u
  have hf_zero_gt : ∀ u : ℝ, Real.exp Δ < u → f u = 0 := fun u hu => by
    have hu_pos : 0 < u := lt_trans (Real.exp_pos Δ) hu
    have hnot1 : ¬ u ≤ 1 := not_le.mpr (lt_trans h1_lt_e hu)
    have hnote : ¬ u ≤ Real.exp Δ := not_le.mpr hu
    simp [f, logSmoothLinearKernelC, hu_pos, hnot1, hnote]
  have hf_on_1 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, f u = (u : ℂ) ^ s := fun u hu => by
    simp only [f, logSmoothLinearKernelC, hu.1, hu.2, ↓reduceIte, smul_eq_mul]
    have hmul := Complex.cpow_add (s - 1) 1 (Complex.ofReal_ne_zero.mpr hu.1.ne')
    rw [cpow_one, show s - 1 + 1 = s by ring] at hmul
    exact hmul.symm
  have hf_on_2 : ∀ u ∈ Set.Ioc (1 : ℝ) (Real.exp Δ),
      f u = (u : ℂ) ^ s * (1 - ((Real.log u : ℝ) : ℂ) / (Δ : ℂ)) := fun u hu => by
    have hu_pos : 0 < u := lt_trans zero_lt_one hu.1
    have hnot1 : ¬ u ≤ 1 := not_le.mpr hu.1
    simp only [f, logSmoothLinearKernelC, hu_pos, hnot1, hu.2, ↓reduceIte, smul_eq_mul]
    push_cast
    have hmul : (u : ℂ) ^ (s - 1) * (u : ℂ) = (u : ℂ) ^ s := by
      have := Complex.cpow_add (s - 1) 1 (Complex.ofReal_ne_zero.mpr hu_pos.ne')
      rw [cpow_one, show s - 1 + 1 = s by ring] at this
      exact this.symm
    calc (u : ℂ) ^ (s - 1) * ((u : ℂ) * (1 - (Real.log u : ℂ) / (Δ : ℂ)))
        = ((u : ℂ) ^ (s - 1) * (u : ℂ)) * (1 - (Real.log u : ℂ) / (Δ : ℂ)) := by ring
      _ = (u : ℂ) ^ s * (1 - (Real.log u : ℂ) / (Δ : ℂ)) := by rw [hmul]

  have hint1 : IntegrableOn f (Set.Ioc (0 : ℝ) 1) volume := by
    have hcp := (hasMellin_cpow_Ioc (1 : ℂ) (s := s) ha_re).1
    have hcp_ioc : IntegrableOn (fun u : ℝ => (u : ℂ) ^ s) (Set.Ioc (0 : ℝ) 1) volume := by
      refine (hcp.mono_set Set.Ioc_subset_Ioi_self).congr_fun (fun u hu => ?_) measurableSet_Ioc
      simp only [Set.indicator_of_mem hu, smul_eq_mul]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.1.ne')]
      ring_nf
    exact hcp_ioc.congr_fun (fun u hu => (hf_on_1 u hu).symm) measurableSet_Ioc

  have hint2_cont : ContinuousOn
      (fun u : ℝ => (u : ℂ) ^ s * (1 - (Real.log u : ℂ) / (Δ : ℂ)))
      (Set.Icc (1 : ℝ) (Real.exp Δ)) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ s) u :=
      (Complex.continuousAt_ofReal_cpow_const u s (Or.inr hu_pos.ne'))
    have h2 : ContinuousAt (fun t : ℝ => (1 : ℂ) - (Real.log t : ℂ) / (Δ : ℂ)) u :=
      continuousAt_const.sub
        ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu_pos.ne')).div_const _)
    exact (h1.mul h2).continuousWithinAt
  have hint2 : IntegrableOn f (Set.Ioc (1 : ℝ) (Real.exp Δ)) volume := by
    have hi := (hint2_cont.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
    exact hi.congr_fun (fun u hu => (hf_on_2 u hu).symm) measurableSet_Ioc
  have hint3 : IntegrableOn f (Set.Ioi (Real.exp Δ)) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi (Real.exp Δ))).congr_fun
      (fun u hu => (hf_zero_gt u hu).symm) measurableSet_Ioi
  have hunion1 : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (Real.exp Δ) ∪ Set.Ioi (Real.exp Δ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos Δ).le).symm
  have hunion2 : Set.Ioc (0 : ℝ) (Real.exp Δ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 (Real.exp Δ) :=
    (Set.Ioc_union_Ioc_eq_Ioc zero_le_one h1_lt_e.le).symm
  have hint_all : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
    rw [hunion1, hunion2]
    exact (hint1.union hint2).union hint3
  refine ⟨hint_all, ?_⟩
  unfold mellin
  change ∫ u in Set.Ioi (0 : ℝ), f u = mellinLogSmoothLinear Δ s
  rw [hunion1, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi (hunion2 ▸ hint1.union hint2) hint3]
  have hzero3 : ∫ u in Set.Ioi (Real.exp Δ), f u = 0 := by
    rw [setIntegral_congr_fun (s := Set.Ioi (Real.exp Δ)) measurableSet_Ioi
      (fun u hu => hf_zero_gt u hu), integral_zero]
  rw [hzero3, add_zero, hunion2, setIntegral_union
    (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2]

  have hval1 : ∫ u in Set.Ioc (0 : ℝ) 1, f u = 1 / (s + 1) := by
    have hcp := hasMellin_cpow_Ioc (1 : ℂ) (s := s) ha_re
    rw [← hcp.2]
    unfold mellin
    conv_lhs =>
      rw [show Set.Ioc (0 : ℝ) 1 = Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 1 from
          (Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self).symm,
        ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    by_cases hu1 : u ≤ 1
    · have hmem : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, hu1⟩
      rw [Set.indicator_of_mem hmem, hf_on_1 u hmem, Set.indicator_of_mem hmem, smul_eq_mul,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
      ring_nf
    · have hnot : u ∉ Set.Ioc (0 : ℝ) 1 := fun h => hu1 h.2
      simp [Set.indicator_of_notMem hnot]

  have hval2 : ∫ u in Set.Ioc (1 : ℝ) (Real.exp Δ), f u =
      mellinLogSmoothLinear Δ s - 1 / (s + 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hf_on_2,
      ← intervalIntegral.integral_of_le h1_lt_e.le]
    let F : ℝ → ℂ := fun u =>
      ((1 - (Real.log u : ℂ) / (Δ : ℂ)) / (s + 1) + 1 / ((Δ : ℂ) * (s + 1) ^ 2)) *
        (u : ℂ) ^ (s + 1)
    have hF_deriv : ∀ u ∈ Set.uIcc (1 : ℝ) (Real.exp Δ),
        HasDerivAt F ((u : ℂ) ^ s * (1 - (Real.log u : ℂ) / (Δ : ℂ))) u := by
      intro u hu
      rw [Set.uIcc_of_le h1_lt_e.le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hd_log : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((u : ℂ)⁻¹) u := by
        simpa [Complex.ofReal_inv] using (Real.hasDerivAt_log hu_pos.ne').ofReal_comp
      have hd_pre : HasDerivAt
          (fun t : ℝ => (1 - (Real.log t : ℂ) / (Δ : ℂ)) / (s + 1) + 1 / ((Δ : ℂ) * (s + 1) ^ 2))
          (-((u : ℂ)⁻¹ / (Δ : ℂ)) / (s + 1)) u := by
        have h1 := ((hasDerivAt_const u (1 : ℂ)).fun_sub (hd_log.div_const (Δ : ℂ))).div_const (s + 1)
        simpa using h1.add_const (1 / ((Δ : ℂ) * (s + 1) ^ 2))
      have hd_pow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (s + 1))
          ((s + 1) * (u : ℂ) ^ s) u := by
        have hcexp : HasDerivAt (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (s + 1)))
            (Complex.exp ((Real.log u : ℂ) * (s + 1)) * ((u : ℂ)⁻¹ * (s + 1))) u :=
          (hd_log.mul_const (s + 1)).cexp
        have hev : (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (s + 1))) =ᶠ[𝓝 u]
            fun t : ℝ => (t : ℂ) ^ (s + 1) := by
          filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu_pos)] with t (ht : 0 < t)
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
            ← Complex.ofReal_log ht.le]
        refine (hcexp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
        rw [Complex.ofReal_log hu_pos.le, ← Complex.cpow_def_of_ne_zero hu_ne]
        have h1 : (u : ℂ) ^ (s + 1) * (u : ℂ)⁻¹ = (u : ℂ) ^ s := by
          rw [Complex.cpow_add s 1 hu_ne, cpow_one]; field_simp [hu_ne]
        calc (u : ℂ) ^ (s + 1) * ((u : ℂ)⁻¹ * (s + 1))
            = (s + 1) * ((u : ℂ) ^ (s + 1) * (u : ℂ)⁻¹) := by ring
          _ = (s + 1) * (u : ℂ) ^ s := by rw [h1]
      refine (hd_pre.fun_mul hd_pow).congr_deriv ?_
      have hpow_inv : (u : ℂ)⁻¹ * (u : ℂ) ^ (s + 1) = (u : ℂ) ^ s := by
        have h := Complex.cpow_add s 1 hu_ne
        rw [h, cpow_one]
        field_simp [hu_ne]
      calc -((u : ℂ)⁻¹ / (Δ : ℂ)) / (s + 1) * (u : ℂ) ^ (s + 1) +
              ((1 - (Real.log u : ℂ) / (Δ : ℂ)) / (s + 1) + 1 / ((Δ : ℂ) * (s + 1) ^ 2)) *
                ((s + 1) * (u : ℂ) ^ s)
          = -(((u : ℂ)⁻¹ * (u : ℂ) ^ (s + 1)) / ((Δ : ℂ) * (s + 1))) +
              ((1 - (Real.log u : ℂ) / (Δ : ℂ)) / (s + 1) + 1 / ((Δ : ℂ) * (s + 1) ^ 2)) *
                ((s + 1) * (u : ℂ) ^ s) := by field_simp [ha_ne, hΔC]
        _ = -((u : ℂ) ^ s / ((Δ : ℂ) * (s + 1))) +
              ((1 - (Real.log u : ℂ) / (Δ : ℂ)) / (s + 1) + 1 / ((Δ : ℂ) * (s + 1) ^ 2)) *
                ((s + 1) * (u : ℂ) ^ s) := by rw [hpow_inv]
        _ = (u : ℂ) ^ s * (1 - (Real.log u : ℂ) / (Δ : ℂ)) := by field_simp [ha_ne, hΔC]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((hint2_cont.mono (by rw [Set.uIcc_of_le h1_lt_e.le])).intervalIntegrable)]
    dsimp [F]
    simp only [Real.log_exp, Real.log_one, Complex.ofReal_zero, zero_div, sub_zero,
      Complex.one_cpow, mul_one, div_self hΔC, sub_self, zero_add]
    have hexp_pow : ((Real.exp Δ : ℝ) : ℂ) ^ (s + 1) = Complex.exp ((s + 1) * (Δ : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), mul_comm]
    rw [hexp_pow]
    unfold mellinLogSmoothLinear
    field_simp [ha_ne, hΔC]
    ring
  rw [hval1, hval2]
  ring

theorem norm_mellinQuad_crit (t : ℝ) :
    ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖ =
      1 / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) := by
  unfold mellinQuad
  rw [norm_div, norm_one, norm_mul]
  have h1 : ‖((1 / 2 : ℂ) + (t : ℂ) * I) + 1‖ = Real.sqrt (t ^ 2 + 9 / 4) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1; simp; ring
  have h2 : ‖((1 / 2 : ℂ) + (t : ℂ) * I) + 2‖ = Real.sqrt (t ^ 2 + 25 / 4) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1; simp; ring
  rw [h1, h2, ← Real.sqrt_mul (by positivity)]

def betaLogMellinBound (L : ℝ) (J : ℕ) : ℝ :=
  if J ≤ 4 then
    1 - (1 - harmonicSum J / (2 * L)) *
      (∑ j ∈ Finset.Icc 1 J, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) / L
  else
    1 + harmonicSum J / L

private theorem quadRatio_bounds {j : ℕ} (hj1 : 1 ≤ j) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let z : ℂ := ((s + 1) * (s + 2)) / ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ)))
    ‖z‖ ≤ 1 ∧
    (j ≤ 4 →
      (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5)) ≤ z.re ∧
      ‖z‖ ^ 2 ≤ z.re) := by
  intro s z
  set a : ℝ := 3 / 2
  set b : ℝ := 5 / 2
  set c : ℝ := (j : ℝ) + 3 / 2
  set d : ℝ := (j : ℝ) + 5 / 2
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hnum_eq : (s + 1) * (s + 2) = (((a * b - t ^ 2 : ℝ) : ℂ) + (((a + b) * t : ℝ) : ℂ) * I) := by
    dsimp [s, a, b]; apply Complex.ext <;> simp [sq] <;> ring
  have hden_eq : (s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ)) =
      (((c * d - t ^ 2 : ℝ) : ℂ) + (((c + d) * t : ℝ) : ℂ) * I) := by
    dsimp [s, c, d]; apply Complex.ext <;> simp [sq] <;> ring
  have hden_ns : Complex.normSq ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ))) =
      (c ^ 2 + t ^ 2) * (d ^ 2 + t ^ 2) := by
    rw [hden_eq, Complex.normSq_apply]; simp [sq]; ring
  have hnum_ns : Complex.normSq ((s + 1) * (s + 2)) = (a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2) := by
    rw [hnum_eq, Complex.normSq_apply]; simp [sq]; ring
  have hD_pos : 0 < (c ^ 2 + t ^ 2) * (d ^ 2 + t ^ 2) := by positivity
  have hnorm_sq : ‖z‖ ^ 2 = ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) / ((c ^ 2 + t ^ 2) * (d ^ 2 + t ^ 2)) := by
    dsimp [z]
    rw [Complex.sq_norm, map_div₀, hnum_ns, hden_ns]
  have hre : z.re =
      (t ^ 4 + ((a + b) * (c + d) - a * b - c * d) * t ^ 2 + a * b * c * d) /
        ((c ^ 2 + t ^ 2) * (d ^ 2 + t ^ 2)) := by
    dsimp [z]
    rw [Complex.div_re, hden_ns, hnum_eq, hden_eq]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    ring
  refine ⟨?_, fun hj4 => ⟨?_, ?_⟩⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, hnorm_sq, div_le_one hD_pos]
    have ha : a ^ 2 + t ^ 2 ≤ c ^ 2 + t ^ 2 := by dsimp [a, c]; nlinarith
    have hb : b ^ 2 + t ^ 2 ≤ d ^ 2 + t ^ 2 := by dsimp [b, d]; nlinarith
    exact mul_le_mul ha hb (by positivity) (by positivity)
  · rw [hre]
    have hcd4 : (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) = 4 * c * d := by dsimp [c, d]; ring
    rw [hcd4, div_le_div_iff₀ (by positivity) hD_pos]
    dsimp [a, b, c, d]
    interval_cases j <;> norm_num <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  · rw [hnorm_sq, hre]
    apply div_le_div_of_nonneg_right _ hD_pos.le
    dsimp [a, b, c, d]
    interval_cases j <;> norm_num <;> nlinarith [sq_nonneg t]

theorem norm_mellinQuadMajorant_crit_le (J : ℕ) {L : ℝ} (hL : 0 < L)
    (hHL : harmonicSum J < L) (t : ℝ) :
    ‖mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      betaLogMellinBound L J / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp [s]; norm_num)
  have hs2 : s + 2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp [s]; norm_num)
  let Z : ℂ := (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc 1 J,
    (1 / (j : ℂ)) * (((s + 1) * (s + 2)) / ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ))))
  have hfac : mellinQuadMajorant J L s = mellinQuad s * (1 - Z) := by
    unfold mellinQuadMajorant mellinQuad
    dsimp [Z]
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (1 / ((s + 1) * (s + 2))) (1 / (L : ℂ)), mul_assoc]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hs1, hs2]
  rw [hfac, norm_mul, norm_mellinQuad_crit, mul_comm, ← div_eq_mul_one_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hZ_norm : ‖Z‖ ≤ harmonicSum J / L := by
    dsimp [Z]
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hL.le]
    calc (1 / L) * ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
            (((s + 1) * (s + 2)) / ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ))))‖
        ≤ (1 / L) * ∑ j ∈ Finset.Icc 1 J, ‖(1 / (j : ℂ)) *
            (((s + 1) * (s + 2)) / ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ))))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / L) * harmonicSum J := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          unfold harmonicSum
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
          have hb := (quadRatio_bounds (Finset.mem_Icc.mp hj).1 t).1
          calc (1 / (j : ℝ)) * ‖_‖ ≤ (1 / (j : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = 1 / (j : ℝ) := mul_one _
      _ = harmonicSum J / L := by ring
  unfold betaLogMellinBound
  split_ifs with hJ4
  · set τ : ℝ := harmonicSum J / L
    set ρ : ℝ := (∑ j ∈ Finset.Icc 1 J,
      (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) / L
    have hτ_nn : 0 ≤ τ := div_nonneg (harmonicSum_nonneg J) hL.le
    have hτ_lt : τ < 1 := (div_lt_one hL).mpr hHL
    have hZ_re_ge : ρ ≤ Z.re := by
      dsimp [Z, ρ]
      rw [show (1 / (L : ℂ)) = (((1 / L : ℝ) : ℂ)) by push_cast; rfl, Complex.re_ofReal_mul,
        one_div, ← div_eq_inv_mul]
      apply div_le_div_of_nonneg_right _ hL.le
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjle4 : j ≤ 4 := (Finset.mem_Icc.mp hj).2.trans hJ4
      have hre_j := ((quadRatio_bounds hj1 t).2 hjle4).1
      rw [show (1 / (j : ℂ)) = (((1 / (j : ℝ) : ℝ) : ℂ)) by push_cast; rfl, Complex.re_ofReal_mul]
      calc (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))
          = (1 / (j : ℝ)) * ((15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5))) := by
              rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        _ ≤ (1 / (j : ℝ)) * _ := mul_le_mul_of_nonneg_left hre_j (by positivity)

    have hZ_sq : ‖Z‖ ^ 2 ≤ τ * Z.re := by
      let zf : ℕ → ℂ := fun j =>
        ((s + 1) * (s + 2)) / ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ)))
      have htri : ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖ ≤
          ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * ‖zf j‖ := by
        calc ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖
            ≤ ∑ j ∈ Finset.Icc 1 J, ‖(1 / (j : ℂ)) * zf j‖ := norm_sum_le _ _
          _ = ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * ‖zf j‖ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 J)
        (fun j => Real.sqrt (1 / (j : ℝ))) (fun j => Real.sqrt (1 / (j : ℝ)) * ‖zf j‖)
      have hlhs_cs : ∑ j ∈ Finset.Icc 1 J, Real.sqrt (1 / (j : ℝ)) * (Real.sqrt (1 / (j : ℝ)) * ‖zf j‖) =
          ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * ‖zf j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
      have hrhs1 : ∑ j ∈ Finset.Icc 1 J, Real.sqrt (1 / (j : ℝ)) ^ 2 = harmonicSum J := by
        unfold harmonicSum
        refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (by positivity)
      have hrhs2 : ∑ j ∈ Finset.Icc 1 J, (Real.sqrt (1 / (j : ℝ)) * ‖zf j‖) ^ 2 ≤
          (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re := by
        rw [Complex.re_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjle4 : j ≤ 4 := (Finset.mem_Icc.mp hj).2.trans hJ4
        rw [mul_pow, Real.sq_sqrt (by positivity),
          show (1 / (j : ℂ)) = (((1 / (j : ℝ) : ℝ) : ℂ)) by push_cast; rfl, Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left (((quadRatio_bounds hj1 t).2 hjle4).2) (by positivity)
      rw [hlhs_cs, hrhs1] at hcs
      have hsum_sq : ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖ ^ 2 ≤
          harmonicSum J * (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re := by
        calc ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖ ^ 2
            ≤ (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * ‖zf j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ harmonicSum J * ∑ j ∈ Finset.Icc 1 J, (Real.sqrt (1 / (j : ℝ)) * ‖zf j‖) ^ 2 := hcs
          _ ≤ harmonicSum J * (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re :=
              mul_le_mul_of_nonneg_left hrhs2 (harmonicSum_nonneg J)
      have hZ_norm_eq : ‖Z‖ = (1 / L) * ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖ := by
        dsimp [Z, zf]
        rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hL.le]
      have hZ_re_eq : Z.re = (1 / L) * (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re := by
        dsimp [Z, zf]
        rw [show (1 / (L : ℂ)) = (((1 / L : ℝ) : ℂ)) by push_cast; rfl, Complex.re_ofReal_mul]
      rw [hZ_norm_eq, hZ_re_eq, mul_pow]
      dsimp [τ]
      have hinv : (1 / L) ^ 2 = (1 / L) * (1 / L) := sq _
      rw [hinv]
      calc (1 / L) * (1 / L) * ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖ ^ 2
          ≤ (1 / L) * (1 / L) * (harmonicSum J * (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re) :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = (harmonicSum J / L) * ((1 / L) * (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re) := by ring
    have hZ_re_le : Z.re ≤ τ := (Complex.re_le_norm Z).trans hZ_norm
    have hZ_re_nn : 0 ≤ Z.re := le_trans (by dsimp [ρ]; positivity) hZ_re_ge
    have hrhs_nn : 0 ≤ 1 - (1 - τ / 2) * Z.re := by nlinarith
    have hsq_1mZ : ‖(1 : ℂ) - Z‖ ^ 2 = 1 - 2 * Z.re + ‖Z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp; ring
    have hle_Z : ‖(1 : ℂ) - Z‖ ≤ 1 - (1 - τ / 2) * Z.re := by
      rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, hsq_1mZ]
      nlinarith [sq_nonneg ((1 - τ / 2) * Z.re)]
    have hmono : 1 - (1 - τ / 2) * Z.re ≤ 1 - (1 - τ / 2) * ρ := by nlinarith
    have hgoal_eq :
        1 - (1 - harmonicSum J / (2 * L)) *
          (∑ j ∈ Finset.Icc 1 J, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) / L =
        1 - (1 - τ / 2) * ρ := by
      dsimp [τ, ρ]; ring
    rw [hgoal_eq]
    exact hle_Z.trans hmono
  · calc ‖(1 : ℂ) - Z‖ ≤ ‖(1 : ℂ)‖ + ‖Z‖ := norm_sub_le _ _
      _ ≤ 1 + harmonicSum J / L := by rw [norm_one]; linarith

theorem norm_mellinLogSmoothLinear_crit_bounds {Δ : ℝ} (hΔ : 0 < Δ) (t : ℝ) :
    ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (3 * Δ / 2) * (2 / 3) ∧
    (t ≠ 0 →
      ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (3 * Δ / 2) / |t| ∧
      ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (3 * Δ / 2) * (2 / (Δ * t ^ 2))) := by
  set a : ℂ := ((1 / 2 : ℂ) + (t : ℂ) * I) + 1
  have ha_re : a.re = 3 / 2 := by dsimp [a]; simp; norm_num
  have ha_im : a.im = t := by dsimp [a]; simp
  have ha_ne : a ≠ 0 := Complex.ne_zero_of_re_pos (by rw [ha_re]; norm_num)
  have ha_ge_32 : (3 / 2 : ℝ) ≤ ‖a‖ := by
    rw [← ha_re]; exact Complex.re_le_norm a
  have ha_ge_t : |t| ≤ ‖a‖ := by
    rw [← ha_im]; exact Complex.abs_im_le_norm a
  have havg_bound : ‖(Complex.exp (a * (Δ : ℂ)) - 1) / ((Δ : ℂ) * a)‖ ≤ Real.exp (3 * Δ / 2) := by
    have hftc : (Complex.exp (a * (Δ : ℂ)) - 1) / a = ∫ u in (0 : ℝ)..Δ, Complex.exp (a * (u : ℂ)) := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) Δ,
          HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)) / a) (Complex.exp (a * (u : ℂ))) u := by
        intro u _
        have hlin : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul a
        refine ((hlin.cexp).div_const a).congr_deriv ?_
        field_simp [ha_ne]
      have hcont : ContinuousOn (fun u : ℝ => Complex.exp (a * (u : ℂ))) (Set.uIcc 0 Δ) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
      simp [sub_div]
    have hrew : (Complex.exp (a * (Δ : ℂ)) - 1) / ((Δ : ℂ) * a) =
        ((Complex.exp (a * (Δ : ℂ)) - 1) / a) / (Δ : ℂ) := by ring
    rw [hrew, hftc, norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le, div_le_iff₀ hΔ]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Δ)
      (f := fun u : ℝ => Complex.exp (a * (u : ℂ))) (C := Real.exp (3 * Δ / 2)) fun u hu => by
        rw [Set.uIoc_of_le hΔ.le] at hu
        rw [Complex.norm_exp]
        have hre : (a * (u : ℂ)).re = (3 / 2) * u := by simp [ha_re]
        rw [hre]
        exact Real.exp_le_exp.mpr (by nlinarith [hu.2])
    rwa [abs_of_nonneg (by linarith : 0 ≤ Δ - 0), sub_zero] at hle_int
  have hsplit : mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      ((Complex.exp (a * (Δ : ℂ)) - 1) / ((Δ : ℂ) * a)) / a := by
    unfold mellinLogSmoothLinear
    change (Complex.exp (a * (Δ : ℂ)) - 1) / ((Δ : ℂ) * a ^ 2) = _
    rw [div_div]
    congr 1; ring
  have h1 : ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (3 * Δ / 2) / ‖a‖ := by
    rw [hsplit, norm_div]
    exact div_le_div_of_nonneg_right havg_bound (norm_nonneg _)
  refine ⟨?_, fun ht => ⟨?_, ?_⟩⟩
  · calc ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
        ≤ Real.exp (3 * Δ / 2) / ‖a‖ := h1
      _ ≤ Real.exp (3 * Δ / 2) / (3 / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) ha_ge_32
      _ = Real.exp (3 * Δ / 2) * (2 / 3) := by ring
  · exact h1.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr ht) ha_ge_t)
  · unfold mellinLogSmoothLinear
    change ‖(Complex.exp (a * (Δ : ℂ)) - 1) / ((Δ : ℂ) * a ^ 2)‖ ≤ _
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ.le, norm_pow]
    have hnum : ‖Complex.exp (a * (Δ : ℂ)) - 1‖ ≤ 2 * Real.exp (3 * Δ / 2) := by
      have hnorm_e : ‖Complex.exp (a * (Δ : ℂ))‖ = Real.exp (3 * Δ / 2) := by
        rw [Complex.norm_exp]; congr 1; simp [ha_re]; ring
      have hge1 : (1 : ℝ) ≤ Real.exp (3 * Δ / 2) := Real.one_le_exp (by positivity)
      calc ‖Complex.exp (a * (Δ : ℂ)) - 1‖
          ≤ ‖Complex.exp (a * (Δ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = Real.exp (3 * Δ / 2) + 1 := by rw [hnorm_e, norm_one]
        _ ≤ 2 * Real.exp (3 * Δ / 2) := by linarith
    have hden : Δ * t ^ 2 ≤ Δ * ‖a‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hΔ.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg t) ha_ge_t 2
    calc ‖Complex.exp (a * (Δ : ℂ)) - 1‖ / (Δ * ‖a‖ ^ 2)
        ≤ (2 * Real.exp (3 * Δ / 2)) / (Δ * t ^ 2) :=
          div_le_div₀ (by positivity) hnum (mul_pos hΔ (sq_pos_of_ne_zero ht)) hden
      _ = Real.exp (3 * Δ / 2) * (2 / (Δ * t ^ 2)) := by ring

private lemma integrable_one_div_c_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => 1 / (c ^ 2 + t ^ 2)) := by
  have h1 := integrable_inv_one_add_sq
  have hsc := h1.comp_div hc.ne'
  have heq : (fun t : ℝ => 1 / (c ^ 2 + t ^ 2)) =
      fun t : ℝ => (1 / c ^ 2) * (1 + (t / c) ^ 2)⁻¹ := by
    ext t
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hc.ne', hc2]
  rw [heq]
  exact hsc.const_mul (1 / c ^ 2)

theorem verticalIntegrable_mellinCesaro_half :
    Integrable (fun t : ℝ => mellinCesaro ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hden : Continuous (fun t : ℝ =>
      ((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1)) :=
    hline.mul (hline.add continuous_const)
  have hcont : Continuous (fun t : ℝ => mellinCesaro ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    have hrew : (fun t : ℝ => mellinCesaro ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => (((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1))⁻¹ := by
      ext t; unfold mellinCesaro; rw [one_div]
    rw [hrew]
    exact hden.inv₀ fun t => mul_ne_zero
      (Complex.ne_zero_of_re_pos (by simp))
      (Complex.ne_zero_of_re_pos (by simp; norm_num))
  refine (integrable_one_div_c_add_sq (show (0 : ℝ) < 1 / 2 by norm_num)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  unfold mellinCesaro
  rw [norm_div, norm_one, norm_mul]
  have h1 : Real.sqrt ((1 / 2) ^ 2 + t ^ 2) ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]; apply le_of_eq; congr 1; simp; ring
  have h2 : Real.sqrt ((1 / 2) ^ 2 + t ^ 2) ≤ ‖((1 / 2 : ℂ) + (t : ℂ) * I) + 1‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    apply Real.sqrt_le_sqrt; simp; nlinarith
  have hprod : (1 / 2 : ℝ) ^ 2 + t ^ 2 ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ * ‖((1 / 2 : ℂ) + (t : ℂ) * I) + 1‖ := by
    calc (1 / 2 : ℝ) ^ 2 + t ^ 2
        = Real.sqrt ((1 / 2) ^ 2 + t ^ 2) * Real.sqrt ((1 / 2) ^ 2 + t ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ _ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) hprod

theorem verticalIntegrable_mellinQuad_half :
    Integrable (fun t : ℝ => mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hden : Continuous (fun t : ℝ =>
      (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 2)) :=
    (hline.add continuous_const).mul (hline.add continuous_const)
  have hcont : Continuous (fun t : ℝ => mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    have hrew : (fun t : ℝ => mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => ((((1 / 2 : ℂ) + (t : ℂ) * I) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 2))⁻¹ := by
      ext t; unfold mellinQuad; rw [one_div]
    rw [hrew]
    exact hden.inv₀ fun t => mul_ne_zero
      (Complex.ne_zero_of_re_pos (by simp; norm_num))
      (Complex.ne_zero_of_re_pos (by simp; norm_num))
  refine (integrable_one_div_c_add_sq (show (0 : ℝ) < 3 / 2 by norm_num)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mellinQuad_crit]
  apply one_div_le_one_div_of_le (by positivity)
  rw [Real.le_sqrt (by positivity) (by positivity)]
  nlinarith

theorem verticalIntegrable_mellinQuadMajorant_half (J : ℕ) {L : ℝ} (hL : 0 < L)
    (hHL : harmonicSum J < L) :
    Integrable (fun t : ℝ => mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun t : ℝ => mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    have hrew : (fun t : ℝ => mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ =>
          ((((1 / 2 : ℂ) + (t : ℂ) * I) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 2))⁻¹ -
            (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc 1 J,
              ((j : ℂ) * (((1 / 2 : ℂ) + (t : ℂ) * I) + ((j + 1 : ℕ) : ℂ)) *
                (((1 / 2 : ℂ) + (t : ℂ) * I) + ((j + 2 : ℕ) : ℂ)))⁻¹ := by
      ext t
      unfold mellinQuadMajorant mellinQuad
      congr 1
      · exact one_div _
      · congr 1
        exact Finset.sum_congr rfl fun j _ => one_div _
    rw [hrew]
    have hden0 : Continuous (fun t : ℝ =>
        (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 2)) :=
      (hline.add continuous_const).mul (hline.add continuous_const)
    refine (hden0.inv₀ fun t => mul_ne_zero
        (Complex.ne_zero_of_re_pos (by simp; norm_num))
        (Complex.ne_zero_of_re_pos (by simp; norm_num))).sub
      (continuous_const.mul (continuous_finset_sum' _ fun j hj => ?_))
    have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    have hden_j : Continuous (fun t : ℝ =>
        (j : ℂ) * (((1 / 2 : ℂ) + (t : ℂ) * I) + ((j + 1 : ℕ) : ℂ)) *
          (((1 / 2 : ℂ) + (t : ℂ) * I) + ((j + 2 : ℕ) : ℂ))) :=
      (continuous_const.mul (hline.add continuous_const)).mul (hline.add continuous_const)
    exact hden_j.inv₀ fun t => mul_ne_zero (mul_ne_zero hj_ne
      (Complex.ne_zero_of_re_pos (by simp; linarith)))
      (Complex.ne_zero_of_re_pos (by simp; linarith))
  have hdom : Integrable (fun t : ℝ =>
      |betaLogMellinBound L J| * (1 / ((3 / 2 : ℝ) ^ 2 + t ^ 2))) :=
    (integrable_one_div_c_add_sq (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  calc ‖mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I)‖
      ≤ betaLogMellinBound L J / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) :=
        norm_mellinQuadMajorant_crit_le J hL hHL t
    _ ≤ |betaLogMellinBound L J| / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) :=
        div_le_div_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
    _ = |betaLogMellinBound L J| * (1 / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4))) := by ring
    _ ≤ |betaLogMellinBound L J| * (1 / ((3 / 2 : ℝ) ^ 2 + t ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply one_div_le_one_div_of_le (by positivity)
        rw [Real.le_sqrt (by positivity) (by positivity)]
        nlinarith

theorem verticalIntegrable_mellinLogSmoothLinear_half {Δ : ℝ} (hΔ : 0 < Δ) :
    Integrable (fun t : ℝ => mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hcont : Continuous (fun t : ℝ => mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    unfold mellinLogSmoothLinear
    have hlin : Continuous (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * I) + 1) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
    refine ((Complex.continuous_exp.comp (hlin.mul continuous_const)).sub continuous_const).div
      (continuous_const.mul (hlin.pow 2)) fun t => mul_ne_zero (Complex.ofReal_ne_zero.mpr hΔ.ne')
        (pow_ne_zero 2 (Complex.ne_zero_of_re_pos (by simp; norm_num)))
  let C : ℝ := Real.exp (3 * Δ / 2) * (4 / Δ + 4 / 3)
  have hdom : Integrable (fun t : ℝ => C * (1 / (1 ^ 2 + t ^ 2))) :=
    (integrable_one_div_c_add_sq zero_lt_one).const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hb := norm_mellinLogSmoothLinear_crit_bounds hΔ t
  by_cases ht : |t| ≤ 1
  · have ht2 : 1 ^ 2 + t ^ 2 ≤ 2 := by
      have : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      linarith
    have h12 : (1 / 2 : ℝ) ≤ 1 / (1 ^ 2 + t ^ 2) :=
      one_div_le_one_div_of_le (by positivity) ht2
    have hC : Real.exp (3 * Δ / 2) * (2 / 3) ≤ C * (1 / 2) := by
      dsimp [C]
      have hpos : 0 < Real.exp (3 * Δ / 2) := Real.exp_pos _
      have h4Δ : 0 < 4 / Δ := by positivity
      nlinarith
    exact hb.1.trans (hC.trans (mul_le_mul_of_nonneg_left h12 (by dsimp [C]; positivity)))
  · push Not at ht
    have ht0 : t ≠ 0 := fun h => by rw [h, abs_zero] at ht; linarith
    have ht2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    have hden : 1 ^ 2 + t ^ 2 ≤ 2 * t ^ 2 := by linarith
    have hC : Real.exp (3 * Δ / 2) * (4 / Δ) ≤ C := by
      dsimp [C]
      have hpos : 0 < Real.exp (3 * Δ / 2) := Real.exp_pos _
      nlinarith
    calc ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
        ≤ Real.exp (3 * Δ / 2) * (2 / (Δ * t ^ 2)) := (hb.2 ht0).2
      _ = (Real.exp (3 * Δ / 2) * (4 / Δ)) * (1 / (2 * t ^ 2)) := by ring
      _ ≤ (Real.exp (3 * Δ / 2) * (4 / Δ)) * (1 / (1 ^ 2 + t ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact one_div_le_one_div_of_le (by positivity) hden
      _ ≤ C * (1 / (1 ^ 2 + t ^ 2)) :=
          mul_le_mul_of_nonneg_right hC (by positivity)

private lemma div_cpow_neg_triple {q r s : ℕ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    {N : ℝ} (hN : 0 < N) (z : ℂ) :
    ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-z) =
      (q : ℂ) ^ (-z) * (r : ℂ) ^ (-z) * (s : ℂ) ^ (-z) * (N : ℂ) ^ z := by
  have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hqrs_pos : (0 : ℝ) < ((q * r * s : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hq hr) hs
  have hdiv : (((q * r * s : ℕ) : ℝ) : ℂ) =
      ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) * (N : ℂ) := by
    push_cast; field_simp [hN.ne']
  have hmulN := Complex.mul_cpow_ofReal_nonneg (div_nonneg hqrs_pos.le hN.le) hN.le (-z)
  rw [← hdiv] at hmulN
  have hNz : (N : ℂ) ^ (-z) * (N : ℂ) ^ z = 1 := by
    rw [cpow_neg, inv_mul_cancel₀]
    rw [Ne, cpow_eq_zero_iff, not_and_or, ofReal_eq_zero]
    exact Or.inl hN.ne'
  have hmul1 := Complex.mul_cpow_ofReal_nonneg hqR hrR (-z)
  have hmul2 := Complex.mul_cpow_ofReal_nonneg (mul_nonneg hqR hrR) hsR (-z)
  have hqrs_cast : (((q * r * s : ℕ) : ℝ) : ℂ) = (((q : ℝ) * (r : ℝ)) * (s : ℝ) : ℝ) := by
    push_cast; ring
  have hsplit : (((q * r * s : ℕ) : ℝ) : ℂ) ^ (-z) =
      (q : ℂ) ^ (-z) * (r : ℂ) ^ (-z) * (s : ℂ) ^ (-z) := by
    rw [hqrs_cast, Complex.ofReal_mul, hmul2, Complex.ofReal_mul, hmul1]
    simp only [Complex.ofReal_natCast]
  calc ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-z)
      = ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-z) * ((N : ℂ) ^ (-z) * (N : ℂ) ^ z) := by
          rw [hNz, mul_one]
    _ = (((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-z) * (N : ℂ) ^ (-z)) * (N : ℂ) ^ z := by ring
    _ = (((q * r * s : ℕ) : ℝ) : ℂ) ^ (-z) * (N : ℂ) ^ z := by rw [← hmulN]
    _ = (q : ℂ) ^ (-z) * (r : ℂ) ^ (-z) * (s : ℂ) ^ (-z) * (N : ℂ) ^ z := by rw [hsplit]

theorem trilinear_mellin_factorization_crit
    {K : ℝ → ℂ}
    (hK_cont : ∀ u : ℝ, 0 < u → ContinuousAt K u)
    (hK_conv : MellinConvergent K (1 / 2 : ℂ))
    (hK_vint : Integrable (fun t : ℝ => mellin K ((1 / 2 : ℂ) + (t : ℂ) * I)))
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (Q R S : Finset ℕ)
    (hQ : ∀ q ∈ Q, 0 < q) (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (wQ wR wS : ℕ → ℂ) {N : ℝ} (hN : 0 < N) :
    ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        wQ q * wR r * wS s * χ (q * r * s) * K (((q * r * s : ℕ) : ℝ) / N) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          mellin K ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  let sLine : ℝ → ℂ := fun t => (1 / 2 : ℂ) + (t : ℂ) * I
  have hvint_re : Integrable (fun t : ℝ => mellin K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    simpa using hK_vint
  have hterm_int : ∀ (q r s : ℕ), 0 < q → 0 < r → 0 < s →
      Integrable (fun t : ℝ =>
        (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
        (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
        (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
        mellin K (sLine t) * (N : ℂ) ^ (sLine t)) := by
    intro q r s hq hr hs
    have hqrs : 0 < q * r * s := Nat.mul_pos (Nat.mul_pos hq hr) hs
    have hu_pos : 0 < ((q * r * s : ℕ) : ℝ) / N := div_pos (Nat.cast_pos.mpr hqrs) hN
    let C : ℝ := ‖wQ q * wR r * wS s * χ (q * r * s)‖ * ((((q * r * s : ℕ) : ℝ) / N) ^ (-(1 / 2 : ℝ)))
    have hcont : AEStronglyMeasurable (fun t : ℝ =>
        (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
        (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
        (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
        mellin K (sLine t) * (N : ℂ) ^ (sLine t)) volume := by
      have hc1 : Continuous (fun t : ℝ => (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
          (wR r * χ r * (r : ℂ) ^ (-sLine t)) * (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
          (N : ℂ) ^ (sLine t)) := by
        have hsC : Continuous sLine := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hqC : Continuous (fun t : ℝ => (q : ℂ) ^ (-sLine t)) :=
          hsC.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hq.ne'))
        have hrC : Continuous (fun t : ℝ => (r : ℂ) ^ (-sLine t)) :=
          hsC.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hr.ne'))
        have hsCp : Continuous (fun t : ℝ => (s : ℂ) ^ (-sLine t)) :=
          hsC.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hs.ne'))
        have hNC : Continuous (fun t : ℝ => (N : ℂ) ^ (sLine t)) :=
          hsC.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hN.ne'))
        exact (((continuous_const.mul hqC).mul (continuous_const.mul hrC)).mul
          (continuous_const.mul hsCp)).mul hNC
      have heq : (fun t : ℝ =>
          (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
          (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
          (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
          mellin K (sLine t) * (N : ℂ) ^ (sLine t)) =
        fun t : ℝ =>
          ((wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
           (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
           (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
           (N : ℂ) ^ (sLine t)) * mellin K (sLine t) := by ext t; ring
      rw [heq]
      exact hc1.aestronglyMeasurable.mul hK_vint.aestronglyMeasurable
    refine (hK_vint.norm.const_mul C).mono' hcont (Eventually.of_forall fun t => ?_)
    have hrew :
        (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
        (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
        (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
        mellin K (sLine t) * (N : ℂ) ^ (sLine t) =
      (wQ q * wR r * wS s * χ (q * r * s)) *
        ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-sLine t) * mellin K (sLine t) := by
      rw [div_cpow_neg_triple hq hr hs hN (sLine t), map_mul, map_mul]
      ring
    rw [hrew, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : (-sLine t).re = -(1 / 2 : ℝ) := by simp [sLine]
    rw [hre]
  have hterm_eq : ∀ q ∈ Q, ∀ r ∈ R, ∀ s ∈ S,
      wQ q * wR r * wS s * χ (q * r * s) * K (((q * r * s : ℕ) : ℝ) / N) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ,
            (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
            (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
            (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
            mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
    intro q hqM r hrM s hsM
    have hq := hQ q hqM; have hr := hR r hrM; have hs := hS s hsM
    have hqrs : 0 < q * r * s := Nat.mul_pos (Nat.mul_pos hq hr) hs
    have hu_pos : 0 < ((q * r * s : ℕ) : ℝ) / N := div_pos (Nat.cast_pos.mpr hqrs) hN
    have hinv := mellinInv_mellin_eq (1 / 2 : ℝ) K hu_pos (by simpa using hK_conv) hvint_re
      (hK_cont _ hu_pos)
    rw [← hinv, mellinInv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpull :
        wQ q * wR r * wS s * χ (q * r * s) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ, ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) •
              mellin K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        (1 / (2 * (Real.pi : ℂ))) *
          ((wQ q * wR r * wS s * χ (q * r * s)) *
            ∫ t : ℝ, ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-sLine t) * mellin K (sLine t)) := by
      simp only [smul_eq_mul, sLine]; push_cast; ring
    rw [hpull, ← integral_const_mul]
    apply congrArg ((1 / (2 * (Real.pi : ℂ))) * ·)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [div_cpow_neg_triple hq hr hs hN (sLine t), map_mul, map_mul]
    ring
  calc ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
          wQ q * wR r * wS s * χ (q * r * s) * K (((q * r * s : ℕ) : ℝ) / N)
      = ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ,
              (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
              (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
              (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
              mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
          refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr =>
            Finset.sum_congr rfl fun s hs => hterm_eq q hq r hr s hs
    _ = (1 / (2 * (Real.pi : ℂ))) *
          ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
            ∫ t : ℝ,
              (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
              (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
              (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
              mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
          simp_rw [← Finset.mul_sum]
    _ = (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
            (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
            (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
            (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
            mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
          congr 1
          rw [integral_finset_sum' Q fun q hq =>
            integrable_finset_sum' R fun r hr =>
              integrable_finset_sum' S fun s hs => hterm_int q r s (hQ q hq) (hR r hr) (hS s hs)]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [integral_finset_sum' R fun r hr =>
            integrable_finset_sum' S fun s hs => hterm_int q r s (hQ q hq) (hR r hr) (hS s hs)]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [integral_finset_sum' S fun s hs => hterm_int q r s (hQ q hq) (hR r hr) (hS s hs)]
    _ = (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ,
            (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
            (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-sLine t)) *
            (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-sLine t)) *
            mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          have h1 : ∀ q r : ℕ,
              ∑ s ∈ S,
                (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
                (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
                (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
                mellin K (sLine t) * (N : ℂ) ^ (sLine t) =
              (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
              (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
              (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-sLine t)) *
              mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
            intro q r
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          have h2 : ∀ q : ℕ,
              ∑ r ∈ R,
                (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
                (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
                (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-sLine t)) *
                mellin K (sLine t) * (N : ℂ) ^ (sLine t) =
              (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
              (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-sLine t)) *
              (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-sLine t)) *
              mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
            intro q
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          simp_rw [h1, h2]
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]

theorem trilinear_mellin_factorization_cesaro
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (Q R S : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (wQ wR wS : ℕ → ℂ) {N : ℝ} (hN : 0 < N) :
    ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        wQ q * wR r * wS s * χ (q * r * s) * cesaroKernelC (((q * r * s : ℕ) : ℝ) / N) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          mellinCesaro ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hm : ∀ t : ℝ, mellin cesaroKernelC ((1 / 2 : ℂ) + (t : ℂ) * I) =
      mellinCesaro ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    (hasMellin_cesaroKernelC (by simp)).2
  have hv : Integrable (fun t : ℝ => mellin cesaroKernelC ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    simp_rw [hm]; exact verticalIntegrable_mellinCesaro_half
  simpa only [hm] using trilinear_mellin_factorization_crit
    (fun _ hu => continuousAt_cesaroKernelC hu)
    (hasMellin_cesaroKernelC (by norm_num)).1 hv χ Q R S hQ hR hS wQ wR wS hN

theorem trilinear_mellin_factorization_quad
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (Q R S : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (wQ wR wS : ℕ → ℂ) {N : ℝ} (hN : 0 < N) :
    ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        wQ q * wR r * wS s * χ (q * r * s) * quadKernelC (((q * r * s : ℕ) : ℝ) / N) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hm : ∀ t : ℝ, mellin quadKernelC ((1 / 2 : ℂ) + (t : ℂ) * I) =
      mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    (hasMellin_quadKernelC (by simp; norm_num)).2
  have hv : Integrable (fun t : ℝ => mellin quadKernelC ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    simp_rw [hm]; exact verticalIntegrable_mellinQuad_half
  simpa only [hm] using trilinear_mellin_factorization_crit
    (fun _ hu => continuousAt_quadKernelC hu)
    (hasMellin_quadKernelC (by norm_num)).1 hv χ Q R S hQ hR hS wQ wR wS hN

theorem trilinear_mellin_factorization_quadMajorant
    (J : ℕ) {L : ℝ} (hL : 0 < L) (hHL : harmonicSum J < L)
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (Q R S : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (wQ wR wS : ℕ → ℂ) {N : ℝ} (hN : 0 < N) :
    ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        wQ q * wR r * wS s * χ (q * r * s) * quadMajorantKernelC J L (((q * r * s : ℕ) : ℝ) / N) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hm : ∀ t : ℝ, mellin (quadMajorantKernelC J L) ((1 / 2 : ℂ) + (t : ℂ) * I) =
      mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    (hasMellin_quadMajorantKernelC J L (by simp; norm_num)).2
  have hv : Integrable (fun t : ℝ => mellin (quadMajorantKernelC J L) ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    simp_rw [hm]; exact verticalIntegrable_mellinQuadMajorant_half J hL hHL
  simpa only [hm] using trilinear_mellin_factorization_crit
    (fun _ hu => continuousAt_quadMajorantKernelC J L hu)
    (hasMellin_quadMajorantKernelC J L (by norm_num)).1 hv χ Q R S hQ hR hS wQ wR wS hN

theorem trilinear_mellin_factorization_linear
    {Δ : ℝ} (hΔ : 0 < Δ)
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (Q R S : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (wQ wR wS : ℕ → ℂ) {N : ℝ} (hN : 0 < N) :
    ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        wQ q * wR r * wS s * χ (q * r * s) * logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / N) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hm : ∀ t : ℝ, mellin (logSmoothLinearKernelC Δ) ((1 / 2 : ℂ) + (t : ℂ) * I) =
      mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    (hasMellin_logSmoothLinearKernelC hΔ (by simp; norm_num)).2
  have hv : Integrable (fun t : ℝ => mellin (logSmoothLinearKernelC Δ) ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    simp_rw [hm]; exact verticalIntegrable_mellinLogSmoothLinear_half hΔ
  simpa only [hm] using trilinear_mellin_factorization_crit
    (fun _ hu => continuousAt_logSmoothLinearKernelC hΔ hu)
    (hasMellin_logSmoothLinearKernelC hΔ (by norm_num)).1 hv χ Q R S hQ hR hS wQ wR wS hN

private lemma log_four_add_le_log_add_four_div {t : ℝ} (ht : 0 < t) :
    Real.log (4 + t) ≤ Real.log t + 4 / t := by
  have h1 : 4 + t = t * (1 + 4 / t) := by field_simp [ht.ne']; ring
  rw [h1, Real.log_mul ht.ne' (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 4 / t by positivity)]

theorem integral_tail_log_div_sq_bounds {E : ℝ} (hE : 1 ≤ E) :
    (∫ t in Set.Ioi E, (1 : ℝ) / t ^ 2) = 1 / E ∧
    (∫ t in Set.Ioi E, Real.log (4 + t) / t ^ 2) ≤ (Real.log E + 1) / E + 2 / E ^ 2 ∧
    (∫ t in Set.Ioi E, Real.log (4 + t) ^ 2 / t ^ 2) ≤
      (Real.log E ^ 2 + 2 * Real.log E + 2) / E +
        (4 * Real.log E + 2) / E ^ 2 + (16 / 3) / E ^ 3 := by
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE

  have eval_tail : ∀ (F g : ℝ → ℝ),
      (∀ t ∈ Set.Ici E, HasDerivAt F (g t) t) →
      (∀ t ∈ Set.Ioi E, 0 ≤ g t) →
      ContinuousOn g (Set.Ici E) →
      Tendsto F atTop (𝓝 0) →
      IntegrableOn g (Set.Ioi E) volume ∧ ∫ t in Set.Ioi E, g t = -F E := by
    intro F g hF hgnn hgcont hlim
    have h1 := integral_Ioi_of_hasDerivAt_of_nonneg' hF hgnn hlim
    have hint : IntegrableOn g (Set.Ioi E) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hF hgnn hlim
    exact ⟨hint, by simpa using h1⟩

  have hk0 : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Ioi E) volume ∧
      (∫ t in Set.Ioi E, (1 : ℝ) / t ^ 2) = 1 / E := by
    have h := eval_tail (fun t => -(1 / t)) (fun t => 1 / t ^ 2)
      (fun t ht => by
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hE_pos ht).ne'
        simpa [one_div] using (hasDerivAt_inv ht0).fun_neg)
      (fun t _ => by positivity)
      (fun t ht => (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (lt_of_lt_of_le hE_pos ht).ne')).continuousWithinAt)
      (by
        have h : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 (-0 : ℝ)) := tendsto_inv_atTop_zero.neg
        rw [neg_zero] at h
        simpa only [one_div] using h)
    exact ⟨h.1, by simpa using h.2⟩

  have hlog_div : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog2_div : Tendsto (fun t : ℝ => Real.log t ^ 2 / t) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hinv1 : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 2) atTop (𝓝 0) := by
    have heq : (fun t : ℝ => (1 : ℝ) / t ^ 2) = fun t => ((1 : ℝ) / t) * ((1 : ℝ) / t) := by
      ext t; ring
    rw [heq]; simpa using hinv1.mul hinv1
  have hinv3 : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 3) atTop (𝓝 0) := by
    have heq : (fun t : ℝ => (1 : ℝ) / t ^ 3) = fun t => ((1 : ℝ) / t ^ 2) * ((1 : ℝ) / t) := by
      ext t; ring
    rw [heq]; simpa using hinv2.mul hinv1
  have hlog_div2 : Tendsto (fun t : ℝ => Real.log t / t ^ 2) atTop (𝓝 0) := by
    have heq : (fun t : ℝ => Real.log t / t ^ 2) = fun t => (Real.log t / t) * (1 / t) := by
      ext t; ring
    rw [heq]; simpa using hlog_div.mul hinv1

  have hk1_maj : IntegrableOn (fun t : ℝ => (Real.log t + 4 / t) / t ^ 2) (Set.Ioi E) volume ∧
      (∫ t in Set.Ioi E, (Real.log t + 4 / t) / t ^ 2) = (Real.log E + 1) / E + 2 / E ^ 2 := by
    let F1 : ℝ → ℝ := fun t => -((Real.log t + 1) / t + 2 / t ^ 2)
    have hF1 : ∀ t ∈ Set.Ici E, HasDerivAt F1 ((Real.log t + 4 / t) / t ^ 2) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hE_pos ht
      have ht0 : t ≠ 0 := ht_pos.ne'
      have hd1 := ((Real.hasDerivAt_log ht0).add_const 1).fun_div (hasDerivAt_id t) ht0
      have hd2 := (hasDerivAt_const t (2 : ℝ)).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)
      refine (hd1.add hd2).neg.congr_deriv ?_
      simp only [id_eq]; field_simp [ht0]; ring
    have hlim1 : Tendsto F1 atTop (𝓝 0) := by
      have heq : F1 = fun t => -(Real.log t / t + 1 / t + 2 * (1 / t ^ 2)) := by ext t; dsimp [F1]; ring
      rw [heq]
      simpa using ((hlog_div.add hinv1).add (hinv2.const_mul 2)).neg
    have h := eval_tail F1 (fun t => (Real.log t + 4 / t) / t ^ 2) hF1
      (fun t ht => by
        have ht1 : 1 ≤ t := hE.trans (le_of_lt ht)
        have : 0 ≤ Real.log t := Real.log_nonneg ht1
        positivity)
      (fun t ht => by
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hE_pos ht).ne'
        exact (((Real.continuousAt_log ht0).add (continuousAt_const.div continuousAt_id ht0)).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt)
      hlim1
    exact ⟨h.1, by simpa [F1] using h.2⟩

  have hk2_maj : IntegrableOn (fun t : ℝ => (Real.log t + 4 / t) ^ 2 / t ^ 2) (Set.Ioi E) volume ∧
      (∫ t in Set.Ioi E, (Real.log t + 4 / t) ^ 2 / t ^ 2) =
        (Real.log E ^ 2 + 2 * Real.log E + 2) / E +
          (4 * Real.log E + 2) / E ^ 2 + (16 / 3) / E ^ 3 := by
    let F2 : ℝ → ℝ := fun t =>
      -((Real.log t ^ 2 + 2 * Real.log t + 2) / t + (4 * Real.log t + 2) / t ^ 2 + (16 / 3) / t ^ 3)
    have hF2 : ∀ t ∈ Set.Ici E, HasDerivAt F2 ((Real.log t + 4 / t) ^ 2 / t ^ 2) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hE_pos ht
      have ht0 : t ≠ 0 := ht_pos.ne'
      have hdl := Real.hasDerivAt_log ht0
      have hd_a := (((hdl.pow 2).add (hdl.const_mul 2)).add_const 2).fun_div (hasDerivAt_id t) ht0
      have hd_b := ((hdl.const_mul 4).add_const 2).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)
      have hd_c := (hasDerivAt_const t (16 / 3 : ℝ)).fun_div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht0)
      refine ((hd_a.add hd_b).add hd_c).neg.congr_deriv ?_
      simp only [Pi.add_apply, Pi.pow_apply, id_eq]; field_simp [ht0]; ring
    have hlim2 : Tendsto F2 atTop (𝓝 0) := by
      have heq : F2 = fun t =>
          -(Real.log t ^ 2 / t + 2 * (Real.log t / t) + 2 * (1 / t) +
            4 * (Real.log t / t ^ 2) + 2 * (1 / t ^ 2) + (16 / 3) * (1 / t ^ 3)) := by
        ext t; dsimp [F2]; ring
      rw [heq]
      simpa using (((((hlog2_div.add (hlog_div.const_mul 2)).add (hinv1.const_mul 2)).add
        (hlog_div2.const_mul 4)).add (hinv2.const_mul 2)).add (hinv3.const_mul (16 / 3))).neg
    have h := eval_tail F2 (fun t => (Real.log t + 4 / t) ^ 2 / t ^ 2) hF2
      (fun t _ => by positivity)
      (fun t ht => by
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hE_pos ht).ne'
        exact ((((Real.continuousAt_log ht0).add (continuousAt_const.div continuousAt_id ht0)).pow 2).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt)
      hlim2
    exact ⟨h.1, by simpa [F2] using h.2⟩
  refine ⟨hk0.2, ?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.log (4 + t) / t ^ 2) (volume.restrict (Set.Ioi E)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht_pos : 0 < t := lt_trans hE_pos ht
      exact ((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
        (continuousAt_const.add continuousAt_id) |>.div
        (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
    have hint : IntegrableOn (fun t : ℝ => Real.log (4 + t) / t ^ 2) (Set.Ioi E) volume :=
      hk1_maj.1.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        have ht_pos : 0 < t := lt_trans hE_pos ht
        have hnn : 0 ≤ Real.log (4 + t) := Real.log_nonneg (by linarith)
        rw [Real.norm_of_nonneg (div_nonneg hnn (sq_nonneg t))]
        exact div_le_div_of_nonneg_right (log_four_add_le_log_add_four_div ht_pos) (sq_nonneg t))
    calc ∫ t in Set.Ioi E, Real.log (4 + t) / t ^ 2
        ≤ ∫ t in Set.Ioi E, (Real.log t + 4 / t) / t ^ 2 :=
          setIntegral_mono_on hint hk1_maj.1 measurableSet_Ioi fun t ht =>
            div_le_div_of_nonneg_right (log_four_add_le_log_add_four_div (lt_trans hE_pos ht)) (sq_nonneg t)
      _ = (Real.log E + 1) / E + 2 / E ^ 2 := hk1_maj.2
  · have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (volume.restrict (Set.Ioi E)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht_pos : 0 < t := lt_trans hE_pos ht
      exact ((((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
        (continuousAt_const.add continuousAt_id)).pow 2).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
    have hint : IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (Set.Ioi E) volume :=
      hk2_maj.1.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        have ht_pos : 0 < t := lt_trans hE_pos ht
        have hnn : 0 ≤ Real.log (4 + t) := Real.log_nonneg (by linarith)
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hnn (log_four_add_le_log_add_four_div ht_pos) 2) (sq_nonneg t))
    calc ∫ t in Set.Ioi E, Real.log (4 + t) ^ 2 / t ^ 2
        ≤ ∫ t in Set.Ioi E, (Real.log t + 4 / t) ^ 2 / t ^ 2 :=
          setIntegral_mono_on hint hk2_maj.1 measurableSet_Ioi fun t ht => by
            have ht_pos : 0 < t := lt_trans hE_pos ht
            have hnn : 0 ≤ Real.log (4 + t) := Real.log_nonneg (by linarith)
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ hnn (log_four_add_le_log_add_four_div ht_pos) 2) (sq_nonneg t)
      _ = _ := hk2_maj.2

theorem betaKernelMoment_riemann_plus_tail {step : ℝ} (hstep : 0 < step) {n : ℕ}
    (hE : 1 ≤ (n : ℝ) * step) :
    let E : ℝ := (n : ℝ) * step
    let R0 : ℝ := ∑ j ∈ Finset.range n,
      step / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))
    let R1 : ℝ := ∑ j ∈ Finset.range n,
      (step / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))) *
        Real.log (4 + ((j : ℝ) + 1) * step)
    let R2 : ℝ := ∑ j ∈ Finset.range n,
      (step / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))) *
        Real.log (4 + ((j : ℝ) + 1) * step) ^ 2
    (∫ t in Set.Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤ R0 + 1 / E ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      R1 + (Real.log E + 1) / E + 2 / E ^ 2 ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      R2 + (Real.log E ^ 2 + 2 * Real.log E + 2) / E +
        (4 * Real.log E + 2) / E ^ 2 + (16 / 3) / E ^ 3 := by
  intro E R0 R1 R2
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have htails := integral_tail_log_div_sq_bounds hE
  have hq_le_inv_sq : ∀ t : ℝ, 0 < t → ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ 1 / t ^ 2 := by
    intro t ht
    rw [norm_mellinQuad_crit]
    apply one_div_le_one_div_of_le (sq_pos_of_pos ht)
    rw [Real.le_sqrt (sq_nonneg t) (by positivity)]
    nlinarith

  have hbox_sum : ∀ (k : ℕ),
      (∫ t in Set.Ioc (0 : ℝ) E,
        Real.log (4 + t) ^ k * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      ∑ j ∈ Finset.range n,
        (step / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))) *
          Real.log (4 + ((j : ℝ) + 1) * step) ^ k := by
    intro k
    let f : ℝ → ℝ := fun t => Real.log (4 + t) ^ k * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    have hf_cont : ∀ a b : ℝ, 0 ≤ a → ContinuousOn f (Set.Icc a b) := by
      intro a b ha t ht
      have ht_nn : 0 ≤ t := ha.trans ht.1
      have h1 : ContinuousAt (fun u : ℝ => Real.log (4 + u) ^ k) t :=
        ((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
          (continuousAt_const.add continuousAt_id)).pow k
      have h2 : ContinuousAt (fun u : ℝ => ‖mellinQuad ((1 / 2 : ℂ) + (u : ℂ) * I)‖) t := by
        simp_rw [norm_mellinQuad_crit]
        exact continuousAt_const.div
          (Real.continuous_sqrt.continuousAt.comp
            (((continuousAt_id.pow 2).add continuousAt_const).mul
              ((continuousAt_id.pow 2).add continuousAt_const)))
          (Real.sqrt_ne_zero'.mpr (by positivity))
      exact (h1.mul h2).continuousWithinAt
    rw [← intervalIntegral.integral_of_le hE_pos.le]
    have hsplit : ∀ m : ℕ,
        (∫ t in (0 : ℝ)..((m : ℝ) * step), f t) =
          ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) * step)..(((j + 1 : ℕ) : ℝ) * step), f t := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals]
        · exact (hf_cont 0 ((m : ℝ) * step) le_rfl |>.mono (by rw [Set.uIcc_of_le (by positivity)])).intervalIntegrable
        · exact (hf_cont ((m : ℝ) * step) (((m + 1 : ℕ) : ℝ) * step) (by positivity) |>.mono
            (by rw [Set.uIcc_of_le (by push_cast; nlinarith)])).intervalIntegrable
    rw [hsplit n]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle_j : (j : ℝ) * step ≤ ((j + 1 : ℕ) : ℝ) * step := by push_cast; nlinarith
    have hint_j : IntervalIntegrable f volume ((j : ℝ) * step) (((j + 1 : ℕ) : ℝ) * step) :=
      (hf_cont ((j : ℝ) * step) (((j + 1 : ℕ) : ℝ) * step) (by positivity) |>.mono
        (by rw [Set.uIcc_of_le hle_j])).intervalIntegrable
    have hbound_j : ∀ t ∈ Set.Icc ((j : ℝ) * step) (((j + 1 : ℕ) : ℝ) * step),
        f t ≤ (1 / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))) *
          Real.log (4 + ((j : ℝ) + 1) * step) ^ k := by
      intro t ht
      dsimp [f]
      rw [norm_mellinQuad_crit, mul_comm]
      have hlog_le : Real.log (4 + t) ^ k ≤ Real.log (4 + ((j : ℝ) + 1) * step) ^ k := by
        apply pow_le_pow_left₀ (Real.log_nonneg (by linarith [ht.1, show (0 : ℝ) ≤ (j : ℝ) * step by positivity]))
        exact Real.log_le_log (by linarith [ht.1, show (0 : ℝ) ≤ (j : ℝ) * step by positivity])
          (by push_cast at ht; linarith [ht.2])
      have hden_le : Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4)) ≤
          Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) := by
        apply Real.sqrt_le_sqrt
        have hsq : ((j : ℝ) * step) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht.1 2
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      exact mul_le_mul
        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hden_le)
        hlog_le (pow_nonneg (Real.log_nonneg (by linarith [ht.1, show (0 : ℝ) ≤ (j : ℝ) * step by positivity])) k)
        (by positivity)
    have hmono := intervalIntegral.integral_mono_on hle_j hint_j intervalIntegrable_const hbound_j
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hdiff : ((j + 1 : ℕ) : ℝ) * step - (j : ℝ) * step = step := by push_cast; ring
    rw [hdiff] at hmono
    exact hmono.trans_eq (by ring)
  have hsplit_all : ∀ (k : ℕ),
      IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ k / t ^ 2) (Set.Ioi E) volume →
      (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) ^ k * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      (∑ j ∈ Finset.range n,
        (step / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))) *
          Real.log (4 + ((j : ℝ) + 1) * step) ^ k) +
      ∫ t in Set.Ioi E, Real.log (4 + t) ^ k / t ^ 2 := by
    intro k htail_int
    let f : ℝ → ℝ := fun t => Real.log (4 + t) ^ k * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    have hf_cont : ContinuousOn f (Set.Ici 0) := by
      intro t ht
      have h1 : ContinuousAt (fun u : ℝ => Real.log (4 + u) ^ k) t :=
        ((Real.continuousAt_log (by linarith [Set.mem_Ici.mp ht] : (4 + t : ℝ) ≠ 0)).comp
          (continuousAt_const.add continuousAt_id)).pow k
      have h2 : ContinuousAt (fun u : ℝ => ‖mellinQuad ((1 / 2 : ℂ) + (u : ℂ) * I)‖) t := by
        simp_rw [norm_mellinQuad_crit]
        exact continuousAt_const.div
          (Real.continuous_sqrt.continuousAt.comp
            (((continuousAt_id.pow 2).add continuousAt_const).mul
              ((continuousAt_id.pow 2).add continuousAt_const)))
          (Real.sqrt_ne_zero'.mpr (by positivity))
      exact (h1.mul h2).continuousWithinAt
    have hint_head : IntegrableOn f (Set.Ioc 0 E) volume :=
      (hf_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint_tail : IntegrableOn f (Set.Ioi E) volume := by
      refine htail_int.mono' ((hf_cont.mono (fun t ht => le_of_lt (lt_trans hE_pos ht))).aestronglyMeasurable
        measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht_pos : 0 < t := lt_trans hE_pos ht
      have hnn : 0 ≤ f t := mul_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) k) (norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      calc f t ≤ Real.log (4 + t) ^ k * (1 / t ^ 2) :=
            mul_le_mul_of_nonneg_left (hq_le_inv_sq t ht_pos) (pow_nonneg (Real.log_nonneg (by linarith)) k)
        _ = Real.log (4 + t) ^ k / t ^ 2 := by ring
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 E ∪ Set.Ioi E from (Set.Ioc_union_Ioi_eq_Ioi hE_pos.le).symm,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_head hint_tail]
    apply add_le_add (hbox_sum k)
    refine setIntegral_mono_on hint_tail htail_int measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := lt_trans hE_pos ht
    calc f t ≤ Real.log (4 + t) ^ k * (1 / t ^ 2) :=
          mul_le_mul_of_nonneg_left (hq_le_inv_sq t ht_pos) (pow_nonneg (Real.log_nonneg (by linarith)) k)
      _ = Real.log (4 + t) ^ k / t ^ 2 := by ring

  have hint_t0 : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Ioi E) volume := by
    have := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := E) (by norm_num) hE_pos
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_neg (lt_trans hE_pos ht).le, Real.rpow_two, one_div]
  have hint_t1 : IntegrableOn (fun t : ℝ => Real.log (4 + t) / t ^ 2) (Set.Ioi E) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2 : ℝ))) (c := E) (by norm_num) hE_pos
    have hcont : ContinuousOn (fun t : ℝ => Real.log (4 + t) / t ^ 2) (Set.Ioi E) := fun t ht =>
      (((Real.continuousAt_log (by dsimp only [Pi.add_apply, id_eq]; linarith [lt_trans hE_pos ht])).comp
        (continuousAt_const.add continuousAt_id)).div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (lt_trans hE_pos ht).ne')).continuousWithinAt
    refine (hpow.const_mul 6).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht1 : 1 < t := lt_of_le_of_lt hE ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg t))]
    have hlog_sq : Real.log (4 + t) ≤ 6 * Real.sqrt t := by
      have h1 : Real.log (4 + t) ≤ 2 * Real.sqrt (4 + t) := by
        have := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (4 + t) by positivity)
        have hsq : Real.log (4 + t) = 2 * Real.log (Real.sqrt (4 + t)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith)]
        linarith
      have h2 : Real.sqrt (4 + t) ≤ 3 * Real.sqrt t := by
        rw [show (3 : ℝ) = Real.sqrt 9 by norm_num, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hrp : 6 * Real.sqrt t / t ^ 2 = 6 * t ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow,
        show t ^ (2 : ℕ) = t ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two t).symm,
        div_eq_mul_inv, mul_assoc, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
      norm_num
    calc Real.log (4 + t) / t ^ 2 ≤ 6 * Real.sqrt t / t ^ 2 :=
          div_le_div_of_nonneg_right hlog_sq (sq_nonneg t)
      _ = 6 * t ^ (-(3 / 2 : ℝ)) := hrp
  have hint_t2 : IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (Set.Ioi E) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2 : ℝ))) (c := E) (by norm_num) hE_pos
    have hcont : ContinuousOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (Set.Ioi E) := fun t ht =>
      ((((Real.continuousAt_log (by dsimp only [Pi.add_apply, id_eq]; linarith [lt_trans hE_pos ht])).comp
        (continuousAt_const.add continuousAt_id)).pow 2).div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (lt_trans hE_pos ht).ne')).continuousWithinAt
    refine (hpow.const_mul 64).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht1 : 1 < t := lt_of_le_of_lt hE ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_of_nonneg (by positivity)]
    have hlog_4 : Real.log (4 + t) ≤ 8 * t ^ (1 / 4 : ℝ) := by
      have hu_pos : 0 < (4 + t) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h1 : Real.log (4 + t) = 4 * Real.log ((4 + t) ^ (1 / 4 : ℝ)) := by
        rw [Real.log_rpow (by linarith)]; ring
      have h2 := Real.log_le_sub_one_of_pos hu_pos
      have h3 : (4 + t) ^ (1 / 4 : ℝ) ≤ (5 * t) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h4 : (5 * t) ^ (1 / 4 : ℝ) ≤ 2 * t ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) ht_pos.le]
        have h5 : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (show (0 : ℝ) < 4 by norm_num),
            ← Real.rpow_mul (by norm_num)]
          norm_num
        exact mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg ht_pos.le _)
      linarith
    have hrp : (8 * t ^ (1 / 4 : ℝ)) ^ 2 / t ^ 2 = 64 * t ^ (-(3 / 2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
        show t ^ (2 : ℕ) = t ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two t).symm,
        div_eq_mul_inv, mul_assoc, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
      norm_num
    calc Real.log (4 + t) ^ 2 / t ^ 2 ≤ (8 * t ^ (1 / 4 : ℝ)) ^ 2 / t ^ 2 :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_4 2) (sq_nonneg t)
      _ = 64 * t ^ (-(3 / 2 : ℝ)) := hrp
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hsplit_all 0 (by simpa using hint_t0)
    simp only [pow_zero, one_mul, mul_one] at h0
    linarith [htails.1]
  · have h1 := hsplit_all 1 (by simpa using hint_t1)
    simp only [pow_one] at h1
    linarith [htails.2.1]
  · have h2 := hsplit_all 2 hint_t2
    linarith [htails.2.2]

theorem linearKernelMoment_bounds {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    let far := 2 / Δ
    let lf := Real.log far
    let s := Real.exp (3 * Δ / 2)
    (∫ t in Set.Ioi (0 : ℝ), ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      s * (5 / 3 + lf) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      s * ((2 / 3) * Real.log 5 + (lf ^ 2 / 2 + 4 * (1 - 1 / far)) + lf + 1 + 2 / far) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      s * ((2 / 3) * Real.log 5 ^ 2 + (lf ^ 3 / 3 + 16) +
        (lf ^ 2 + 2 * lf + 2 + (4 * lf + 2) / far + (16 / 3) / far ^ 2)) := by
  intro far lf s
  have hfar2 : 2 ≤ far := by dsimp [far]; rw [le_div_iff₀ hΔ0]; linarith
  have hfar1 : 1 ≤ far := by linarith
  have hfar_pos : 0 < far := by linarith
  have hs_pos : 0 < s := Real.exp_pos _
  have htails := integral_tail_log_div_sq_bounds hfar1

  have hsplit : ∀ (k : ℕ),
      IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ k / t ^ 2) (Set.Ioi far) volume →
      (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) ^ k * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      s * ((2 / 3) * Real.log 5 ^ k +
        (∫ t in (1 : ℝ)..far, Real.log (4 + t) ^ k / t) +
        far * (∫ t in Set.Ioi far, Real.log (4 + t) ^ k / t ^ 2)) := by
    intro k htail_int
    let f : ℝ → ℝ := fun t => Real.log (4 + t) ^ k * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    have hcont_m : Continuous (fun t : ℝ => ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) := by
      unfold mellinLogSmoothLinear
      have hlin : Continuous (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * I) + 1) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
      exact (((Complex.continuous_exp.comp (hlin.mul continuous_const)).sub continuous_const).div
        (continuous_const.mul (hlin.pow 2)) fun t => mul_ne_zero (Complex.ofReal_ne_zero.mpr hΔ0.ne')
          (pow_ne_zero 2 (Complex.ne_zero_of_re_pos (by simp; norm_num)))).norm
    have hf_cont : ContinuousOn f (Set.Ici 0) := fun t ht => by
      have h1 : ContinuousAt (fun u : ℝ => Real.log (4 + u) ^ k) t :=
        ((Real.continuousAt_log (by linarith [Set.mem_Ici.mp ht] : (4 + t : ℝ) ≠ 0)).comp
          (continuousAt_const.add continuousAt_id)).pow k
      exact (h1.mul hcont_m.continuousAt).continuousWithinAt
    have hi1 : IntegrableOn f (Set.Ioc 0 1) volume :=
      (hf_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn f (Set.Ioc 1 far) volume :=
      (hf_cont.mono (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi3 : IntegrableOn f (Set.Ioi far) volume := by
      refine (htail_int.const_mul (s * far)).mono'
        ((hf_cont.mono (fun t ht => Set.mem_Ici.mpr (le_of_lt (lt_trans hfar_pos ht)))).aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht_pos : 0 < t := lt_trans hfar_pos ht
      have hnn : 0 ≤ f t := mul_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) k) (norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hb := ((norm_mellinLogSmoothLinear_crit_bounds hΔ0 t).2 ht_pos.ne').2
      calc f t ≤ Real.log (4 + t) ^ k * (s * (2 / (Δ * t ^ 2))) :=
            mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.log_nonneg (by linarith)) k)
        _ = (s * far) * (Real.log (4 + t) ^ k / t ^ 2) := by dsimp [far, s]; ring
    have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 far ∪ Set.Ioi far :=
      (Set.Ioc_union_Ioi_eq_Ioi hfar_pos.le).symm
    have hu2 : Set.Ioc (0 : ℝ) far = Set.Ioc 0 1 ∪ Set.Ioc 1 far :=
      (Set.Ioc_union_Ioc_eq_Ioc zero_le_one hfar1).symm
    rw [hu1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (hu2 ▸ hi1.union hi2) hi3,
      hu2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi1 hi2]

    have hp1 : ∫ t in Set.Ioc (0 : ℝ) 1, f t ≤ s * ((2 / 3) * Real.log 5 ^ k) := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hle := intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi1)
        intervalIntegrable_const fun t ht => by
          have hb := (norm_mellinLogSmoothLinear_crit_bounds hΔ0 t).1
          have hlog : Real.log (4 + t) ^ k ≤ Real.log 5 ^ k :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith [ht.1]))
              (Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])) k
          calc f t ≤ Real.log 5 ^ k * (s * (2 / 3)) :=
                mul_le_mul hlog hb (norm_nonneg _) (pow_nonneg (Real.log_nonneg (by norm_num)) k)
            _ = s * ((2 / 3) * Real.log 5 ^ k) := by ring
      simpa using hle

    have hp2 : ∫ t in Set.Ioc (1 : ℝ) far, f t ≤ s * ∫ t in (1 : ℝ)..far, Real.log (4 + t) ^ k / t := by
      rw [← intervalIntegral.integral_of_le hfar1, ← intervalIntegral.integral_const_mul]
      have hcont_r : ContinuousOn (fun t : ℝ => s * (Real.log (4 + t) ^ k / t)) (Set.uIcc 1 far) := by
        rw [Set.uIcc_of_le hfar1]
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
        exact (continuousAt_const.mul ((((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
          (continuousAt_const.add continuousAt_id)).pow k).div continuousAt_id ht_pos.ne')).continuousWithinAt
      refine intervalIntegral.integral_mono_on hfar1
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hfar1).mpr hi2)
        hcont_r.intervalIntegrable fun t ht => ?_
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hb := ((norm_mellinLogSmoothLinear_crit_bounds hΔ0 t).2 ht_pos.ne').1
      rw [abs_of_pos ht_pos] at hb
      calc f t ≤ Real.log (4 + t) ^ k * (s / t) :=
            mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.log_nonneg (by linarith)) k)
        _ = s * (Real.log (4 + t) ^ k / t) := by ring

    have hp3 : ∫ t in Set.Ioi far, f t ≤ s * (far * ∫ t in Set.Ioi far, Real.log (4 + t) ^ k / t ^ 2) := by
      rw [← mul_assoc, ← integral_const_mul]
      refine setIntegral_mono_on hi3 (htail_int.const_mul (s * far)) measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := lt_trans hfar_pos ht
      have hb := ((norm_mellinLogSmoothLinear_crit_bounds hΔ0 t).2 ht_pos.ne').2
      calc f t ≤ Real.log (4 + t) ^ k * (s * (2 / (Δ * t ^ 2))) :=
            mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.log_nonneg (by linarith)) k)
        _ = (s * far) * (Real.log (4 + t) ^ k / t ^ 2) := by dsimp [far, s]; ring
    linarith

  have hmid0 : ∫ t in (1 : ℝ)..far, (1 : ℝ) / t = lf := by
    have hd : ∀ t ∈ Set.uIcc (1 : ℝ) far, HasDerivAt Real.log ((1 : ℝ) / t) t := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      simpa [one_div] using Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one ht.1).ne'
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.uIcc 1 far) := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      exact (continuousAt_const.div continuousAt_id (lt_of_lt_of_le zero_lt_one ht.1).ne').continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, Real.log_one, sub_zero]
  have hmid1 : ∫ t in (1 : ℝ)..far, Real.log (4 + t) / t ≤ lf ^ 2 / 2 + 4 * (1 - 1 / far) := by
    have hc1 : ContinuousOn (fun t : ℝ => Real.log (4 + t) / t) (Set.uIcc 1 far) := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact (((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
        (continuousAt_const.add continuousAt_id)).div continuousAt_id ht_pos.ne').continuousWithinAt
    have hc2 : ContinuousOn (fun t : ℝ => (Real.log t + 4 / t) / t) (Set.uIcc 1 far) := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact (((Real.continuousAt_log ht_pos.ne').add (continuousAt_const.div continuousAt_id ht_pos.ne')).div
        continuousAt_id ht_pos.ne').continuousWithinAt
    have hle := intervalIntegral.integral_mono_on hfar1 (hc1.intervalIntegrable (μ := volume))
        (hc2.intervalIntegrable (μ := volume)) fun t ht =>
      div_le_div_of_nonneg_right (log_four_add_le_log_add_four_div (lt_of_lt_of_le zero_lt_one ht.1))
        (by linarith [ht.1])
    have hftc : ∫ t in (1 : ℝ)..far, (Real.log t + 4 / t) / t = lf ^ 2 / 2 + 4 * (1 - 1 / far) := by
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) far,
          HasDerivAt (fun u : ℝ => Real.log u ^ 2 / 2 - 4 / u) ((Real.log t + 4 / t) / t) t := fun t ht => by
        rw [Set.uIcc_of_le hfar1] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
        have h1 := ((Real.hasDerivAt_log ht0).pow 2).div_const 2
        have h2 := (hasDerivAt_const t (4 : ℝ)).fun_div (hasDerivAt_id t) ht0
        refine (h1.fun_sub h2).congr_deriv ?_; simp only [id_eq]; field_simp [ht0]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc2.intervalIntegrable, Real.log_one]
      ring
    linarith
  have hmid2 : ∫ t in (1 : ℝ)..far, Real.log (4 + t) ^ 2 / t ≤ lf ^ 3 / 3 + 16 := by
    have hc1 : ContinuousOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t) (Set.uIcc 1 far) := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact ((((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
        (continuousAt_const.add continuousAt_id)).pow 2).div continuousAt_id ht_pos.ne').continuousWithinAt
    have hc2 : ContinuousOn (fun t : ℝ => (Real.log t + 4 / t) ^ 2 / t) (Set.uIcc 1 far) := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact ((((Real.continuousAt_log ht_pos.ne').add (continuousAt_const.div continuousAt_id ht_pos.ne')).pow 2).div
        continuousAt_id ht_pos.ne').continuousWithinAt
    have hle := intervalIntegral.integral_mono_on hfar1 (hc1.intervalIntegrable (μ := volume))
        (hc2.intervalIntegrable (μ := volume)) fun t ht => by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (log_four_add_le_log_add_four_div ht_pos) 2) ht_pos.le
    have hftc : ∫ t in (1 : ℝ)..far, (Real.log t + 4 / t) ^ 2 / t =
        lf ^ 3 / 3 + (16 - (8 * lf + 8) / far - 8 / far ^ 2) := by
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) far,
          HasDerivAt (fun u : ℝ => Real.log u ^ 3 / 3 - (8 * Real.log u + 8) / u - 8 / u ^ 2)
            ((Real.log t + 4 / t) ^ 2 / t) t := fun t ht => by
        rw [Set.uIcc_of_le hfar1] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
        have hdl := Real.hasDerivAt_log ht0
        have h1 := (hdl.pow 3).div_const 3
        have h2 := ((hdl.const_mul 8).add_const 8).fun_div (hasDerivAt_id t) ht0
        have h3 := (hasDerivAt_const t (8 : ℝ)).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)
        refine ((h1.fun_sub h2).fun_sub h3).congr_deriv ?_; simp only [id_eq]; field_simp [ht0]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc2.intervalIntegrable, Real.log_one]
      ring
    have hlf_nn : 0 ≤ lf := Real.log_nonneg hfar1
    have hneg : 0 ≤ (8 * lf + 8) / far + 8 / far ^ 2 := by positivity
    linarith

  have hint_t0 : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Ioi far) volume := by
    have := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := far) (by norm_num) hfar_pos
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_neg (lt_trans hfar_pos ht).le, Real.rpow_two, one_div]
  have hint_t1 : IntegrableOn (fun t : ℝ => Real.log (4 + t) / t ^ 2) (Set.Ioi far) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2 : ℝ))) (c := far) (by norm_num) hfar_pos
    have hcont : ContinuousOn (fun t : ℝ => Real.log (4 + t) / t ^ 2) (Set.Ioi far) := fun t ht =>
      (((Real.continuousAt_log (by dsimp only [Pi.add_apply, id_eq]; linarith [lt_trans hfar_pos ht])).comp
        (continuousAt_const.add continuousAt_id)).div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (lt_trans hfar_pos ht).ne')).continuousWithinAt
    refine (hpow.const_mul 6).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht1 : 1 < t := lt_of_le_of_lt hfar1 ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg t))]
    have hlog_sq : Real.log (4 + t) ≤ 6 * Real.sqrt t := by
      have h1 : Real.log (4 + t) ≤ 2 * Real.sqrt (4 + t) := by
        have := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (4 + t) by positivity)
        have hsq : Real.log (4 + t) = 2 * Real.log (Real.sqrt (4 + t)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith)]
        linarith
      have h2 : Real.sqrt (4 + t) ≤ 3 * Real.sqrt t := by
        rw [show (3 : ℝ) = Real.sqrt 9 by norm_num, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hrp : 6 * Real.sqrt t / t ^ 2 = 6 * t ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow,
        show t ^ (2 : ℕ) = t ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two t).symm,
        div_eq_mul_inv, mul_assoc, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]; norm_num
    calc Real.log (4 + t) / t ^ 2 ≤ 6 * Real.sqrt t / t ^ 2 := div_le_div_of_nonneg_right hlog_sq (sq_nonneg t)
      _ = 6 * t ^ (-(3 / 2 : ℝ)) := hrp
  have hint_t2 : IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (Set.Ioi far) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2 : ℝ))) (c := far) (by norm_num) hfar_pos
    have hcont : ContinuousOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (Set.Ioi far) := fun t ht =>
      ((((Real.continuousAt_log (by dsimp only [Pi.add_apply, id_eq]; linarith [lt_trans hfar_pos ht])).comp
        (continuousAt_const.add continuousAt_id)).pow 2).div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (lt_trans hfar_pos ht).ne')).continuousWithinAt
    refine (hpow.const_mul 64).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht1 : 1 < t := lt_of_le_of_lt hfar1 ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_of_nonneg (by positivity)]
    have hlog_4 : Real.log (4 + t) ≤ 8 * t ^ (1 / 4 : ℝ) := by
      have hu_pos : 0 < (4 + t) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h1 : Real.log (4 + t) = 4 * Real.log ((4 + t) ^ (1 / 4 : ℝ)) := by
        rw [Real.log_rpow (by linarith)]; ring
      have h2 := Real.log_le_sub_one_of_pos hu_pos
      have h3 : (4 + t) ^ (1 / 4 : ℝ) ≤ (5 * t) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h4 : (5 * t) ^ (1 / 4 : ℝ) ≤ 2 * t ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) ht_pos.le]
        have h5 : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (show (0 : ℝ) < 4 by norm_num),
            ← Real.rpow_mul (by norm_num)]
          norm_num
        exact mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg ht_pos.le _)
      linarith
    have hrp : (8 * t ^ (1 / 4 : ℝ)) ^ 2 / t ^ 2 = 64 * t ^ (-(3 / 2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
        show t ^ (2 : ℕ) = t ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two t).symm,
        div_eq_mul_inv, mul_assoc, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]; norm_num
    calc Real.log (4 + t) ^ 2 / t ^ 2 ≤ (8 * t ^ (1 / 4 : ℝ)) ^ 2 / t ^ 2 :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_4 2) (sq_nonneg t)
      _ = 64 * t ^ (-(3 / 2 : ℝ)) := hrp
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hsplit 0 (by simpa using hint_t0)
    simp only [pow_zero, one_mul, mul_one] at h0
    rw [hmid0, htails.1, mul_one_div_cancel hfar_pos.ne'] at h0
    linarith
  · have h1 := hsplit 1 (by simpa using hint_t1)
    simp only [pow_one] at h1
    have ht1 : far * ∫ t in Set.Ioi far, Real.log (4 + t) / t ^ 2 ≤ lf + 1 + 2 / far := by
      calc far * ∫ t in Set.Ioi far, Real.log (4 + t) / t ^ 2
          ≤ far * ((lf + 1) / far + 2 / far ^ 2) := mul_le_mul_of_nonneg_left htails.2.1 hfar_pos.le
        _ = lf + 1 + 2 / far := by field_simp [hfar_pos.ne']
    have hinner : (2 / 3) * Real.log 5 + (∫ t in (1 : ℝ)..far, Real.log (4 + t) / t) +
        far * (∫ t in Set.Ioi far, Real.log (4 + t) / t ^ 2) ≤
        (2 / 3) * Real.log 5 + (lf ^ 2 / 2 + 4 * (1 - 1 / far)) + lf + 1 + 2 / far := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hinner hs_pos.le)
  · have h2 := hsplit 2 hint_t2
    have ht2 : far * ∫ t in Set.Ioi far, Real.log (4 + t) ^ 2 / t ^ 2 ≤
        lf ^ 2 + 2 * lf + 2 + (4 * lf + 2) / far + (16 / 3) / far ^ 2 := by
      calc far * ∫ t in Set.Ioi far, Real.log (4 + t) ^ 2 / t ^ 2
          ≤ far * ((lf ^ 2 + 2 * lf + 2) / far + (4 * lf + 2) / far ^ 2 + (16 / 3) / far ^ 3) :=
            mul_le_mul_of_nonneg_left htails.2.2 hfar_pos.le
        _ = lf ^ 2 + 2 * lf + 2 + (4 * lf + 2) / far + (16 / 3) / far ^ 2 := by
            field_simp [hfar_pos.ne']
    have hinner : (2 / 3) * Real.log 5 ^ 2 + (∫ t in (1 : ℝ)..far, Real.log (4 + t) ^ 2 / t) +
        far * (∫ t in Set.Ioi far, Real.log (4 + t) ^ 2 / t ^ 2) ≤
        (2 / 3) * Real.log 5 ^ 2 + (lf ^ 3 / 3 + 16) +
          (lf ^ 2 + 2 * lf + 2 + (4 * lf + 2) / far + (16 / 3) / far ^ 2) := by linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hinner hs_pos.le)

def trapezoidFourier (a b wLo wHi ξ : ℝ) : ℂ :=
  ∫ u in (a - wLo)..(b + wHi),
    ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))

theorem norm_trapezoidFourier_le_windowIntegral {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (ξ : ℝ) :
    ‖trapezoidFourier a b wLo wHi ξ‖ ≤ windowIntegral a b wLo wHi := by
  unfold trapezoidFourier
  have hle : a - wLo ≤ b + wHi := by linarith
  calc ‖∫ u in (a - wLo)..(b + wHi),
          ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖
      ≤ ∫ u in (a - wLo)..(b + wHi),
          ‖((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ = ∫ u in (a - wLo)..(b + wHi), trapezoidWindow a b wLo wHi u / u := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hle] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
        have hnn : 0 ≤ trapezoidWindow a b wLo wHi u / u :=
          div_nonneg (trapezoidWindow_nonneg _ _ _ _ _) hu_pos.le
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, Complex.norm_exp]
        simp
    _ = windowIntegral a b wLo wHi := integral_trapezoidWindow_div_eq hwLo hwHi hlo hab

lemma ibp_exp_piece {p q : ℝ} (_hpq : p ≤ q) {ξ : ℝ} (hξ : ξ ≠ 0)
    (g g' : ℝ → ℝ)
    (hd : ∀ u ∈ Set.uIcc p q, HasDerivAt g (g' u) u)
    (hg'_cont : ContinuousOn g' (Set.uIcc p q)) :
    ∫ u in p..q, (g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      (((g q : ℂ) * Complex.exp (I * (ξ : ℂ) * (q : ℂ)) -
        (g p : ℂ) * Complex.exp (I * (ξ : ℂ) * (p : ℂ))) -
        ∫ u in p..q, (g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
  have hIξ : I * (ξ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
  let F : ℝ → ℂ := fun u => (g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))
  have hF_deriv : ∀ u ∈ Set.uIcc p q,
      HasDerivAt F ((g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) +
        (I * (ξ : ℂ)) * ((g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))) u := by
    intro u hu
    have hdg : HasDerivAt (fun t : ℝ => (g t : ℂ)) (g' u : ℂ) u := (hd u hu).ofReal_comp
    have hde : HasDerivAt (fun t : ℝ => Complex.exp (I * (ξ : ℂ) * (t : ℂ)))
        (Complex.exp (I * (ξ : ℂ) * (u : ℂ)) * (I * (ξ : ℂ))) u := by
      have hlin : HasDerivAt (fun t : ℝ => I * (ξ : ℂ) * (t : ℂ)) (I * (ξ : ℂ)) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (I * (ξ : ℂ))
      exact hlin.cexp
    refine (hdg.fun_mul hde).congr_deriv ?_
    ring
  have hg_cont : ContinuousOn (fun u : ℝ => (g u : ℂ)) (Set.uIcc p q) := fun u hu =>
    (Complex.continuous_ofReal.continuousAt.comp (hd u hu).continuousAt).continuousWithinAt
  have he_cont : ContinuousOn (fun u : ℝ => Complex.exp (I * (ξ : ℂ) * (u : ℂ))) (Set.uIcc p q) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hi1 : IntervalIntegrable (fun u : ℝ => (g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) volume p q :=
    ((Complex.continuous_ofReal.comp_continuousOn hg'_cont).mul he_cont).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u : ℝ => (g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) volume p q :=
    (hg_cont.mul he_cont).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hi1.add (hi2.const_mul _))
  rw [intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul] at hftc
  have hsolve : (I * (ξ : ℂ)) * ∫ u in p..q, (g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      (F q - F p) - ∫ u in p..q, (g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) := by
    linear_combination hftc
  exact eq_div_of_mul_eq hIξ (by rw [mul_comm]; exact hsolve)

lemma norm_exp_I_mul (ξ u : ℝ) : ‖Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

end

end BuchstabSwitchingK2.FiniteSlabs
