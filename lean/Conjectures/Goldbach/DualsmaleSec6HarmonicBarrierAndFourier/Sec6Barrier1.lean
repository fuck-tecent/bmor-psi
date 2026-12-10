import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section5And6Deep
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Cores
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Analytic
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF4
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HomCauchy
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner4
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian

/-
Copyright (C) Dave Goel 2026-now. Licensed under the Apache License, Version 2.0.
Adapted from https://github.com/david44hello/paper_dual-mean-value-conjecture
Source file: lean/DualSmale/Proofs/Section6Barrier.lean
-/

section
noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial


lemma bar_finite_subset_of_injOn {α β : Type*} [Nonempty α] {f : α → β} {U S : Set α} {T : Set β}
    (hT : T.Finite) (hinj : Set.InjOn f U) (hSU : S ⊆ U) (hST : ∀ x ∈ S, f x ∈ T) : S.Finite := by
  let g_inv : β → α := fun y => if h : ∃ x ∈ U, f x = y then h.choose else Classical.arbitrary α
  refine (hT.image g_inv).subset fun x hx => ⟨f x, hST x hx, ?_⟩
  dsimp [g_inv]
  split_ifs with hex
  · exact hinj hex.choose_spec.1 (hSU hx) hex.choose_spec.2
  · exact absurd ⟨x, hSU hx, rfl⟩ hex

lemma bar_finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)

lemma bar_list_norm_sum_le (l : List ℂ) : ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

lemma bar_continuousOn_primitive_interval {a b : ℝ} {f : ℝ → ℂ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (fun t => ∫ τ in a..t, f τ) (Set.Icc a b) := by
  have hint : IntegrableOn f (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab]; exact hf.integrableOn_Icc
  simpa [Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint

lemma bar_mapClusterPt_frequently {α β : Type*} [TopologicalSpace β]
    {p : β} {l : Filter α} {f : α → β} (h : MapClusterPt p l f) {s : Set β} (hs : s ∈ 𝓝 p) :
    ∃ᶠ x in l, f x ∈ s := by
  intro hnot
  have hmem : sᶜ ∈ Filter.map f l := hnot
  have h1 : s ∈ 𝓝 p ⊓ Filter.map f l := Filter.mem_inf_of_left hs
  have h2 : sᶜ ∈ 𝓝 p ⊓ Filter.map f l := Filter.mem_inf_of_right hmem
  have h3 : (∅ : Set β) ∈ 𝓝 p ⊓ Filter.map f l := by
    rw [← Set.inter_compl_self s]; exact Filter.inter_mem h1 h2
  exact h.ne (Filter.empty_mem_iff_bot.mp h3)

lemma bar_isCompact_exists_mapClusterPt_of_frequently {α β : Type*} [TopologicalSpace β]
    {l : Filter α} {f : α → β} {K : Set β} (hK : IsCompact K) (hfreq : ∃ᶠ x in l, f x ∈ K) :
    ∃ p ∈ K, MapClusterPt p l f := by
  have hne : (l ⊓ Filter.principal (f ⁻¹' K)).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hemp : (∅ : Set α) ∈ l ⊓ Filter.principal (f ⁻¹' K) := by rw [hbot]; trivial
    rw [Filter.mem_inf_iff] at hemp
    rcases hemp with ⟨s, hs, t, ht, hst⟩
    rw [Filter.mem_principal] at ht
    apply hfreq
    refine Filter.mem_of_superset hs (fun x hx hfx => ?_)
    have : x ∈ s ∩ t := ⟨hx, ht hfx⟩
    rw [← hst] at this; exact this
  have hle : Filter.map f (l ⊓ Filter.principal (f ⁻¹' K)) ≤ Filter.principal K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.mem_inf_of_right (Filter.mem_principal_self _)
  obtain ⟨p, hpK, hcp⟩ := hK (f := Filter.map f (l ⊓ Filter.principal (f ⁻¹' K))) hle
  exact ⟨p, hpK, Filter.NeBot.mono hcp (inf_le_inf_left (𝓝 p) (Filter.map_mono inf_le_left))⟩

/-! ### Part 1: Area Change-of-Variables, Piecewise-`C¹` Winding Separation & Gradient-Flow Lifts -/

/-- Real Jacobian determinant of complex multiplication `z ↦ a * z` equals `‖a‖²`. -/
lemma bar_det_complex_mul_eq_norm_sq (a : ℂ) :
    (a • (1 : ℂ →L[ℝ] ℂ)).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI, smul_eq_mul]

/-- Holomorphic area change of variables on an open set `U ⊂ ℂ`:
    `∫ w in f '' U, h w = ∫ z in U, ‖deriv f z‖² * h (f z)`. -/
lemma bar_integral_image_holomorphic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) (h : ℂ → ℝ) :
    ∫ w in f '' U, h w = ∫ z in U, ‖deriv f z‖ ^ 2 * h (f z) := by
  have hfd : ∀ z ∈ U, HasFDerivWithinAt f ((deriv f z) • (1 : ℂ →L[ℝ] ℂ)) U z := fun z hz =>
    (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet hfd hinj h]
  refine MeasureTheory.setIntegral_congr_fun hU.measurableSet (fun z _ => ?_)
  rw [bar_det_complex_mul_eq_norm_sq, abs_of_nonneg (sq_nonneg _), smul_eq_mul]

/-- Area-energy inequality for an injective holomorphic map `f : U → V` into a finite-measure set `V`:
    `∫ z in U, ‖deriv f z‖² ≤ volume.real V`. -/
lemma bar_holomorphic_area_le {U V : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hmaps : MapsTo f U V)
    (hV_fin : volume V ≠ ⊤) :
    ∫ z in U, ‖deriv f z‖ ^ 2 ≤ volume.real V := by
  have himg_sub : f '' U ⊆ V := fun _ ⟨z, hz, hfz⟩ => hfz ▸ hmaps hz
  have hmeas_img : MeasurableSet (f '' U) :=
    (hU.measurableSet.image_of_continuousOn_injOn hf.continuousOn hinj)
  have h1 := bar_integral_image_holomorphic hU hf hinj (fun _ => (1 : ℝ))
  simp only [mul_one, MeasureTheory.setIntegral_const, smul_eq_mul] at h1
  rw [← h1]
  exact MeasureTheory.measureReal_mono himg_sub hV_fin

/-- Cauchy–Schwarz curve length vs energy bound on `[a, b]`:
    `‖γ b - γ a‖² ≤ (b - a) * ∫ x in a..b, ‖γ' x‖²`. -/
lemma bar_cauchy_schwarz_curve_length {a b : ℝ} (hab : a ≤ b) {γ γ' : ℝ → ℂ}
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt γ (γ' x) x)
    (hcont' : ContinuousOn γ' (Set.Icc a b)) :
    ‖γ b - γ a‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖γ' x‖ ^ 2 := by
  have hint' : IntervalIntegrable γ' volume a b :=
    (hcont'.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hftc : ∫ x in a..b, γ' x = γ b - γ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint'
  have hnorm_le : ‖γ b - γ a‖ ≤ ∫ x in a..b, ‖γ' x‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  have hcont_n : ContinuousOn (fun x => ‖γ' x‖) (Set.Icc a b) := hcont'.norm
  have hint_n : IntervalIntegrable (fun x => ‖γ' x‖) volume a b :=
    (hcont_n.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hint_n2 : IntervalIntegrable (fun x => ‖γ' x‖ ^ 2) volume a b :=
    ((hcont_n.pow 2).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hcs : (∫ x in a..b, ‖γ' x‖) ^ 2 ≤ (b - a) * ∫ x in a..b, ‖γ' x‖ ^ 2 := by
    by_cases heq : a = b
    · subst heq; simp
    · have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
      set c : ℝ := (∫ x in a..b, ‖γ' x‖) / (b - a)
      have hnn : 0 ≤ ∫ x in a..b, (‖γ' x‖ - c) ^ 2 :=
        intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
      have hexp : ∀ x : ℝ, (‖γ' x‖ - c) ^ 2 = ‖γ' x‖ ^ 2 - 2 * c * ‖γ' x‖ + c ^ 2 := fun _ => by ring
      simp_rw [hexp] at hnn
      have h1 : ∫ x in a..b, (‖γ' x‖ ^ 2 - 2 * c * ‖γ' x‖ + c ^ 2) =
          (∫ x in a..b, ‖γ' x‖ ^ 2) - 2 * c * (∫ x in a..b, ‖γ' x‖) + (b - a) * c ^ 2 := by
        rw [intervalIntegral.integral_add (hint_n2.sub (hint_n.const_mul (2 * c))) (intervalIntegrable_const (μ := volume)),
          intervalIntegral.integral_sub hint_n2 (hint_n.const_mul (2 * c)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      rw [h1] at hnn
      have hmul := mul_nonneg hba.le hnn
      have hsimp : (b - a) * ((∫ x in a..b, ‖γ' x‖ ^ 2) - 2 * c * (∫ x in a..b, ‖γ' x‖) + (b - a) * c ^ 2) =
          (b - a) * (∫ x in a..b, ‖γ' x‖ ^ 2) - (∫ x in a..b, ‖γ' x‖) ^ 2 := by
        dsimp [c]; field_simp [hba.ne']; ring
      linarith
  have hsq : ‖γ b - γ a‖ ^ 2 ≤ (∫ x in a..b, ‖γ' x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  exact hsq.trans hcs

/-- A piecewise-`C¹` curve segment `γ : [a, b] → ℂ` with continuous derivative `γ'`. -/
structure SmoothSeg where
  a : ℝ
  b : ℝ
  hab : a ≤ b
  γ : ℝ → ℂ
  γ' : ℝ → ℂ
  hcont : ContinuousOn γ (Set.Icc a b)
  hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (γ' t) t
  hcont' : ContinuousOn γ' (Set.Icc a b)

/-- Start point of a `SmoothSeg`. -/
def SmoothSeg.start (s : SmoothSeg) : ℂ := s.γ s.a

/-- End point of a `SmoothSeg`. -/
def SmoothSeg.stop (s : SmoothSeg) : ℂ := s.γ s.b

/-- Compact image trace of a `SmoothSeg`. -/
def SmoothSeg.trace (s : SmoothSeg) : Set ℂ := s.γ '' Set.Icc s.a s.b

lemma SmoothSeg.isCompact_trace (s : SmoothSeg) : IsCompact s.trace :=
  isCompact_Icc.image_of_continuousOn s.hcont

/-- Contour integral `∫_s (γ' t / (γ t - z)) dt` along a `SmoothSeg`. -/
def SmoothSeg.logInt (s : SmoothSeg) (z : ℂ) : ℂ :=
  ∫ t in s.a..s.b, s.γ' t / (s.γ t - z)

set_option maxHeartbeats 1200000 in
/-- Exact exponential-ratio identity along a `SmoothSeg` avoiding `z`:
    `s.stop - z = (s.start - z) * Complex.exp (s.logInt z)`. -/
lemma SmoothSeg.exp_logInt_eq (s : SmoothSeg) {z : ℂ} (hz : z ∉ s.trace) :
    s.stop - z = (s.start - z) * Complex.exp (s.logInt z) := by
  have hne : ∀ t ∈ Set.Icc s.a s.b, s.γ t - z ≠ 0 := fun t ht h0 =>
    hz ⟨t, ht, sub_eq_zero.mp h0⟩
  let f : ℝ → ℂ := fun t => s.γ' t / (s.γ t - z)
  have hf_cont : ContinuousOn f (Set.Icc s.a s.b) :=
    s.hcont'.div (s.hcont.sub continuousOn_const) hne
  let I : ℝ → ℂ := fun t => ∫ τ in s.a..t, f τ
  have hI_cont : ContinuousOn I (Set.Icc s.a s.b) :=
    bar_continuousOn_primitive_interval s.hab hf_cont
  have hI_deriv : ∀ t ∈ Set.Ioo s.a s.b, HasDerivAt I (f t) t := by
    intro t ht
    have hmem : Set.Icc s.a s.b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hca : ContinuousAt f t := hf_cont.continuousAt hmem
    have hint : IntervalIntegrable f volume s.a t :=
      (hf_cont.mono (by rw [Set.uIcc_of_le ht.1.le]; exact Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint
      ((hf_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hca
  let H : ℝ → ℂ := fun t => (s.γ t - z) * Complex.exp (-I t)
  have hH_cont : ContinuousOn H (Set.Icc s.a s.b) :=
    (s.hcont.sub continuousOn_const).mul (Complex.continuous_exp.comp_continuousOn hI_cont.neg)
  have hH_deriv : ∀ t ∈ Set.Ioo s.a s.b, HasDerivAt H 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun τ => s.γ τ - z) (s.γ' t) t := (s.hderiv t ht).sub_const z
    have h2 : HasDerivAt (fun τ => Complex.exp (-I τ)) (Complex.exp (-I t) * (-f t)) t := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-I t)).comp t (hI_deriv t ht).fun_neg
    refine (h1.mul h2).congr_deriv ?_
    have hne_t : s.γ t - z ≠ 0 := hne t ⟨ht.1.le, ht.2.le⟩
    dsimp [f]; field_simp [hne_t]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.hab hH_cont hH_deriv
    (intervalIntegrable_const (μ := volume))
  simp only [intervalIntegral.integral_zero] at hftc
  have hHb_eq : H s.b = H s.a := sub_eq_zero.mp hftc.symm
  have hHa : H s.a = s.start - z := by simp [H, I, SmoothSeg.start]
  rw [hHa] at hHb_eq
  dsimp [H, I, SmoothSeg.stop, SmoothSeg.logInt] at hHb_eq ⊢
  calc s.γ s.b - z = ((s.γ s.b - z) * Complex.exp (-∫ t in s.a..s.b, f t)) * Complex.exp (∫ t in s.a..s.b, f t) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = (s.start - z) * Complex.exp (∫ t in s.a..s.b, f t) := by rw [hHb_eq]

/-- Continuity of `z ↦ s.logInt z` off `s.trace`. -/
lemma SmoothSeg.continuousOn_logInt (s : SmoothSeg) :
    ContinuousOn s.logInt s.traceᶜ := by
  intro z₀ hz₀
  have hopen : IsOpen s.traceᶜ := s.isCompact_trace.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz₀)
  have hsep : ∀ t ∈ Set.Icc s.a s.b, ∀ z ∈ Metric.ball z₀ (δ / 2), δ / 2 ≤ ‖s.γ t - z‖ := by
    intro t ht z hz
    have hge : δ ≤ dist (s.γ t) z₀ := by
      by_contra hlt; push_neg at hlt
      exact hball (Metric.mem_ball.mpr hlt) ⟨t, ht, rfl⟩
    have hlt : dist z z₀ < δ / 2 := Metric.mem_ball.mp hz
    have htri := dist_triangle (s.γ t) z z₀
    simp only [dist_eq_norm] at hge hlt htri; linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn s.hcont'
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM s.a ⟨le_rfl, s.hab⟩)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set L : ℝ := s.b - s.a
  have hL_nn : 0 ≤ L := sub_nonneg.mpr s.hab
  set C : ℝ := L * (M / (δ / 2) ^ 2) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ L * (M / (δ / 2) ^ 2) := mul_nonneg hL_nn (div_nonneg hM_nn (sq_nonneg _))
    linarith
  refine ⟨min (δ / 2) (ε / C), lt_min (half_pos hδ) (div_pos hε hC_pos), fun z _ hdist => ?_⟩
  have hz_ball : z ∈ Metric.ball z₀ (δ / 2) :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _))
  have hz0_ball : z₀ ∈ Metric.ball z₀ (δ / 2) := Metric.mem_ball_self (half_pos hδ)
  rw [dist_eq_norm]
  have hsub : s.logInt z - s.logInt z₀ =
      ∫ t in s.a..s.b, s.γ' t * (z - z₀) / ((s.γ t - z) * (s.γ t - z₀)) := by
    have hi1 : IntervalIntegrable (fun t => s.γ' t / (s.γ t - z)) volume s.a s.b :=
      ((s.hcont'.div (s.hcont.sub continuousOn_const) (fun t ht => norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep t ht z hz_ball)))).mono
        (by rw [Set.uIcc_of_le s.hab])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t => s.γ' t / (s.γ t - z₀)) volume s.a s.b :=
      ((s.hcont'.div (s.hcont.sub continuousOn_const) (fun t ht => norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep t ht z₀ hz0_ball)))).mono
        (by rw [Set.uIcc_of_le s.hab])).intervalIntegrable
    dsimp [SmoothSeg.logInt]
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le s.hab] at ht
    have hne1 : s.γ t - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep t ht z hz_ball))
    have hne2 : s.γ t - z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep t ht z₀ hz0_ball))
    field_simp [hne1, hne2]; ring
  rw [hsub]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := s.a) (b := s.b)
    (f := fun t => s.γ' t * (z - z₀) / ((s.γ t - z) * (s.γ t - z₀)))
    (C := (M / (δ / 2) ^ 2) * ‖z - z₀‖) (fun t ht => ?_)
  · rw [abs_of_nonneg hL_nn] at hbound
    have hdz : ‖z - z₀‖ < ε / C := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hdist (min_le_right _ _)
    have h1 : (M / (δ / 2) ^ 2) * ‖z - z₀‖ * L ≤ C * ‖z - z₀‖ := by
      dsimp [C]; nlinarith [norm_nonneg (z - z₀)]
    have h2 : C * ‖z - z₀‖ < ε := (lt_div_iff₀' hC_pos).mp hdz
    exact lt_of_le_of_lt (hbound.trans h1) h2
  · rw [Set.uIoc_of_le s.hab] at ht
    have hIcc : t ∈ Set.Icc s.a s.b := ⟨ht.1.le, ht.2⟩
    rw [norm_div, norm_mul, norm_mul]
    have hden : (δ / 2) ^ 2 ≤ ‖s.γ t - z‖ * ‖s.γ t - z₀‖ := by
      have h1 := hsep t hIcc z hz_ball
      have h2 := hsep t hIcc z₀ hz0_ball
      nlinarith [half_pos hδ]
    have hnum : ‖s.γ' t‖ * ‖z - z₀‖ ≤ M * ‖z - z₀‖ :=
      mul_le_mul_of_nonneg_right (hM t hIcc) (norm_nonneg _)
    calc ‖s.γ' t‖ * ‖z - z₀‖ / (‖s.γ t - z‖ * ‖s.γ t - z₀‖)
        ≤ M * ‖z - z₀‖ / (δ / 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos (half_pos hδ)) hden
      _ = M / (δ / 2) ^ 2 * ‖z - z₀‖ := by ring

/-- Chaining predicate for a finite list of `SmoothSeg`s from `p` to `q`. -/
def IsSmoothChain : ℂ → ℂ → List SmoothSeg → Prop
  | p, q, [] => p = q
  | p, q, s :: rest => s.start = p ∧ IsSmoothChain s.stop q rest

/-- Combined compact trace of a list of `SmoothSeg`s. -/
def chainTrace : List SmoothSeg → Set ℂ
  | [] => ∅
  | s :: rest => s.trace ∪ chainTrace rest

/-- Winding number `(2πi)⁻¹ ∑ ∫_s (γ'/ (γ - z))` of a list of `SmoothSeg`s. -/
def chainWind (L : List SmoothSeg) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (L.map (fun s => s.logInt z)).sum

lemma isCompact_chainTrace : ∀ L : List SmoothSeg, IsCompact (chainTrace L)
  | [] => isCompact_empty
  | s :: rest => s.isCompact_trace.union (isCompact_chainTrace rest)

lemma continuousOn_chainWind (L : List SmoothSeg) :
    ContinuousOn (chainWind L) (chainTrace L)ᶜ := by
  suffices h : ContinuousOn (fun z => (L.map (fun s => s.logInt z)).sum) (chainTrace L)ᶜ from
    continuousOn_const.mul h
  induction L with
  | nil => simp [continuousOn_const]
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, chainTrace, Set.compl_union]
    exact (s.continuousOn_logInt.mono Set.inter_subset_left).add (ih.mono Set.inter_subset_right)

/-- Telescoping exponential identity along a `SmoothSeg` chain avoiding `z`. -/
lemma isSmoothChain_exp_sum {p q : ℂ} {L : List SmoothSeg} (hc : IsSmoothChain p q L)
    {z : ℂ} (hz : z ∉ chainTrace L) :
    q - z = (p - z) * Complex.exp ((L.map (fun s => s.logInt z)).sum) := by
  induction L generalizing p with
  | nil =>
    simp only [IsSmoothChain] at hc
    subst hc; simp
  | cons s rest ih =>
    rcases hc with ⟨hs_start, hrest⟩
    have hz_s : z ∉ s.trace := fun h => hz (Or.inl h)
    have hz_r : z ∉ chainTrace rest := fun h => hz (Or.inr h)
    have h1 := s.exp_logInt_eq hz_s
    have h2 := ih hrest hz_r
    rw [hs_start] at h1
    simp only [List.map_cons, List.sum_cons, Complex.exp_add]
    rw [h2, h1]; ring

/-- **Integrality of Winding Number:** for any closed piecewise-`C¹` loop `L` and `z ∉ chainTrace L`,
    `chainWind L z` is an integer. -/
theorem chainWind_isInt {p : ℂ} {L : List SmoothSeg} (hclosed : IsSmoothChain p p L)
    {z : ℂ} (hz : z ∉ chainTrace L) :
    ∃ n : ℤ, chainWind L z = (n : ℂ) := by
  cases L with
  | nil => exact ⟨0, by simp [chainWind]⟩
  | cons s rest =>
    have hp_ne : p - z ≠ 0 := by
      intro h0
      have hstart : s.start = p := hclosed.1
      have hpz : p = z := sub_eq_zero.mp h0
      exact hz (Or.inl ⟨s.a, ⟨le_rfl, s.hab⟩, by rw [← SmoothSeg.start, hstart, hpz]⟩)
    have hexp := isSmoothChain_exp_sum hclosed hz
    have heq1 : Complex.exp (((s :: rest).map (fun seg => seg.logInt z)).sum) = 1 := by
      apply mul_left_cancel₀ hp_ne
      rw [mul_one]; exact hexp.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq1
    refine ⟨n, ?_⟩
    dsimp [chainWind]
    rw [hn]
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
    field_simp [h2piI]

/-- Any continuous `ℤ`-valued complex function on a preconnected set `K` is constant on `K`. -/
lemma chainWind_eq_const_of_isPreconnected {p : ℂ} {L : List SmoothSeg}
    (hclosed : IsSmoothChain p p L) {K : Set ℂ} (hK : IsPreconnected K)
    (hdisj : K ⊆ (chainTrace L)ᶜ) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K) :
    chainWind L z₁ = chainWind L z₂ := by
  let U : Set ℂ := {z : ℂ | ‖chainWind L z - chainWind L z₁‖ < 1 / 2}
  let V : Set ℂ := {z : ℂ | 1 / 2 < ‖chainWind L z - chainWind L z₁‖}
  have hcont : ContinuousOn (chainWind L) K := (continuousOn_chainWind L).mono hdisj
  -- Any two distinct integers differ by at least `1 > 1 / 2`!
  have hsep : ∀ z ∈ K, chainWind L z = chainWind L z₁ ∨ 1 ≤ ‖chainWind L z - chainWind L z₁‖ := by
    intro z hz
    obtain ⟨n, hn⟩ := chainWind_isInt hclosed (hdisj hz)
    obtain ⟨n₁, hn₁⟩ := chainWind_isInt hclosed (hdisj hz₁)
    rw [hn, hn₁]
    by_cases heq : n = n₁
    · left; rw [heq]
    · right
      have hsub : (n : ℂ) - (n₁ : ℂ) = ((n - n₁ : ℤ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_intCast]
      have hne : n - n₁ ≠ 0 := sub_ne_zero.mpr heq
      have hge1 : (1 : ℤ) ≤ |n - n₁| := Int.one_le_abs hne
      exact_mod_cast hge1
  have hU_open : IsOpen ((chainWind L) ⁻¹' Metric.ball (chainWind L z₁) (1 / 2) ∩ (chainTrace L)ᶜ) := by
    have h1 := (continuousOn_chainWind L).isOpen_inter_preimage
      (isCompact_chainTrace L).isClosed.isOpen_compl
      (Metric.isOpen_ball (x := chainWind L z₁) (ε := 1 / 2))
    simpa [Set.inter_comm] using h1
  have hV_open : IsOpen ((chainWind L) ⁻¹' (Metric.closedBall (chainWind L z₁) (1 / 2))ᶜ ∩ (chainTrace L)ᶜ) := by
    have h1 := (continuousOn_chainWind L).isOpen_inter_preimage
      (isCompact_chainTrace L).isClosed.isOpen_compl
      (Metric.isClosed_closedBall (x := chainWind L z₁) (ε := 1 / 2)).isOpen_compl
    simpa [Set.inter_comm] using h1
  have hcov : K ⊆ ((chainWind L) ⁻¹' Metric.ball (chainWind L z₁) (1 / 2) ∩ (chainTrace L)ᶜ) ∪
      ((chainWind L) ⁻¹' (Metric.closedBall (chainWind L z₁) (1 / 2))ᶜ ∩ (chainTrace L)ᶜ) := by
    intro z hz
    rcases hsep z hz with heq | hge1
    · left; exact ⟨by simp [Metric.mem_ball, dist_eq_norm, heq], hdisj hz⟩
    · right; exact ⟨by simp [Metric.mem_closedBall, dist_eq_norm]; linarith, hdisj hz⟩
  have hz₁_in : (K ∩ ((chainWind L) ⁻¹' Metric.ball (chainWind L z₁) (1 / 2) ∩ (chainTrace L)ᶜ)).Nonempty :=
    ⟨z₁, hz₁, by simp [Metric.mem_ball], hdisj hz₁⟩
  by_contra hne
  have hge1 : 1 ≤ ‖chainWind L z₂ - chainWind L z₁‖ := (hsep z₂ hz₂).resolve_left (Ne.symm hne)
  have hz₂_in : (K ∩ ((chainWind L) ⁻¹' (Metric.closedBall (chainWind L z₁) (1 / 2))ᶜ ∩ (chainTrace L)ᶜ)).Nonempty :=
    ⟨z₂, hz₂, by simp [Metric.mem_closedBall, dist_eq_norm]; linarith, hdisj hz₂⟩
  obtain ⟨z, _, ⟨hzU, _⟩, ⟨hzV, _⟩⟩ := hK _ _ hU_open hV_open hcov hz₁_in hz₂_in
  simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall] at hzU hzV
  exact hzV hzU.le

/-- Winding number vanishes on `{‖z‖ ≥ R_hi}` whenever the closed loop lies inside `ball 0 R_hi`. -/
lemma chainWind_eq_zero_of_norm_ge {p : ℂ} {L : List SmoothSeg} (hclosed : IsSmoothChain p p L)
    {R_hi : ℝ} (hR : 0 < R_hi) (hin : chainTrace L ⊆ Metric.ball 0 R_hi)
    {z : ℂ} (hz : R_hi ≤ ‖z‖) :
    chainWind L z = 0 := by
  have hdisj_out : {w : ℂ | R_hi ≤ ‖w‖} ⊆ (chainTrace L)ᶜ := fun w hw htr => by
    have hlt : ‖w‖ < R_hi := by simpa [Metric.mem_ball, dist_zero_right] using hin htr
    linarith [show R_hi ≤ ‖w‖ from hw]
  -- `{w : ℂ | R_hi ≤ ‖w‖}` is path-connected (hence preconnected): connect any `w` radially to `‖w‖`, then radially along `ℝ₊`.
  have hconn_out : IsPreconnected {w : ℂ | R_hi ≤ ‖w‖} := by
    let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
    have hφ_cont : Continuous φ :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have himg : φ '' (Set.Ici R_hi ×ˢ (Set.univ : Set ℝ)) = {w : ℂ | R_hi ≤ ‖w‖} := by
      ext w; constructor
      · rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
        show R_hi ≤ ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_trans hR.le hr),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr
      · intro hw
        refine ⟨(‖w‖, Complex.arg w), ⟨hw, Set.mem_univ _⟩, ?_⟩
        exact Complex.norm_mul_exp_arg_mul_I w
    rw [← himg]
    exact ((convex_Ici R_hi).prod convex_univ).isPreconnected.image φ hφ_cont.continuousOn
  -- Compute an explicit uniform upper bound on `‖chainWind L w‖` for large `‖w‖`!
  have hlen_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 2 * R_hi ≤ ‖w‖ →
      ‖(L.map (fun s => s.logInt w)).sum‖ ≤ M / (‖w‖ - R_hi) := by
    have hseg : ∀ s ∈ L, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 2 * R_hi ≤ ‖w‖ →
        ‖s.logInt w‖ ≤ C / (‖w‖ - R_hi) := by
      intro s hs
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn s.hcont'
      have hB_nn : 0 ≤ max B 0 := le_max_right _ _
      refine ⟨(s.b - s.a) * max B 0, mul_nonneg (sub_nonneg.mpr s.hab) hB_nn, fun w hw => ?_⟩
      have hden_pos : 0 < ‖w‖ - R_hi := by linarith
      have htr_sub : s.trace ⊆ Metric.ball 0 R_hi := by
        have hsub_tr : s.trace ⊆ chainTrace L := by
          clear hclosed hin hdisj_out hconn_out
          induction L with
          | nil => cases hs
          | cons hd tl ih =>
            rcases List.mem_cons.mp hs with rfl | htl
            · exact Set.subset_union_left
            · exact (ih htl).trans Set.subset_union_right
        exact hsub_tr.trans hin
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := s.a) (b := s.b)
        (f := fun t => s.γ' t / (s.γ t - w))
        (C := max B 0 / (‖w‖ - R_hi)) (fun t ht => ?_)
      · rw [abs_of_nonneg (sub_nonneg.mpr s.hab)] at hbd
        calc ‖s.logInt w‖ ≤ max B 0 / (‖w‖ - R_hi) * (s.b - s.a) := hbd
          _ = (s.b - s.a) * max B 0 / (‖w‖ - R_hi) := by ring
      · rw [Set.uIoc_of_le s.hab] at ht
        have hIcc : t ∈ Set.Icc s.a s.b := ⟨ht.1.le, ht.2⟩
        have hγ_lt : ‖s.γ t‖ < R_hi := by
          simpa [Metric.mem_ball, dist_zero_right] using htr_sub ⟨t, hIcc, rfl⟩
        have hsep : ‖w‖ - R_hi ≤ ‖s.γ t - w‖ := by
          have h1 := norm_sub_norm_le w (s.γ t)
          rw [norm_sub_rev] at h1; linarith
        rw [norm_div]
        exact div_le_div₀ hB_nn ((hB t hIcc).trans (le_max_left _ _)) hden_pos hsep
    choose C hC_nn hC_le using hseg
    -- Sum `C s hs` over `L.attach`!
    refine ⟨(L.attach.map (fun x => C x.1 x.2)).sum, ?_, fun w hw => ?_⟩
    · refine List.sum_nonneg (fun r hr => ?_)
      rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
      exact hC_nn x.1 x.2
    · have hnorm_sum : ‖(L.map (fun s => s.logInt w)).sum‖ ≤ (L.attach.map (fun x => ‖x.1.logInt w‖)).sum := by
        have hmap : L.map (fun s => s.logInt w) = L.attach.map (fun x => x.1.logInt w) := by
          rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
        rw [hmap]
        simpa [List.map_map, Function.comp_def] using bar_list_norm_sum_le (L.attach.map (fun x => x.1.logInt w))
      have hsum_le : (L.attach.map (fun x => ‖x.1.logInt w‖)).sum ≤
          (L.attach.map (fun x => C x.1 x.2 / (‖w‖ - R_hi))).sum := by
        have haux : ∀ l : List {s // s ∈ L}, (∀ x ∈ l, ‖x.1.logInt w‖ ≤ C x.1 x.2 / (‖w‖ - R_hi)) →
            (l.map (fun x => ‖x.1.logInt w‖)).sum ≤ (l.map (fun x => C x.1 x.2 / (‖w‖ - R_hi))).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hl x List.mem_cons_self) (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
        exact haux L.attach (fun x _ => hC_le x.1 x.2 w hw)
      have hsum_div : (L.attach.map (fun x => C x.1 x.2 / (‖w‖ - R_hi))).sum =
          (L.attach.map (fun x => C x.1 x.2)).sum / (‖w‖ - R_hi) := by
        clear hnorm_sum hsum_le
        induction L.attach with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_div]
      exact hnorm_sum.trans (hsum_le.trans_eq hsum_div)
  rcases hlen_bound with ⟨M, hM_nn, hM_le⟩
  set R_big : ℝ := max (2 * R_hi) (R_hi + M + 1)
  have hR_big_ge : 2 * R_hi ≤ R_big := le_max_left _ _
  have hR_big_ge2 : R_hi + M + 1 ≤ R_big := le_max_right _ _
  have hbig_mem : (R_big : ℂ) ∈ {w : ℂ | R_hi ≤ ‖w‖} := by
    show R_hi ≤ ‖(R_big : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hconst := chainWind_eq_const_of_isPreconnected hclosed hconn_out hdisj_out hz hbig_mem
  rw [hconst]
  obtain ⟨n, hn⟩ := chainWind_isInt hclosed (hdisj_out hbig_mem)
  have hnorm_lt : ‖chainWind L (R_big : ℂ)‖ < 1 := by
    dsimp [chainWind]
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hnorm_Rbig : ‖(R_big : ℂ)‖ = R_big := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h1 := hM_le (R_big : ℂ) (by rw [hnorm_Rbig]; exact hR_big_ge)
    rw [hnorm_Rbig] at h1
    have hfrac_le : M / (R_big - R_hi) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h2pi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc (2 * Real.pi)⁻¹ * ‖(L.map (fun s => s.logInt (R_big : ℂ))).sum‖
        ≤ (2 * Real.pi)⁻¹ * 1 := mul_le_mul_of_nonneg_left (h1.trans hfrac_le) (by positivity)
      _ < 1 := by rw [mul_one, inv_lt_one_iff₀]; exact Or.inr h2pi_gt
  rw [hn, Complex.norm_intCast] at hnorm_lt
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  rw [hn, hn0, Int.cast_zero]

/-- **Annulus Separation by Winding Number (Lemma 6.3(iii) core):**
    If a closed piecewise-`C¹` loop `L` lies strictly inside `{ρ < ‖s‖ < R_hi}` and has `chainWind L 0 ≠ 0`,
    then NO connected set `K ⊆ (chainTrace L)ᶜ` meets both `{‖s‖ ≤ ρ}` and `{R_hi ≤ ‖s‖}`. -/
theorem annulus_no_connected_crossing_of_wind_ne_zero {p : ℂ} {L : List SmoothSeg}
    (hclosed : IsSmoothChain p p L) {ρ R_hi : ℝ} (hρ : 0 < ρ) (hρR : ρ < R_hi)
    (hlo : ∀ z ∈ chainTrace L, ρ < ‖z‖) (hhi : ∀ z ∈ chainTrace L, ‖z‖ < R_hi)
    (hwind0 : chainWind L 0 ≠ 0)
    {K : Set ℂ} (hK : IsPreconnected K) (hdisj : K ⊆ (chainTrace L)ᶜ)
    {z_in z_out : ℂ} (hin : z_in ∈ K) (hout : z_out ∈ K)
    (hzin : ‖z_in‖ ≤ ρ) (hzout : R_hi ≤ ‖z_out‖) : False := by
  have hdisj_in : Metric.closedBall (0 : ℂ) ρ ⊆ (chainTrace L)ᶜ := fun w hw htr => by
    have hle : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    linarith [hlo w htr]
  have hwind_in : chainWind L z_in = chainWind L 0 :=
    chainWind_eq_const_of_isPreconnected hclosed (convex_closedBall (0 : ℂ) ρ).isPreconnected hdisj_in
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hzin) (Metric.mem_closedBall_self hρ.le)
  have hwind_out : chainWind L z_out = 0 :=
    chainWind_eq_zero_of_norm_ge hclosed (lt_trans hρ hρR)
      (fun w hw => by simpa [Metric.mem_ball, dist_zero_right] using hhi w hw) hzout
  have hwind_eq : chainWind L z_in = chainWind L z_out :=
    chainWind_eq_const_of_isPreconnected hclosed hK hdisj hin hout
  exact hwind0 (hwind_in.symm.trans (hwind_eq.trans hwind_out))

/-- Exact `logInt 0` along a `SmoothSeg` staying in `{Re s > 0}`: `Complex.log s.stop - Complex.log s.start`. -/
lemma SmoothSeg.logInt_zero_of_re_pos (s : SmoothSeg)
    (hre : ∀ t ∈ Set.Icc s.a s.b, 0 < (s.γ t).re) :
    s.logInt 0 = Complex.log s.stop - Complex.log s.start := by
  have hne : ∀ t ∈ Set.Icc s.a s.b, s.γ t ≠ 0 := fun t ht h0 => by
    have := hre t ht; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
  have hcont_log : ContinuousOn (fun t => Complex.log (s.γ t)) (Set.Icc s.a s.b) := fun t ht =>
    ((Complex.hasDerivAt_log (Or.inl (hre t ht))).continuousAt.comp_continuousWithinAt (s.hcont t ht))
  have hderiv_log : ∀ t ∈ Set.Ioo s.a s.b, HasDerivAt (fun τ => Complex.log (s.γ τ)) (s.γ' t / (s.γ t - 0)) t := by
    intro t ht
    have h1 := (Complex.hasDerivAt_log (Or.inl (hre t ⟨ht.1.le, ht.2.le⟩))).comp t (s.hderiv t ht)
    simpa [Function.comp_def, sub_zero, div_eq_mul_inv, mul_comm] using h1
  have hint : IntervalIntegrable (fun t => s.γ' t / (s.γ t - 0)) volume s.a s.b :=
    ((s.hcont'.div (s.hcont.sub continuousOn_const) (fun t ht => by simpa using hne t ht)).mono
      (by rw [Set.uIcc_of_le s.hab])).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.hab hcont_log hderiv_log hint

/-- Exact `logInt 0` along a `SmoothSeg` staying in `{Im s > 0}`:
    `Complex.log (-I * s.stop) - Complex.log (-I * s.start)`. -/
lemma SmoothSeg.logInt_zero_of_im_pos (s : SmoothSeg)
    (him : ∀ t ∈ Set.Icc s.a s.b, 0 < (s.γ t).im) :
    s.logInt 0 = Complex.log (-Complex.I * s.stop) - Complex.log (-Complex.I * s.start) := by
  have hre : ∀ t ∈ Set.Icc s.a s.b, 0 < (-Complex.I * s.γ t).re := fun t ht => by
    simpa using him t ht
  have hne : ∀ t ∈ Set.Icc s.a s.b, s.γ t ≠ 0 := fun t ht h0 => by
    have := him t ht; rw [h0, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hcont_log : ContinuousOn (fun t => Complex.log (-Complex.I * s.γ t)) (Set.Icc s.a s.b) := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun τ => -Complex.I * s.γ τ)
      (Complex.hasDerivAt_log (Or.inl (hre t ht))).continuousAt
      ((continuousOn_const.mul s.hcont) t ht)
  have hderiv_log : ∀ t ∈ Set.Ioo s.a s.b,
      HasDerivAt (fun τ => Complex.log (-Complex.I * s.γ τ)) (s.γ' t / (s.γ t - 0)) t := by
    intro t ht
    have h1 := (Complex.hasDerivAt_log (Or.inl (hre t ⟨ht.1.le, ht.2.le⟩))).comp t
      ((s.hderiv t ht).const_mul (-Complex.I))
    refine h1.congr_deriv ?_
    have hne_t : s.γ t ≠ 0 := hne t ⟨ht.1.le, ht.2.le⟩
    have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    field_simp [hne_t, hI]; ring
  have hint : IntervalIntegrable (fun t => s.γ' t / (s.γ t - 0)) volume s.a s.b :=
    ((s.hcont'.div (s.hcont.sub continuousOn_const) (fun t ht => by simpa using hne t ht)).mono
      (by rw [Set.uIcc_of_le s.hab])).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.hab hcont_log hderiv_log hint

/-- Exact `logInt 0` along a `SmoothSeg` staying in `{Im s < 0}`:
    `Complex.log (I * s.stop) - Complex.log (I * s.start)`. -/
lemma SmoothSeg.logInt_zero_of_im_neg (s : SmoothSeg)
    (him : ∀ t ∈ Set.Icc s.a s.b, (s.γ t).im < 0) :
    s.logInt 0 = Complex.log (Complex.I * s.stop) - Complex.log (Complex.I * s.start) := by
  have hre : ∀ t ∈ Set.Icc s.a s.b, 0 < (Complex.I * s.γ t).re := fun t ht => by
    have := him t ht; simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]; linarith
  have hne : ∀ t ∈ Set.Icc s.a s.b, s.γ t ≠ 0 := fun t ht h0 => by
    have := him t ht; rw [h0, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hcont_log : ContinuousOn (fun t => Complex.log (Complex.I * s.γ t)) (Set.Icc s.a s.b) := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun τ => Complex.I * s.γ τ)
      (Complex.hasDerivAt_log (Or.inl (hre t ht))).continuousAt
      ((continuousOn_const.mul s.hcont) t ht)
  have hderiv_log : ∀ t ∈ Set.Ioo s.a s.b,
      HasDerivAt (fun τ => Complex.log (Complex.I * s.γ τ)) (s.γ' t / (s.γ t - 0)) t := by
    intro t ht
    have h1 := (Complex.hasDerivAt_log (Or.inl (hre t ⟨ht.1.le, ht.2.le⟩))).comp t
      ((s.hderiv t ht).const_mul Complex.I)
    refine h1.congr_deriv ?_
    have hne_t : s.γ t ≠ 0 := hne t ⟨ht.1.le, ht.2.le⟩
    field_simp [hne_t, Complex.I_ne_zero]; ring
  have hint : IntervalIntegrable (fun t => s.γ' t / (s.γ t - 0)) volume s.a s.b :=
    ((s.hcont'.div (s.hcont.sub continuousOn_const) (fun t ht => by simpa using hne t ht)).mono
      (by rw [Set.uIcc_of_le s.hab])).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.hab hcont_log hderiv_log hint

/-- Radial segment `SmoothSeg` along angle `θ` from radius `r₁ > 0` to `r₂ > 0`. -/
def radialSeg (r₁ r₂ θ : ℝ) : SmoothSeg where
  a := 0
  b := 1
  hab := zero_le_one
  γ := fun t => (((1 - t) * r₁ + t * r₂ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  γ' := fun _ => ((r₂ - r₁ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  hcont := ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).continuousOn
  hderiv := fun t _ => by
    have h1 : HasDerivAt (fun τ : ℝ => (1 - τ) * r₁ + τ * r₂) (r₂ - r₁) t := by
      have ha := ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const r₁
      have hb := (hasDerivAt_id t).mul_const r₂
      exact (ha.fun_add hb).congr_deriv (by ring)
    exact (h1.ofReal_comp).mul_const _
  hcont' := continuousOn_const

lemma radialSeg_logInt_zero {r₁ r₂ θ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (radialSeg r₁ r₂ θ).logInt 0 = ((Real.log (r₂ / r₁) : ℝ) : ℂ) := by
  dsimp [SmoothSeg.logInt, radialSeg]
  have hlin_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - t) * r₁ + t * r₂ := fun t ht => by
    have hmin : min r₁ r₂ ≤ (1 - t) * r₁ + t * r₂ := by
      nlinarith [ht.1, ht.2, min_le_left r₁ r₂, min_le_right r₁ r₂]
    exact lt_of_lt_of_le (lt_min hr₁ hr₂) hmin
  have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ((r₂ - r₁ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
        ((((1 - t) * r₁ + t * r₂ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 0) =
      (((r₂ - r₁) / ((1 - t) * r₁ + t * r₂) : ℝ) : ℂ) := by
    intro t _
    rw [sub_zero, Complex.ofReal_div]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal]
  congr 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun t : ℝ => Real.log ((1 - t) * r₁ + t * r₂))
    (f' := fun t : ℝ => (r₂ - r₁) / ((1 - t) * r₁ + t * r₂))
    (fun t ht => ContinuousAt.comp_continuousWithinAt (g := Real.log) (f := fun τ : ℝ => (1 - τ) * r₁ + τ * r₂)
      (Real.continuousAt_log (hlin_pos t ht).ne') (by fun_prop))
    (fun t ht => by
      have h1 : HasDerivAt (fun τ : ℝ => (1 - τ) * r₁ + τ * r₂) (r₂ - r₁) t := by
        have ha := ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const r₁
        have hb := (hasDerivAt_id t).mul_const r₂
        exact (ha.fun_add hb).congr_deriv (by ring)
      have h2 : HasDerivAt (fun τ => Real.log ((1 - τ) * r₁ + τ * r₂)) (((1 - t) * r₁ + t * r₂)⁻¹ * (r₂ - r₁)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log (hlin_pos t ⟨ht.1.le, ht.2.le⟩).ne').comp t h1
      exact h2.congr_deriv (by rw [div_eq_inv_mul]))
    (((continuousOn_const.div (by fun_prop) (fun t ht => (hlin_pos t ht).ne')).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
  rw [hftc]; simp [Real.log_div hr₂.ne' hr₁.ne']

/-- Circular arc `SmoothSeg` of radius `r > 0` from angle `θ₁` to `θ₂` (`θ₁ ≤ θ₂`). -/
def arcSeg (r θ₁ θ₂ : ℝ) (hθ : θ₁ ≤ θ₂) : SmoothSeg where
  a := θ₁
  b := θ₂
  hab := hθ
  γ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  γ' := fun θ => (r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  hcont := (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn
  hderiv := fun θ _ => by
    have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.I) Complex.I θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
    have h2 : HasDerivAt (fun τ : ℝ => (r : ℂ) * Complex.exp ((τ : ℂ) * Complex.I))
        ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := by
      simpa [Function.comp_def] using ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ h1).const_mul (r : ℂ)
    exact h2.congr_deriv (by ring)
  hcont' := (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn

lemma arcSeg_logInt_zero {r θ₁ θ₂ : ℝ} (hr : 0 < r) (hθ : θ₁ ≤ θ₂) :
    (arcSeg r θ₁ θ₂ hθ).logInt 0 = ((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I := by
  dsimp [SmoothSeg.logInt, arcSeg]
  have hpt : ∀ θ ∈ Set.uIcc θ₁ θ₂,
      (r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) /
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 0) = Complex.I := by
    intro θ _
    rw [sub_zero]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hr_ne, hexp]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const, Complex.real_smul]

/-- **Exact Winding Number `= 1` for the 6-Piece Blocking Curve `𝒬` (Lemma 6.3(iii)):**
    Given `r, t_+, t_-, r_+, r_- > 0`, `δ ∈ (0, π/8)`, `δ_± ∈ (δ, 2 δ)`,
    a `SmoothSeg` `ℓ_+` in `{Im s > 0}` from `t_+ e^{i(π/2 - δ)}` to `r_+ e^{i(π/2 + δ_+)}`,
    and a `SmoothSeg` `ℓ_-rev` in `{Im s < 0}` from `r_- e^{-i(π/2 + δ_-)}` to `t_- e^{-i(π/2 - δ)}`,
    connecting them via the right-sector path in `{Re s > 0}`, the two rays, and the left arc of radius `r`
    produces a closed piecewise-`C¹` loop `𝒬` with **`chainWind 𝒬 0 = 1`**! -/
theorem blocking_loop_wind_zero_eq_one
    {r t_p t_m r_p r_m δ δ_p δ_m : ℝ}
    (hr : 0 < r) (ht_p : 0 < t_p) (ht_m : 0 < t_m) (hr_p : 0 < r_p) (hr_m : 0 < r_m)
    (hδ0 : 0 < δ) (hδ_hi : δ < Real.pi / 8)
    (hδp_lo : δ < δ_p) (hδp_hi : δ_p < 2 * δ)
    (hδm_lo : δ < δ_m) (hδm_hi : δ_m < 2 * δ)
    (segR : SmoothSeg)
    (hsegR_start : segR.start = (t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I))
    (hsegR_stop : segR.stop = (t_p : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))
    (hsegR_re : ∀ t ∈ Set.Icc segR.a segR.b, 0 < (segR.γ t).re)
    (segP : SmoothSeg)
    (hsegP_start : segP.start = (t_p : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))
    (hsegP_stop : segP.stop = (r_p : ℂ) * Complex.exp (((Real.pi / 2 + δ_p : ℝ) : ℂ) * Complex.I))
    (hsegP_im : ∀ t ∈ Set.Icc segP.a segP.b, 0 < (segP.γ t).im)
    (segM : SmoothSeg)
    (hsegM_start : segM.start = (r_m : ℂ) * Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I))
    (hsegM_stop : segM.stop = (t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I))
    (hsegM_im : ∀ t ∈ Set.Icc segM.a segM.b, (segM.γ t).im < 0) :
    let rayP := radialSeg r_p r (Real.pi / 2 + δ_p)
    let arcL := arcSeg r (Real.pi / 2 + δ_p) (3 * Real.pi / 2 - δ_m) (by linarith)
    let rayM := radialSeg r r_m (3 * Real.pi / 2 - δ_m)
    let Q : List SmoothSeg := [segR, segP, rayP, arcL, rayM, segM]
    IsSmoothChain segR.start segR.start Q ∧ chainWind Q 0 = 1 := by
  intro rayP arcL rayM Q
  -- Helper: `exp((3π/2 - δ_m) * I) = exp(-(π/2 + δ_m) * I)`!
  have hexp_shift : Complex.exp (((3 * Real.pi / 2 - δ_m : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I) := by
    have hdiff : ((3 * Real.pi / 2 - δ_m : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- Helper: `Complex.log (a * exp(θ * I)) = Real.log a + θ * I` for `a > 0` and `-π < θ ≤ π`!
  have hclog_polar : ∀ (a θ : ℝ), 0 < a → -Real.pi < θ → θ ≤ Real.pi →
      Complex.log ((a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = (Real.log a : ℂ) + (θ : ℂ) * Complex.I := by
    intro a θ ha hlo hhi
    have ha_eq : (a : ℂ) = Complex.exp (Real.log a : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log ha]
    rw [ha_eq, ← Complex.exp_add]
    exact Complex.log_exp (by simp [hlo]) (by simp [hhi])
  have hchain : IsSmoothChain segR.start segR.start Q := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsegR_stop, hsegP_start]
    · simp [rayP, radialSeg, SmoothSeg.start, hsegP_stop]
    · simp [rayP, arcL, radialSeg, arcSeg, SmoothSeg.start, SmoothSeg.stop]
    · simp [arcL, rayM, radialSeg, arcSeg, SmoothSeg.start, SmoothSeg.stop]
    · dsimp [rayM, radialSeg, SmoothSeg.stop]; rw [hsegM_start, hexp_shift]; simp
    · dsimp [IsSmoothChain]; rw [hsegM_stop, hsegR_start]
  refine ⟨hchain, ?_⟩
  -- Compute each of the 6 `logInt 0` integrals!
  have h1 : segR.logInt 0 = (Real.log (t_p / t_m) : ℂ) + ((Real.pi - 2 * δ : ℝ) : ℂ) * Complex.I := by
    rw [segR.logInt_zero_of_re_pos hsegR_re, hsegR_stop, hsegR_start,
      hclog_polar t_p (Real.pi / 2 - δ) ht_p (by linarith) (by linarith),
      hclog_polar t_m (-(Real.pi / 2 - δ)) ht_m (by linarith) (by linarith)]
    rw [Real.log_div ht_p.ne' ht_m.ne']; push_cast; ring
  have h2 : segP.logInt 0 = (Real.log (r_p / t_p) : ℂ) + ((δ + δ_p : ℝ) : ℂ) * Complex.I := by
    rw [segP.logInt_zero_of_im_pos hsegP_im, hsegP_stop, hsegP_start]
    have hmI : (-Complex.I : ℂ) = Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    have hstop : -Complex.I * ((r_p : ℂ) * Complex.exp (((Real.pi / 2 + δ_p : ℝ) : ℂ) * Complex.I)) =
        (r_p : ℂ) * Complex.exp ((δ_p : ℂ) * Complex.I) := by
      rw [hmI, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have hstart : -Complex.I * ((t_p : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) =
        (t_p : ℂ) * Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) := by
      rw [hmI, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hstop, hstart,
      hclog_polar r_p δ_p hr_p (by linarith) (by linarith),
      hclog_polar t_p (-δ) ht_p (by linarith) (by linarith),
      Real.log_div hr_p.ne' ht_p.ne']
    push_cast; ring
  have h3 : rayP.logInt 0 = (Real.log (r / r_p) : ℂ) := radialSeg_logInt_zero hr_p hr
  have h4 : arcL.logInt 0 = ((Real.pi - δ_p - δ_m : ℝ) : ℂ) * Complex.I := by
    rw [arcSeg_logInt_zero hr]; congr 1; push_cast; ring
  have h5 : rayM.logInt 0 = (Real.log (r_m / r) : ℂ) := radialSeg_logInt_zero hr hr_m
  have h6 : segM.logInt 0 = (Real.log (t_m / r_m) : ℂ) + ((δ + δ_m : ℝ) : ℂ) * Complex.I := by
    rw [segM.logInt_zero_of_im_neg hsegM_im, hsegM_stop, hsegM_start]
    have hpI : (Complex.I : ℂ) = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; rw [Complex.exp_pi_div_two_mul_I]
    have hstop : Complex.I * ((t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)) =
        (t_m : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) := by
      rw [show Complex.I * ((t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)) =
          (t_m : ℂ) * (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)) by rw [← hpI]; ring,
        ← Complex.exp_add]; congr 2; push_cast; ring
    have hstart : Complex.I * ((r_m : ℂ) * Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I)) =
        (r_m : ℂ) * Complex.exp (((-δ_m : ℝ) : ℂ) * Complex.I) := by
      rw [show Complex.I * ((r_m : ℂ) * Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I)) =
          (r_m : ℂ) * (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I)) by rw [← hpI]; ring,
        ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hstop, hstart,
      hclog_polar t_m δ ht_m (by linarith) (by linarith),
      hclog_polar r_m (-δ_m) hr_m (by linarith) (by linarith),
      Real.log_div ht_m.ne' hr_m.ne']
    push_cast; ring
  have hlog_sum : Real.log (t_p / t_m) + Real.log (r_p / t_p) + Real.log (r / r_p) +
      Real.log (r_m / r) + Real.log (t_m / r_m) = 0 := by
    rw [Real.log_div ht_p.ne' ht_m.ne', Real.log_div hr_p.ne' ht_p.ne', Real.log_div hr.ne' hr_p.ne',
      Real.log_div hr_m.ne' hr.ne', Real.log_div ht_m.ne' hr_m.ne']
    ring
  dsimp [chainWind, Q]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    h1, h2, h3, h4, h5, h6]
  have hsum_eq :
      ((Real.log (t_p / t_m) : ℂ) + ((Real.pi - 2 * δ : ℝ) : ℂ) * Complex.I) +
      (((Real.log (r_p / t_p) : ℂ) + ((δ + δ_p : ℝ) : ℂ) * Complex.I) +
      ((Real.log (r / r_p) : ℂ) +
      ((((Real.pi - δ_p - δ_m : ℝ) : ℂ) * Complex.I) +
      ((Real.log (r_m / r) : ℂ) +
      ((Real.log (t_m / r_m) : ℂ) + ((δ + δ_m : ℝ) : ℂ) * Complex.I))))) =
      2 * (Real.pi : ℂ) * Complex.I := by
    have hcast : ((Real.log (t_p / t_m) + Real.log (r_p / t_p) + Real.log (r / r_p) +
        Real.log (r_m / r) + Real.log (t_m / r_m) : ℝ) : ℂ) = 0 := by rw [hlog_sum, Complex.ofReal_zero]
    push_cast at hcast ⊢
    linear_combination hcast
  rw [hsum_eq]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  exact inv_mul_cancel₀ h2piI

/-! ### Part 2: Ascending & Descending Holomorphic Gradient-Flow Lifts (`F_s(γ(t)) = e^{-t} F_s(s₀)`) -/

/-- An ascending `∇g`-trajectory (`g = -log ‖F_s‖`) on `[0, T)` starting at `s₀` inside `B(0, R₀)`:
    a continuous lift of `t ↦ exp(-t) * F_s s₀` avoiding critical points of `F_s`. -/
def IsAscLift (F_s : ℂ → ℂ) (R₀ : ℝ) (s₀ : ℂ) (T : ℝ) (γ : ℝ → ℂ) : Prop :=
  0 < T ∧ γ 0 = s₀ ∧ ContinuousOn γ (Set.Ico 0 T) ∧
  ∀ t ∈ Set.Ico 0 T, γ t ∈ Metric.ball (0 : ℂ) R₀ ∧
    F_s (γ t) = Complex.exp (-(t : ℂ)) * F_s s₀ ∧ deriv F_s (γ t) ≠ 0

/-- Local holomorphic lift of `w ↦ exp(-w) * F_s s₁` near any non-critical point `s₁ ∈ B(0, R₀)`. -/
lemma ascLift_local_holomorphic {F_s : ℂ → ℂ} {R₀ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    {s₁ : ℂ} (hs₁ : s₁ ∈ Metric.ball (0 : ℂ) R₀) (hF₁ : F_s s₁ ≠ 0) (hd₁ : deriv F_s s₁ ≠ 0) :
    ∃ (ε : ℝ) (Φ : ℂ → ℂ), 0 < ε ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 ε) ∧
      Φ 0 = s₁ ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε,
        Φ w ∈ Metric.ball (0 : ℂ) R₀ ∧
        F_s (Φ w) = Complex.exp (-w) * F_s s₁ ∧
        deriv F_s (Φ w) ≠ 0 ∧
        HasDerivAt Φ (-F_s (Φ w) / deriv F_s (Φ w)) w) ∧
      ∃ η > 0, Metric.ball s₁ η ⊆ Metric.ball (0 : ℂ) R₀ ∧
        ∀ s ∈ Metric.ball s₁ η, ∀ w ∈ Metric.ball (0 : ℂ) ε,
          F_s s = Complex.exp (-w) * F_s s₁ → s = Φ w := by
  have hF_an : AnalyticAt ℂ F_s s₁ :=
    (hF_diff.analyticOnNhd Metric.isOpen_ball) s₁ hs₁
  set loc : ℂ → ℂ := hF_an.hasStrictDerivAt.localInverse F_s (deriv F_s s₁) s₁ hd₁
  have hloc_an : AnalyticAt ℂ loc (F_s s₁) := hF_an.analyticAt_localInverse hd₁
  have hloc_val : loc (F_s s₁) = s₁ := by
    have h := HasStrictFDerivAt.localInverse_apply_image
      (hF_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hd₁)
    simpa [loc] using h
  have hright : ∀ᶠ u in 𝓝 (F_s s₁), F_s (loc u) = u :=
    HasStrictDerivAt.eventually_right_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hd₁)
  have hleft : ∀ᶠ s in 𝓝 s₁, loc (F_s s) = s :=
    HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hd₁)
  have hloc_diff : ∀ᶠ u in 𝓝 (F_s s₁), DifferentiableAt ℂ loc u :=
    hloc_an.eventually_analyticAt.mono (fun u hu => hu.differentiableAt)
  have hloc_in : ∀ᶠ u in 𝓝 (F_s s₁), loc u ∈ Metric.ball (0 : ℂ) R₀ :=
    hloc_an.continuousAt.eventually (by rw [hloc_val]; exact Metric.isOpen_ball.mem_nhds hs₁)
  have hd_cont : ContinuousAt (deriv F_s) s₁ :=
    (hF_an.deriv).continuousAt
  have hloc_dne : ∀ᶠ u in 𝓝 (F_s s₁), deriv F_s (loc u) ≠ 0 :=
    hloc_an.continuousAt.eventually (by rw [hloc_val]; exact hd_cont.eventually_ne hd₁)
  let target : ℂ → ℂ := fun w => Complex.exp (-w) * F_s s₁
  have htarget0 : target 0 = F_s s₁ := by simp [target]
  have htarget_cont : ContinuousAt target 0 :=
    ((Complex.continuous_exp.comp continuous_neg).mul continuous_const).continuousAt
  have hev_u : ∀ᶠ u in 𝓝 (F_s s₁),
      DifferentiableAt ℂ loc u ∧ loc u ∈ Metric.ball (0 : ℂ) R₀ ∧
      F_s (loc u) = u ∧ deriv F_s (loc u) ≠ 0 :=
    hloc_diff.and (hloc_in.and (hright.and hloc_dne))
  have hev_w : ∀ᶠ w in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ loc (target w) ∧ loc (target w) ∈ Metric.ball (0 : ℂ) R₀ ∧
      F_s (loc (target w)) = target w ∧ deriv F_s (loc (target w)) ≠ 0 := by
    rw [← htarget0] at hev_u
    exact htarget_cont.eventually hev_u
  obtain ⟨ε, hε, hball_w⟩ := Metric.eventually_nhds_iff_ball.mp hev_w
  obtain ⟨η, hη, hball_s⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hs₁) hleft)
  let Φ : ℂ → ℂ := fun w => loc (target w)
  refine ⟨ε, Φ, hε, ?_, ?_, ?_, η, hη, fun s hs => (hball_s s hs).1, fun s hs w hw hFs => ?_⟩
  · intro w hw
    have ht_d : DifferentiableAt ℂ target w :=
      ((Complex.differentiable_exp.comp differentiable_neg).mul (differentiable_const _)) w
    exact ((hball_w w hw).1.comp w ht_d).differentiableWithinAt
  · simp [Φ, target, hloc_val]
  · intro w hw
    rcases hball_w w hw with ⟨hld, hlin, hlinv, hldne⟩
    refine ⟨hlin, hlinv, hldne, ?_⟩
    have ht_d : HasDerivAt target (-target w) w := by
      have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-Complex.exp (-w)) w := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_id w).neg
      simpa [target] using h1.mul_const (F_s s₁)
    have hΦ_d : HasDerivAt Φ (deriv Φ w) w :=
      (hld.comp w (((Complex.differentiable_exp.comp differentiable_neg).mul (differentiable_const _)) w)).hasDerivAt
    have hF_d : HasDerivAt F_s (deriv F_s (Φ w)) (Φ w) :=
      (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hlin)).hasDerivAt
    have hcomp : HasDerivAt (fun z => F_s (Φ z)) (deriv F_s (Φ w) * deriv Φ w) w :=
      hF_d.comp w hΦ_d
    have heq_t : HasDerivAt (fun z => F_s (Φ z)) (-target w) w := by
      refine ht_d.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
      exact (hball_w z hz).2.2.1
    have hmul : deriv F_s (Φ w) * deriv Φ w = -target w := hcomp.unique heq_t
    have hderiv_val : deriv Φ w = -F_s (Φ w) / deriv F_s (Φ w) := by
      rw [hlinv, eq_div_iff hldne, mul_comm]; exact hmul
    rwa [hderiv_val] at hΦ_d
  · have hl := (hball_s s hs).2
    rw [← hl, hFs]


/-- Uniqueness of ascending lifts starting at the same point `s₀`: any two lifts agree on `[0, min T₁ T₂)`. -/
lemma ascLift_unique {F_s : ℂ → ℂ} {R₀ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    {s₀ : ℂ} (hF₀ : F_s s₀ ≠ 0) {T₁ T₂ : ℝ} {γ₁ γ₂ : ℝ → ℂ}
    (h₁ : IsAscLift F_s R₀ s₀ T₁ γ₁) (h₂ : IsAscLift F_s R₀ s₀ T₂ γ₂) :
    ∀ t ∈ Set.Ico 0 (min T₁ T₂), γ₁ t = γ₂ t := by
  set T : ℝ := min T₁ T₂
  have hT_pos : 0 < T := lt_min h₁.1 h₂.1
  have hsub₁ : Set.Ico 0 T ⊆ Set.Ico 0 T₁ := Set.Ico_subset_Ico_right (min_le_left _ _)
  have hsub₂ : Set.Ico 0 T ⊆ Set.Ico 0 T₂ := Set.Ico_subset_Ico_right (min_le_right _ _)
  let A : Set ℝ := {t ∈ Set.Ico 0 T | γ₁ t = γ₂ t}
  let B : Set ℝ := {t ∈ Set.Ico 0 T | γ₁ t ≠ γ₂ t}
  -- Show `A` and `B` are relatively open in `Ico 0 T` (i.e. `A = Ico 0 T ∩ U` and `B = Ico 0 T ∩ V` with `U, V` open)!
  have hA_open : ∃ U : Set ℝ, IsOpen U ∧ A = Set.Ico 0 T ∩ U := by
    have hloc : ∀ t ∈ A, ∃ δ > 0, Set.Ico 0 T ∩ Metric.ball t δ ⊆ A := by
      intro t ⟨ht, heq⟩
      have ht₁ : t ∈ Set.Ico 0 T₁ := hsub₁ ht
      have hspec₁ := h₁.2.2.2 t ht₁
      have hF_t : F_s (γ₁ t) ≠ 0 := by
        rw [hspec₁.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hF₀
      obtain ⟨ε, Φ, hε, _, _, _, η, hη, _, huniq⟩ :=
        ascLift_local_holomorphic hF_diff hspec₁.1 hF_t hspec₁.2.2
      have hc₁ := (h₁.2.2.1.mono hsub₁) t ht
      have hc₂ := (h₂.2.2.1.mono hsub₂) t ht
      rw [Metric.continuousWithinAt_iff] at hc₁ hc₂
      obtain ⟨δ₁, hδ₁, hball₁⟩ := hc₁ η hη
      obtain ⟨δ₂, hδ₂, hball₂⟩ := hc₂ η hη
      refine ⟨min ε (min δ₁ δ₂), lt_min hε (lt_min hδ₁ hδ₂), fun τ ⟨hτ, hτ_ball⟩ => ?_⟩
      refine ⟨hτ, ?_⟩
      have hdist : dist τ t < min ε (min δ₁ δ₂) := Metric.mem_ball.mp hτ_ball
      have h1_mem : γ₁ τ ∈ Metric.ball (γ₁ t) η :=
        Metric.mem_ball.mpr (hball₁ hτ (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))))
      have h2_mem : γ₂ τ ∈ Metric.ball (γ₁ t) η := by
        rw [heq]; exact Metric.mem_ball.mpr (hball₂ hτ (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))))
      have hw_mem : ((τ - t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        simpa [Real.dist_eq] using lt_of_lt_of_le hdist (min_le_left _ _)
      have hF1 : F_s (γ₁ τ) = Complex.exp (-((τ - t : ℝ) : ℂ)) * F_s (γ₁ t) := by
        rw [(h₁.2.2.2 τ (hsub₁ hτ)).2.1, hspec₁.2.1, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hF2 : F_s (γ₂ τ) = Complex.exp (-((τ - t : ℝ) : ℂ)) * F_s (γ₁ t) := by
        rw [(h₂.2.2.2 τ (hsub₂ hτ)).2.1, hspec₁.2.1, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [huniq (γ₁ τ) h1_mem _ hw_mem hF1, huniq (γ₂ τ) h2_mem _ hw_mem hF2]
    choose δ hδ hsub_ball using hloc
    refine ⟨⋃ t : A, Metric.ball t.1 (δ t.1 t.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
    ext τ; constructor
    · intro hτ; exact ⟨hτ.1, Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hδ τ hτ)⟩⟩
    · rintro ⟨hτ, hU⟩
      rcases Set.mem_iUnion.mp hU with ⟨⟨t, ht⟩, hball⟩
      exact hsub_ball t ht ⟨hτ, hball⟩
  have hB_open : ∃ V : Set ℝ, IsOpen V ∧ B = Set.Ico 0 T ∩ V := by
    have hloc : ∀ t ∈ B, ∃ δ > 0, Set.Ico 0 T ∩ Metric.ball t δ ⊆ B := by
      intro t ⟨ht, hne⟩
      have hd_pos : 0 < dist (γ₁ t) (γ₂ t) := dist_pos.mpr hne
      have hc₁ := (h₁.2.2.1.mono hsub₁) t ht
      have hc₂ := (h₂.2.2.1.mono hsub₂) t ht
      rw [Metric.continuousWithinAt_iff] at hc₁ hc₂
      obtain ⟨δ₁, hδ₁, hball₁⟩ := hc₁ (dist (γ₁ t) (γ₂ t) / 3) (by positivity)
      obtain ⟨δ₂, hδ₂, hball₂⟩ := hc₂ (dist (γ₁ t) (γ₂ t) / 3) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ ⟨hτ, hτ_ball⟩ => ⟨hτ, fun heq => ?_⟩⟩
      have hdist : dist τ t < min δ₁ δ₂ := Metric.mem_ball.mp hτ_ball
      have h1 := hball₁ hτ (lt_of_lt_of_le hdist (min_le_left _ _))
      have h2 := hball₂ hτ (lt_of_lt_of_le hdist (min_le_right _ _))
      have htri := dist_triangle (γ₁ t) (γ₁ τ) (γ₂ t)
      rw [dist_comm (γ₁ t) (γ₁ τ), heq] at htri
      rw [heq] at h1
      linarith
    choose δ hδ hsub_ball using hloc
    refine ⟨⋃ t : B, Metric.ball t.1 (δ t.1 t.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
    ext τ; constructor
    · intro hτ; exact ⟨hτ.1, Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hδ τ hτ)⟩⟩
    · rintro ⟨hτ, hV⟩
      rcases Set.mem_iUnion.mp hV with ⟨⟨t, ht⟩, hball⟩
      exact hsub_ball t ht ⟨hτ, hball⟩
  rcases hA_open with ⟨U, hU, hAU⟩
  rcases hB_open with ⟨V, hV, hBV⟩
  intro t ht
  by_contra hne
  have hcov : Set.Ico 0 T ⊆ U ∪ V := fun τ hτ => by
    by_cases h : γ₁ τ = γ₂ τ
    · left; exact (hAU ▸ ⟨hτ, h⟩ : τ ∈ Set.Ico 0 T ∩ U).2
    · right; exact (hBV ▸ ⟨hτ, h⟩ : τ ∈ Set.Ico 0 T ∩ V).2
  have h0A : (0 : ℝ) ∈ Set.Ico 0 T ∩ U := by
    rw [← hAU]; exact ⟨⟨le_rfl, hT_pos⟩, h₁.2.1.trans h₂.2.1.symm⟩
  have htB : t ∈ Set.Ico 0 T ∩ V := by
    rw [← hBV]; exact ⟨ht, hne⟩
  obtain ⟨τ, hτI, hτU, hτV⟩ := isPreconnected_Ico U V hU hV hcov ⟨0, h0A⟩ ⟨t, htB⟩
  have h1 : γ₁ τ = γ₂ τ := (hAU.symm ▸ ⟨hτI, hτU⟩ : τ ∈ A).2
  have h2 : γ₁ τ ≠ γ₂ τ := (hBV.symm ▸ ⟨hτI, hτV⟩ : τ ∈ B).2
  exact h2 h1

/-- Every ascending lift `γ` is differentiable on `(0, T)` with exact ODE `γ'(t) = -F_s(γ(t)) / F_s'(γ(t))`. -/
lemma ascLift_hasDerivAt {F_s : ℂ → ℂ} {R₀ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    {s₀ : ℂ} (hF₀ : F_s s₀ ≠ 0) {T : ℝ} {γ : ℝ → ℂ}
    (hγ : IsAscLift F_s R₀ s₀ T γ) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt γ (-F_s (γ t) / deriv F_s (γ t)) t := by
  have ht_Ico : t ∈ Set.Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hspec := hγ.2.2.2 t ht_Ico
  have hFt : F_s (γ t) ≠ 0 := by rw [hspec.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hF₀
  obtain ⟨ε, Φ, hε, _, _, hΦ_prop, η, hη, _, huniq⟩ :=
    ascLift_local_holomorphic hF_diff hspec.1 hFt hspec.2.2
  have hc : ContinuousAt γ t := hγ.2.2.1.continuousAt (Ico_mem_nhds ht.1 ht.2)
  have hev_mem : ∀ᶠ τ in 𝓝 t, τ ∈ Set.Ico 0 T ∧ γ τ ∈ Metric.ball (γ t) η ∧
      ((τ - t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
    have h1 : ∀ᶠ τ in 𝓝 t, τ ∈ Set.Ico 0 T := Ico_mem_nhds ht.1 ht.2
    have h2 : ∀ᶠ τ in 𝓝 t, γ τ ∈ Metric.ball (γ t) η := hc.eventually (Metric.ball_mem_nhds _ hη)
    have h3 : ∀ᶠ τ in 𝓝 t, ((τ - t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
      have hcont : ContinuousAt (fun τ : ℝ => ((τ - t : ℝ) : ℂ)) t :=
        (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt
      exact hcont.eventually (by dsimp only; rw [sub_self, Complex.ofReal_zero]; exact Metric.ball_mem_nhds (0 : ℂ) hε)
    exact h1.and (h2.and h3)
  have hev_eq : γ =ᶠ[𝓝 t] fun τ : ℝ => Φ ((τ - t : ℝ) : ℂ) := by
    filter_upwards [hev_mem] with τ ⟨hτ_Ico, hτ_ball, hw_ball⟩
    have hFτ : F_s (γ τ) = Complex.exp (-((τ - t : ℝ) : ℂ)) * F_s (γ t) := by
      rw [(hγ.2.2.2 τ hτ_Ico).2.1, hspec.2.1, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    exact huniq (γ τ) hτ_ball _ hw_ball hFτ
  have hΦ_d0 : HasDerivAt Φ (-F_s (γ t) / deriv F_s (γ t)) 0 := by
    have h1 := (hΦ_prop 0 (Metric.mem_ball_self hε)).2.2.2
    have h0 : Φ 0 = γ t := by
      have := huniq (γ t) (Metric.mem_ball_self hη) 0 (Metric.mem_ball_self hε) (by simp)
      exact this.symm
    rwa [h0] at h1
  have hΦ_d0' : HasDerivAt Φ (-F_s (γ t) / deriv F_s (γ t)) ((t - t : ℝ) : ℂ) := by
    simpa [sub_self] using hΦ_d0
  have hlin : HasDerivAt (fun τ : ℝ => ((τ - t : ℝ) : ℂ)) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const t).ofReal_comp
  have hcomp : HasDerivAt (fun τ : ℝ => Φ ((τ - t : ℝ) : ℂ)) (-F_s (γ t) / deriv F_s (γ t)) t := by
    refine ((hΦ_d0'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin).congr_deriv ?_
    change (1 : ℂ) * (-F_s (γ t) / deriv F_s (γ t)) = _; rw [one_mul]
  exact hcomp.congr_of_eventuallyEq hev_eq

/-- Topology lemma: if a continuous curve `γ` on `[0, T)` stays in a compact set `K` and every
    cluster point along `𝓝[<] T` lies in a finite set `E : Finset ℂ`, then `γ(t) → p` as `t ↑ T`
    for a SINGLE `p ∈ E`. -/
lemma tendsto_of_finite_cluster_nhdsLT {T : ℝ} (hT : 0 < T) {γ : ℝ → ℂ}
    (hcont : ContinuousOn γ (Set.Ico 0 T)) {K : Set ℂ} (hK : IsCompact K)
    (hmaps : ∀ t ∈ Set.Ico 0 T, γ t ∈ K) (E : Finset ℂ)
    (hclust : ∀ p ∈ K, MapClusterPt p (𝓝[<] T) γ → p ∈ E) :
    ∃ p ∈ E, Tendsto γ (𝓝[<] T) (𝓝 p) := by
  have hne_f : (𝓝[<] T).NeBot := nhdsWithin_Iio_neBot (le_refl T)
  -- First, for every `ε > 0`, `γ t` eventually lies in `⋃ p ∈ E, ball p ε`!
  have hev_union : ∀ ε > 0, ∀ᶠ t in 𝓝[<] T, ∃ p ∈ E, γ t ∈ Metric.ball p ε := by
    intro ε hε
    by_contra hnot
    -- Then `K' := K \ ⋃ p ∈ E, ball p ε` is compact and `γ` hits `K'` cofinally along `𝓝[<] T`!
    let U : Set ℂ := ⋃ p ∈ (E : Set ℂ), Metric.ball p ε
    have hU_open : IsOpen U := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
    have hK'_comp : IsCompact (K \ U) := hK.diff hU_open
    have hfreq : ∃ᶠ t in 𝓝[<] T, γ t ∈ K \ U := by
      have h1 : ∃ᶠ t in 𝓝[<] T, ¬ (∃ p ∈ E, γ t ∈ Metric.ball p ε) :=
        Filter.not_eventually.mp hnot
      have hmem0 : ∀ᶠ t in 𝓝[<] T, t ∈ Set.Ico 0 T := Ico_mem_nhdsLT hT
      exact (h1.and_eventually hmem0).mono (fun t ⟨hnt, ht⟩ =>
        ⟨hmaps t ht, fun hU => by
          rcases Set.mem_iUnion₂.mp hU with ⟨p, hp, hball⟩
          exact hnt ⟨p, hp, hball⟩⟩)
    obtain ⟨p, hp_mem, hp_clust⟩ := bar_isCompact_exists_mapClusterPt_of_frequently hK'_comp hfreq
    have hpE : p ∈ E := hclust p hp_mem.1 hp_clust
    exact hp_mem.2 (Set.mem_iUnion₂.mpr ⟨p, hpE, Metric.mem_ball_self hε⟩)
  -- Pick `δ > 0` separating all distinct points of `E`!
  have hE_ne : E.Nonempty := by
    obtain ⟨t, ht⟩ := ((hev_union 1 one_pos).and (Ico_mem_nhdsLT hT)).exists
    rcases ht.1 with ⟨p, hp, _⟩; exact ⟨p, hp⟩
  let pairs := (E ×ˢ E).filter (fun pq => pq.1 ≠ pq.2)
  set δ : ℝ := if hne : pairs.Nonempty then
    (pairs.inf' hne (fun pq => dist pq.1 pq.2)) / 3 else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hne
    · have hlt : 0 < pairs.inf' hne (fun pq => dist pq.1 pq.2) := by
        rw [Finset.lt_inf'_iff]; intro pq hpq
        exact dist_pos.mpr (Finset.mem_filter.mp hpq).2
      linarith
    · exact one_pos
  have hdisj : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → Disjoint (Metric.ball p δ) (Metric.ball q δ) := by
    intro p hp q hq hne
    have hmem : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩
    have hne_p : pairs.Nonempty := ⟨(p, q), hmem⟩
    have hle : 3 * δ ≤ dist p q := by
      have h1 := Finset.inf'_le (f := fun pq : ℂ × ℂ => dist pq.1 pq.2) hmem
      dsimp [δ]; rw [dif_pos hne_p]; linarith
    rw [Set.disjoint_left]
    intro x hxp hxq
    have htri := dist_triangle p x q
    rw [dist_comm p x] at htri
    linarith [Metric.mem_ball.mp hxp, Metric.mem_ball.mp hxq]
  -- For `t` in some `Ioo t₀ T` (`0 ≤ t₀ < T`), `γ '' Ioo t₀ T` lies in `⋃ p ∈ E, ball p δ`!
  obtain ⟨t₀, ht₀_lt, ht₀_cov⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT).mp
    ((hev_union δ hδ_pos).and (Ico_mem_nhdsLT hT))
  set a₀ : ℝ := max 0 t₀
  have ha₀_lt : a₀ < T := max_lt hT ht₀_lt
  have ha₀_cov : ∀ t ∈ Set.Ioo a₀ T, (∃ p ∈ E, γ t ∈ Metric.ball p δ) ∧ t ∈ Set.Ico 0 T :=
    fun t ht => ht₀_cov ⟨lt_of_le_of_lt (le_max_right _ _) ht.1, ht.2⟩
  have hmid : (a₀ + T) / 2 ∈ Set.Ioo a₀ T := ⟨by linarith, by linarith⟩
  rcases (ha₀_cov _ hmid).1 with ⟨p₀, hp₀E, hp₀_mid⟩
  -- Connectedness of `Ioo a₀ T` forces ALL `t ∈ Ioo a₀ T` to have `γ t ∈ ball p₀ δ`!
  have hall_p₀ : ∀ t ∈ Set.Ioo a₀ T, γ t ∈ Metric.ball p₀ δ := by
    let U := γ ⁻¹' Metric.ball p₀ δ
    let V := γ ⁻¹' (⋃ q ∈ (E.erase p₀ : Set ℂ), Metric.ball q δ)
    have hU_open : IsOpen (Set.Ioo a₀ T ∩ U) :=
      (hcont.mono (fun t ht => (ha₀_cov t ht).2)).isOpen_inter_preimage isOpen_Ioo Metric.isOpen_ball
    have hV_open : IsOpen (Set.Ioo a₀ T ∩ V) :=
      (hcont.mono (fun t ht => (ha₀_cov t ht).2)).isOpen_inter_preimage isOpen_Ioo
        (isOpen_biUnion (fun _ _ => Metric.isOpen_ball))
    intro t ht
    by_contra hnot
    have htV : t ∈ Set.Ioo a₀ T ∩ V := by
      rcases (ha₀_cov t ht).1 with ⟨q, hqE, hq_ball⟩
      have hqne : q ≠ p₀ := fun heq => hnot (heq ▸ hq_ball)
      exact ⟨ht, Set.mem_iUnion₂.mpr ⟨q, Finset.mem_erase.mpr ⟨hqne, hqE⟩, hq_ball⟩⟩
    have hcov : Set.Ioo a₀ T ⊆ (Set.Ioo a₀ T ∩ U) ∪ (Set.Ioo a₀ T ∩ V) := by
      intro τ hτ
      rcases (ha₀_cov τ hτ).1 with ⟨q, hqE, hq_ball⟩
      by_cases hqp : q = p₀
      · left; exact ⟨hτ, show γ τ ∈ Metric.ball p₀ δ by rwa [← hqp]⟩
      · right; exact ⟨hτ, Set.mem_iUnion₂.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hqE⟩, hq_ball⟩⟩
    obtain ⟨τ, _, ⟨_, hτU⟩, ⟨_, hτV⟩⟩ :=
      isPreconnected_Ioo _ _ hU_open hV_open hcov ⟨(a₀ + T) / 2, hmid, hmid, hp₀_mid⟩ ⟨t, ht, htV⟩
    rcases Set.mem_iUnion₂.mp hτV with ⟨q, hq_er, hq_ball⟩
    have ⟨hqne, hqE⟩ := Finset.mem_erase.mp hq_er
    exact Set.disjoint_left.mp (hdisj p₀ hp₀E q hqE hqne.symm) hτU hq_ball
  refine ⟨p₀, hp₀E, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  have hmin : 0 < min ε δ := lt_min hε hδ_pos
  filter_upwards [hev_union (min ε δ) hmin, Ioo_mem_nhdsLT ha₀_lt] with t ⟨q, hqE, hq_ball⟩ ht_Ioo
  have hp₀_ball := hall_p₀ t ht_Ioo
  have hqp : q = p₀ := by
    by_contra hne
    have hq_δ : γ t ∈ Metric.ball q δ := Metric.ball_subset_ball (min_le_right _ _) hq_ball
    exact Set.disjoint_left.mp (hdisj p₀ hp₀E q hqE (Ne.symm hne)) hp₀_ball hq_δ
  rw [hqp] at hq_ball
  exact lt_of_lt_of_le (Metric.mem_ball.mp hq_ball) (min_le_left _ _)

/-- Twin topology lemma along `atTop` (`[0, ∞)`): if `γ : [0, ∞) → K` is continuous into compact `K`
    and every cluster point along `atTop` lies in finite `E`, then `γ(t) → p` as `t → ∞` for a single `p ∈ E`. -/
lemma tendsto_of_finite_cluster_atTop {γ : ℝ → ℂ}
    (hcont : ContinuousOn γ (Set.Ici 0)) {K : Set ℂ} (hK : IsCompact K)
    (hmaps : ∀ t ≥ 0, γ t ∈ K) (E : Finset ℂ)
    (hclust : ∀ p ∈ K, MapClusterPt p atTop γ → p ∈ E) :
    ∃ p ∈ E, Tendsto γ atTop (𝓝 p) := by
  have hev_union : ∀ ε > 0, ∀ᶠ t in atTop, ∃ p ∈ E, γ t ∈ Metric.ball p ε := by
    intro ε hε
    by_contra hnot
    let U : Set ℂ := ⋃ p ∈ (E : Set ℂ), Metric.ball p ε
    have hK'_comp : IsCompact (K \ U) := hK.diff (isOpen_biUnion (fun _ _ => Metric.isOpen_ball))
    have hfreq : ∃ᶠ t in atTop, γ t ∈ K \ U := by
      have h1 := Filter.not_eventually.mp hnot
      exact (h1.and_eventually (Filter.eventually_ge_atTop (0 : ℝ))).mono (fun t ⟨hnt, ht⟩ =>
        ⟨hmaps t ht, fun hU => by
          rcases Set.mem_iUnion₂.mp hU with ⟨p, hp, hball⟩
          exact hnt ⟨p, hp, hball⟩⟩)
    obtain ⟨p, hp_mem, hp_clust⟩ := bar_isCompact_exists_mapClusterPt_of_frequently hK'_comp hfreq
    exact hp_mem.2 (Set.mem_iUnion₂.mpr ⟨p, hclust p hp_mem.1 hp_clust, Metric.mem_ball_self hε⟩)
  have hE_ne : E.Nonempty := by
    obtain ⟨_, p, hp, _⟩ := (hev_union 1 one_pos).exists
    exact ⟨p, hp⟩
  let pairs := (E ×ˢ E).filter (fun pq => pq.1 ≠ pq.2)
  set δ : ℝ := if hne : pairs.Nonempty then
    (pairs.inf' hne (fun pq => dist pq.1 pq.2)) / 3 else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hne
    · have hlt : 0 < pairs.inf' hne (fun pq => dist pq.1 pq.2) := by
        rw [Finset.lt_inf'_iff]; intro pq hpq; exact dist_pos.mpr (Finset.mem_filter.mp hpq).2
      linarith
    · exact one_pos
  have hdisj : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → Disjoint (Metric.ball p δ) (Metric.ball q δ) := by
    intro p hp q hq hne
    have hmem : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩
    have hne_p : pairs.Nonempty := ⟨(p, q), hmem⟩
    have hle : 3 * δ ≤ dist p q := by
      have h1 := Finset.inf'_le (f := fun pq : ℂ × ℂ => dist pq.1 pq.2) hmem
      dsimp [δ]; rw [dif_pos hne_p]; linarith
    rw [Set.disjoint_left]; intro x hxp hxq
    have htri := dist_triangle p x q; rw [dist_comm p x] at htri
    linarith [Metric.mem_ball.mp hxp, Metric.mem_ball.mp hxq]
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hev_union δ hδ_pos)
  set a₀ : ℝ := max 0 t₀
  rcases ht₀ (a₀ + 1) (by linarith [le_max_right (0 : ℝ) t₀]) with ⟨p₀, hp₀E, hp₀_at⟩
  have hall_p₀ : ∀ t ∈ Set.Ioi a₀, γ t ∈ Metric.ball p₀ δ := by
    let U := γ ⁻¹' Metric.ball p₀ δ
    let V := γ ⁻¹' (⋃ q ∈ (E.erase p₀ : Set ℂ), Metric.ball q δ)
    have hsub : Set.Ioi a₀ ⊆ Set.Ici 0 := fun t ht => le_trans (le_max_left _ _) (Set.mem_Ioi.mp ht).le
    have hU_open : IsOpen (Set.Ioi a₀ ∩ U) :=
      (hcont.mono hsub).isOpen_inter_preimage isOpen_Ioi Metric.isOpen_ball
    have hV_open : IsOpen (Set.Ioi a₀ ∩ V) :=
      (hcont.mono hsub).isOpen_inter_preimage isOpen_Ioi (isOpen_biUnion (fun _ _ => Metric.isOpen_ball))
    intro t ht
    by_contra hnot
    rcases ht₀ t (le_trans (le_max_right _ _) (Set.mem_Ioi.mp ht).le) with ⟨q, hqE, hq_ball⟩
    have hqne : q ≠ p₀ := fun heq => hnot (heq ▸ hq_ball)
    have hcov : Set.Ioi a₀ ⊆ (Set.Ioi a₀ ∩ U) ∪ (Set.Ioi a₀ ∩ V) := by
      intro τ hτ
      rcases ht₀ τ (le_trans (le_max_right _ _) (Set.mem_Ioi.mp hτ).le) with ⟨q', hq'E, hq'_ball⟩
      by_cases hqp : q' = p₀
      · left; exact ⟨hτ, show γ τ ∈ Metric.ball p₀ δ by rwa [← hqp]⟩
      · right; exact ⟨hτ, Set.mem_iUnion₂.mpr ⟨q', Finset.mem_erase.mpr ⟨hqp, hq'E⟩, hq'_ball⟩⟩
    obtain ⟨τ, _, ⟨_, hτU⟩, ⟨_, hτV⟩⟩ :=
      isPreconnected_Ioi _ _ hU_open hV_open hcov
        ⟨a₀ + 1, by simp, by simp, hp₀_at⟩
        ⟨t, ht, ht, Set.mem_iUnion₂.mpr ⟨q, Finset.mem_erase.mpr ⟨hqne, hqE⟩, hq_ball⟩⟩
    rcases Set.mem_iUnion₂.mp hτV with ⟨q', hq'_er, hq'_ball⟩
    have ⟨hq'ne, hq'E⟩ := Finset.mem_erase.mp hq'_er
    exact Set.disjoint_left.mp (hdisj p₀ hp₀E q' hq'E hq'ne.symm) hτU hq'_ball
  refine ⟨p₀, hp₀E, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  filter_upwards [hev_union (min ε δ) (lt_min hε hδ_pos), Filter.eventually_gt_atTop a₀] with t ⟨q, hqE, hq_ball⟩ ht
  have hp₀_ball := hall_p₀ t ht
  have hqp : q = p₀ := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj p₀ hp₀E q hqE (Ne.symm hne)) hp₀_ball
      (Metric.ball_subset_ball (min_le_right _ _) hq_ball)
  rw [hqp] at hq_ball
  exact lt_of_lt_of_le (Metric.mem_ball.mp hq_ball) (min_le_left _ _)

/-- **Existence & Trichotomy of the Maximal Ascending Lift (`∇g`-trajectory):**
    For holomorphic `F_s` on `B(0, R₀)` with finitely many zeros and critical points in `B(0, R₀)`,
    every non-critical `s₀ ∈ B(0, R₀)` (`F_s s₀ ≠ 0`, `deriv F_s s₀ ≠ 0`) admits a unique maximal
    ascending lift `(T_max : ENNReal, γ : ℝ → ℂ)` (`0 < T_max`) obeying the exact trichotomy:
    (1) exits every compact ball `closedBall 0 r` (`r < R₀`), OR
    (2) `T_max < ⊤` and `γ(t) → s_crit` (`deriv F_s s_crit = 0`, `F_s s_crit = exp(-T_max.toReal) * F_s s₀`), OR
    (3) `T_max = ⊤` and `γ(t) → q` (`F_s q = 0`). -/
theorem maximal_ascLift_trichotomy {F_s : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hzeros_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | F_s z = 0}.Finite)
    (hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite)
    {s₀ : ℂ} (hs₀ : s₀ ∈ Metric.ball (0 : ℂ) R₀) (hF₀ : F_s s₀ ≠ 0) (hd₀ : deriv F_s s₀ ≠ 0) :
    ∃ (T_max : ENNReal) (γ : ℝ → ℂ),
      0 < T_max ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ T_max → IsAscLift F_s R₀ s₀ T γ) ∧
      (∀ T : ℝ, ∀ γ' : ℝ → ℂ, IsAscLift F_s R₀ s₀ T γ' → ENNReal.ofReal T ≤ T_max ∧ ∀ t ∈ Set.Ico 0 T, γ' t = γ t) ∧
      ((∀ r < R₀, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < T_max ∧ r < ‖γ t‖) ∨
       (∃ (T₀ : ℝ) (s_crit : ℂ), T_max = ENNReal.ofReal T₀ ∧ 0 < T₀ ∧
          s_crit ∈ Metric.ball (0 : ℂ) R₀ ∧ deriv F_s s_crit = 0 ∧
          F_s s_crit = Complex.exp (-(T₀ : ℂ)) * F_s s₀ ∧
          Tendsto γ (𝓝[<] T₀) (𝓝 s_crit)) ∨
       (T_max = ⊤ ∧ ∃ q ∈ Metric.ball (0 : ℂ) R₀, F_s q = 0 ∧ Tendsto γ atTop (𝓝 q))) := by
  let S : Set ENNReal := {e : ENNReal | ∃ (T : ℝ) (γ : ℝ → ℂ), e = ENNReal.ofReal T ∧ IsAscLift F_s R₀ s₀ T γ}
  set T_max : ENNReal := sSup S
  -- Local holomorphic lift yields `0 < T_max`:
  obtain ⟨ε₀, Φ₀, hε₀, hΦ₀_d, hΦ₀_0, hΦ₀_prop, _⟩ := ascLift_local_holomorphic hF_diff hs₀ hF₀ hd₀
  have hlift₀ : IsAscLift F_s R₀ s₀ ε₀ (fun t => Φ₀ (t : ℂ)) := by
    refine ⟨hε₀, by simp [hΦ₀_0], ?_, fun t ht => ?_⟩
    · refine hΦ₀_d.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => ?_)
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    · have hw : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε₀ := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
      rcases hΦ₀_prop (t : ℂ) hw with ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, h3⟩
  have hTmax_pos : 0 < T_max :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε₀) (le_sSup ⟨ε₀, fun t => Φ₀ (t : ℂ), rfl, hlift₀⟩)
  -- Define canonical maximal curve `γ t`: pick any lift covering `t` if `ENNReal.ofReal t < T_max`, else `s₀`.
  have hex_at : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T_max →
      ∃ (T : ℝ) (γ' : ℝ → ℂ), t < T ∧ IsAscLift F_s R₀ s₀ T γ' := by
    intro t ht hlt
    obtain ⟨e, ⟨T, γ', rfl, hlift⟩, he_gt⟩ := lt_sSup_iff.mp hlt
    have htT : t < T := (ENNReal.ofReal_lt_ofReal_iff hlift.1).mp he_gt
    exact ⟨T, γ', htT, hlift⟩
  let γ : ℝ → ℂ := fun t =>
    if h : 0 ≤ t ∧ ENNReal.ofReal t < T_max then
      (hex_at t h.1 h.2).choose_spec.choose t
    else s₀
  have hγ_eq_any : ∀ (T : ℝ) (γ' : ℝ → ℂ), IsAscLift F_s R₀ s₀ T γ' →
      ∀ t ∈ Set.Ico 0 T, γ' t = γ t := by
    intro T γ' hlift t ht
    have hlt : ENNReal.ofReal t < T_max :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hlift.1).mpr ht.2) (le_sSup ⟨T, γ', rfl, hlift⟩)
    have hcond : 0 ≤ t ∧ ENNReal.ofReal t < T_max := ⟨ht.1, hlt⟩
    dsimp [γ]
    rw [dif_pos hcond]
    set T₁ := (hex_at t hcond.1 hcond.2).choose
    set γ₁ := (hex_at t hcond.1 hcond.2).choose_spec.choose
    have hspec₁ := (hex_at t hcond.1 hcond.2).choose_spec.choose_spec
    exact ascLift_unique hF_diff hF₀ hlift hspec₁.2 t ⟨ht.1, lt_min ht.2 hspec₁.1⟩
  have hγ_lift : ∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ T_max → IsAscLift F_s R₀ s₀ T γ := by
    intro T hT hle
    refine ⟨hT, ?_, ?_, ?_⟩
    · have h0 := hγ_eq_any ε₀ (fun t => Φ₀ (t : ℂ)) hlift₀ 0 ⟨le_rfl, hε₀⟩
      simpa [hΦ₀_0] using h0.symm
    · intro t ht
      have hlt : ENNReal.ofReal t < T_max :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2) hle
      obtain ⟨T₁, γ₁, htT₁, hlift₁⟩ := hex_at t ht.1 hlt
      have heq_on : Set.EqOn γ γ₁ (Set.Ico 0 (min T T₁)) := fun τ hτ =>
        (hγ_eq_any T₁ γ₁ hlift₁ τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩).symm
      have hmin_gt : t < min T T₁ := lt_min ht.2 htT₁
      have hnh : Set.Ico 0 (min T T₁) ∈ 𝓝[Set.Ico 0 T] t := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Iio (min T T₁), isOpen_Iio, hmin_gt, fun τ ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
      have hc₁ : ContinuousWithinAt γ₁ (Set.Ico 0 T) t :=
        (hlift₁.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_right T T₁))).continuousWithinAt
          ⟨ht.1, hmin_gt⟩ |>.mono_of_mem_nhdsWithin hnh
      exact hc₁.congr_of_eventuallyEq (Filter.eventually_of_mem hnh heq_on) (heq_on ⟨ht.1, hmin_gt⟩)
    · intro t ht
      have hlt : ENNReal.ofReal t < T_max :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2) hle
      obtain ⟨T₁, γ₁, htT₁, hlift₁⟩ := hex_at t ht.1 hlt
      have heq := hγ_eq_any T₁ γ₁ hlift₁ t ⟨ht.1, htT₁⟩
      rw [← heq]
      exact hlift₁.2.2.2 t ⟨ht.1, htT₁⟩
  have hγ_univ : ∀ (T : ℝ) (γ' : ℝ → ℂ), IsAscLift F_s R₀ s₀ T γ' →
      ENNReal.ofReal T ≤ T_max ∧ ∀ t ∈ Set.Ico 0 T, γ' t = γ t := fun T γ' hlift =>
    ⟨le_sSup ⟨T, γ', rfl, hlift⟩, hγ_eq_any T γ' hlift⟩
  refine ⟨T_max, γ, hTmax_pos, hγ_lift, hγ_univ, ?_⟩
  -- Prove the trichotomy!
  by_cases hesc : ∀ r < R₀, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < T_max ∧ r < ‖γ t‖
  · exact Or.inl hesc
  · right
    push_neg at hesc
    rcases hesc with ⟨r, hr_lt, hstay⟩
    set r' : ℝ := max r 0
    have hr'_nn : 0 ≤ r' := le_max_right _ _
    have hr'_lt : r' < R₀ := max_lt hr_lt hR₀
    have hK_sub : Metric.closedBall (0 : ℂ) r' ⊆ Metric.ball (0 : ℂ) R₀ :=
      Metric.closedBall_subset_ball hr'_lt
    have hstay_K : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T_max → γ t ∈ Metric.closedBall (0 : ℂ) r' := by
      intro t ht hlt
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hstay t ht hlt).trans (le_max_left _ _)
    by_cases htop : T_max = ⊤
    · -- Case 3: `T_max = ⊤` → `γ(t) → q` for a zero `q ∈ B(0, R₀)`!
      right
      refine ⟨htop, ?_⟩
      have hcont_Ici : ContinuousOn γ (Set.Ici 0) := by
        intro t ht
        have hlift_t := hγ_lift (t + 1) (by linarith [Set.mem_Ici.mp ht]) (by rw [htop]; exact le_top)
        have hnh : Set.Ico 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t, fun τ ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
        exact (hlift_t.2.2.1 t ⟨Set.mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hnh
      have hmaps_Ici : ∀ t ≥ 0, γ t ∈ Metric.closedBall (0 : ℂ) r' := fun t ht =>
        hstay_K t ht (by rw [htop]; exact ENNReal.ofReal_lt_top)
      let E : Finset ℂ := hzeros_fin.toFinset
      have hclust : ∀ p ∈ Metric.closedBall (0 : ℂ) r', MapClusterPt p atTop γ → p ∈ E := by
        intro p hp hcp
        rw [Set.Finite.mem_toFinset]
        refine ⟨hK_sub hp, ?_⟩
        -- `F_s (γ t) = exp(-t) * F_s s₀ → 0` as `t → ∞`, while `F_s` is continuous at `p`!
        have hFc : ContinuousAt F_s p := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hK_sub hp))
        have hF_tend : Tendsto (fun t : ℝ => F_s (γ t)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ)) * F_s s₀) atTop (𝓝 0) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            have hreal : Tendsto (fun t : ℝ => Real.exp (-t) * ‖F_s s₀‖) atTop (𝓝 0) := by
              simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖F_s s₀‖)
            filter_upwards [hreal.eventually (Iio_mem_nhds hε)] with t ht
            rw [dist_zero_right, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
            exact ht
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
          exact ((hγ_lift (t + 1) (by linarith) (by rw [htop]; exact le_top)).2.2.2 t ⟨ht, by linarith⟩).2.1.symm
        have hcp_F : MapClusterPt (F_s p) atTop (fun t => F_s (γ t)) :=
          hcp.map hFc tendsto_id
        -- Cleanly: `MapClusterPt (F_s p) atTop (F_s ∘ γ)` and `Tendsto (F_s ∘ γ) atTop (𝓝 0)` imply `F_s p = 0`!
        by_contra hne
        have hsep := t2_separation hne
        rcases hsep with ⟨U, V, hU, hV, hpU, h0V, hUV⟩
        have hev : ∀ᶠ t in atTop, F_s (γ t) ∈ V := hF_tend.eventually (hV.mem_nhds h0V)
        have hfreq : ∃ᶠ t in atTop, F_s (γ t) ∈ U := bar_mapClusterPt_frequently hcp_F (hU.mem_nhds hpU)
        obtain ⟨t, htU, htV⟩ := (hfreq.and_eventually hev).exists
        exact Set.disjoint_left.mp hUV htU htV
      obtain ⟨q, hqE, hq_tend⟩ := tendsto_of_finite_cluster_atTop hcont_Ici (isCompact_closedBall 0 r') hmaps_Ici E hclust
      rw [Set.Finite.mem_toFinset] at hqE
      exact ⟨q, hqE.1, hqE.2, hq_tend⟩
    · -- Case 2: `T_max < ⊤` → `γ(t) → s_crit` with `deriv F_s s_crit = 0`!
      left
      set T₀ : ℝ := T_max.toReal
      have hT₀_pos : 0 < T₀ := ENNReal.toReal_pos hTmax_pos.ne' htop
      have hTmax_eq : T_max = ENNReal.ofReal T₀ := (ENNReal.ofReal_toReal htop).symm
      have hlift_T₀ : IsAscLift F_s R₀ s₀ T₀ γ := hγ_lift T₀ hT₀_pos (le_of_eq hTmax_eq.symm)
      have hmaps_T₀ : ∀ t ∈ Set.Ico 0 T₀, γ t ∈ Metric.closedBall (0 : ℂ) r' := fun t ht =>
        hstay_K t ht.1 (by rw [hTmax_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mpr ht.2)
      let E : Finset ℂ := hcrits_fin.toFinset
      have hclust_crit : ∀ p ∈ Metric.closedBall (0 : ℂ) r', MapClusterPt p (𝓝[<] T₀) γ →
          p ∈ E ∧ F_s p = Complex.exp (-(T₀ : ℂ)) * F_s s₀ := by
        intro p hp hcp
        have hp_ball : p ∈ Metric.ball (0 : ℂ) R₀ := hK_sub hp
        have hFc : ContinuousAt F_s p := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hp_ball)
        have hF_tend : Tendsto (fun t : ℝ => F_s (γ t)) (𝓝[<] T₀) (𝓝 (Complex.exp (-(T₀ : ℂ)) * F_s s₀)) := by
          have h1 : Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ)) * F_s s₀) (𝓝[<] T₀)
              (𝓝 (Complex.exp (-(T₀ : ℂ)) * F_s s₀)) :=
            (((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).mul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          refine h1.congr' ?_
          filter_upwards [Ico_mem_nhdsLT hT₀_pos] with t ht
          exact (hlift_T₀.2.2.2 t ht).2.1.symm
        have hFp_eq : F_s p = Complex.exp (-(T₀ : ℂ)) * F_s s₀ := by
          have hcp_F : MapClusterPt (F_s p) (𝓝[<] T₀) (fun t => F_s (γ t)) := hcp.map hFc tendsto_id
          by_contra hne
          rcases t2_separation hne with ⟨U, V, hU, hV, hpU, h0V, hUV⟩
          obtain ⟨t, htU, htV⟩ := ((bar_mapClusterPt_frequently hcp_F (hU.mem_nhds hpU)).and_eventually
            (hF_tend.eventually (hV.mem_nhds h0V))).exists
          exact Set.disjoint_left.mp hUV htU htV
        refine ⟨?_, hFp_eq⟩
        rw [Set.Finite.mem_toFinset]
        refine ⟨hp_ball, ?_⟩
        -- If `deriv F_s p ≠ 0`, extend `γ` strictly past `T₀`, contradicting maximality of `T_max`!
        by_contra hd_ne
        have hFp_ne : F_s p ≠ 0 := by rw [hFp_eq]; exact mul_ne_zero (Complex.exp_ne_zero _) hF₀
        obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, η, hη, _, huniq⟩ :=
          ascLift_local_holomorphic hF_diff hp_ball hFp_ne hd_ne
        have hfreq_ball : ∃ᶠ t in 𝓝[<] T₀, γ t ∈ Metric.ball p η := bar_mapClusterPt_frequently hcp (Metric.ball_mem_nhds p hη)
        have hev_near : ∀ᶠ t in 𝓝[<] T₀, t ∈ Set.Ioo (max 0 (T₀ - ε / 2)) T₀ :=
          Ioo_mem_nhdsLT (max_lt hT₀_pos (by linarith))
        obtain ⟨t₁, ht₁_ball, ht₁_Ioo⟩ := (hfreq_ball.and_eventually hev_near).exists
        have ht₁_pos : 0 < t₁ := lt_of_le_of_lt (le_max_left _ _) ht₁_Ioo.1
        have ht₁_lo : T₀ - ε / 2 < t₁ := lt_of_le_of_lt (le_max_right _ _) ht₁_Ioo.1
        have ht₁_lt : t₁ < T₀ := ht₁_Ioo.2
        -- At `t₁`, `γ t₁ = Φ (t₁ - T₀)`!
        have hw₁ : ((t₁ - T₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith
        have hF_t₁ : F_s (γ t₁) = Complex.exp (-((t₁ - T₀ : ℝ) : ℂ)) * F_s p := by
          rw [(hlift_T₀.2.2.2 t₁ ⟨ht₁_pos.le, ht₁_lt⟩).2.1, hFp_eq, ← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        have hγ_t₁_eq : γ t₁ = Φ ((t₁ - T₀ : ℝ) : ℂ) := huniq (γ t₁) ht₁_ball _ hw₁ hF_t₁
        -- Glue `γ` on `[0, t₁)` with `t ↦ Φ (t - T₀)` on `[t₁, T₀ + ε / 2)`!
        let γ_ext : ℝ → ℂ := fun t => if t < t₁ then γ t else Φ ((t - T₀ : ℝ) : ℂ)
        have hlift_ext : IsAscLift F_s R₀ s₀ (T₀ + ε / 2) γ_ext := by
          refine ⟨by linarith, by simp [γ_ext, ht₁_pos, hlift_T₀.2.1], ?_, ?_⟩
          · -- `ContinuousOn γ_ext (Ico 0 (T₀ + ε / 2))`!
            have hc1 : ContinuousOn γ (Set.Icc 0 t₁) :=
              hlift_T₀.2.2.1.mono (fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 ht₁_lt⟩)
            have hc2 : ContinuousOn (fun τ : ℝ => Φ ((τ - T₀ : ℝ) : ℂ)) (Set.Ico t₁ (T₀ + ε / 2)) :=
              hΦ_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
                (fun τ hτ => by
                  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                  constructor <;> linarith [hτ.1, hτ.2])
            intro t ht
            by_cases hlt : t < t₁
            · have hnh : Set.Ico 0 t₁ ∈ 𝓝[Set.Ico 0 (T₀ + ε / 2)] t := by
                rw [mem_nhdsWithin]
                exact ⟨Set.Iio t₁, isOpen_Iio, hlt, fun τ ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
              have hc := (hc1.mono Set.Ico_subset_Icc_self t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin hnh
              exact hc.congr_of_eventuallyEq (Filter.eventually_of_mem hnh (fun τ hτ => by simp [γ_ext, hτ.2]))
                (by simp [γ_ext, hlt])
            · by_cases heq : t = t₁
              · subst t
                rw [Metric.continuousWithinAt_iff]
                intro δ hδ
                have hcL := Metric.continuousWithinAt_iff.mp (hc1 t₁ ⟨ht₁_pos.le, le_rfl⟩) δ hδ
                have hcR := Metric.continuousWithinAt_iff.mp (hc2 t₁ ⟨le_rfl, by linarith⟩) δ hδ
                rcases hcL with ⟨δ₁, hδ₁, hL⟩
                rcases hcR with ⟨δ₂, hδ₂, hR⟩
                refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist => ?_⟩
                simp only [γ_ext, lt_irrefl, ite_false]
                by_cases hτ_lt : τ < t₁
                · rw [if_pos hτ_lt, ← hγ_t₁_eq]
                  exact hL ⟨hτ.1, hτ_lt.le⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
                · rw [if_neg hτ_lt]
                  exact hR ⟨not_lt.mp hτ_lt, hτ.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
              · have hgt : t₁ < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                have hnh : Set.Ico t₁ (T₀ + ε / 2) ∈ 𝓝[Set.Ico 0 (T₀ + ε / 2)] t := by
                  rw [mem_nhdsWithin]
                  exact ⟨Set.Ioi t₁, isOpen_Ioi, hgt, fun τ ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
                have hc := (hc2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnh
                exact hc.congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnh (fun τ hτ => by simp [γ_ext, not_lt.mpr hτ.1]))
                  (by simp [γ_ext, hlt])
          · intro t ht
            dsimp [γ_ext]
            split_ifs with hlt
            · exact hlift_T₀.2.2.2 t ⟨ht.1, lt_trans hlt ht₁_lt⟩
            · have hge : t₁ ≤ t := not_lt.mp hlt
              have hw : ((t - T₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                constructor <;> linarith [ht.2]
              rcases hΦ_prop _ hw with ⟨h1, h2, h3, _⟩
              refine ⟨h1, ?_, h3⟩
              rw [h2, hFp_eq, ← mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
        have hle_ext : ENNReal.ofReal (T₀ + ε / 2) ≤ T_max := le_sSup ⟨T₀ + ε / 2, γ_ext, rfl, hlift_ext⟩
        rw [hTmax_eq, ENNReal.ofReal_le_ofReal_iff hT₀_pos.le] at hle_ext
        linarith
      obtain ⟨s_crit, hsc_E, hsc_tend⟩ := tendsto_of_finite_cluster_nhdsLT hT₀_pos hlift_T₀.2.2.1
        (isCompact_closedBall 0 r') hmaps_T₀ E (fun p hp hcp => (hclust_crit p hp hcp).1)
      have hsc_inK : s_crit ∈ Metric.closedBall (0 : ℂ) r' :=
        isClosed_closedBall.mem_of_tendsto hsc_tend
          (Filter.eventually_of_mem (Ico_mem_nhdsLT hT₀_pos) hmaps_T₀)
      have hsc_cp : MapClusterPt s_crit (𝓝[<] T₀) γ := hsc_tend.mapClusterPt
      have hsc_F := (hclust_crit s_crit hsc_inK hsc_cp).2
      rw [Set.Finite.mem_toFinset] at hsc_E
      exact ⟨T₀, s_crit, hTmax_eq, hT₀_pos, hsc_E.1, hsc_E.2, hsc_F, hsc_tend⟩


end DualSmale.Proofs
end
end




