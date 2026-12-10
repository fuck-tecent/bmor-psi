import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Gap1D

/-!
# The gap inequality on the fundamental domain: setup and the cusp strip

Part of the formalization of Lemma 5.4 and Theorem 5.5 of `soft_route/gap_and_operator.md`.
Everything is stated in Euclidean coordinates on `ℝ × ℝ` with two-dimensional Lebesgue
measure and explicit weights `1 / y ^ 2`.

* `gapF`  : the fundamental domain `|x| ≤ 1/2, x^2 + y^2 ≥ 1, y > 0`.
* `gapC`  : the cusp strip `|x| ≤ 1/2, y ≥ 1`.
* `gapF1` : the bottom piece `F` minus `C`.
* `gapR`  : the rectangle `[-1/2, 1/2] × [1/2, ∞)` on which regularity is assumed.
* `GapHyp f fx fy M` : the standing hypotheses (see the structure).
* `gapMean f y` : the mean over `x ∈ [-1/2, 1/2]` of `f x y`.
* `gapVar f y` : the integral over `x` of `‖f x y - gapMean f y‖ ^ 2`.

Main results of this file: `gap2d_cusp` (the strip inequality, Steps 1 and 2 of the proof
of Theorem 5.5) and `gap2d_trace` (the trace bound at `y = 1` used in Step 4).
-/

open MeasureTheory Set Filter Topology

namespace DISoft

/-! ## Sets and hypotheses -/

/-- The standard fundamental domain of `SL2(Z)` in Euclidean coordinates. -/
noncomputable def gapF : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 / 2 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ 0 < p.2}

/-- The cusp strip. -/
noncomputable def gapC : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 / 2 ∧ 1 ≤ p.2}

/-- The bottom piece `F \ C`. -/
noncomputable def gapF1 : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 / 2 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ 0 < p.2 ∧ p.2 < 1}

/-- The closed half-strip on which the regularity hypotheses are imposed. -/
noncomputable def gapR : Set (ℝ × ℝ) := Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (1 / 2 : ℝ)

/-- Standing hypotheses: `f` is continuous on the half-strip `gapR` (which contains `F`), it has
derivatives `fx` in `x` and `fy` in `y` at every point of `gapR`, both continuous on `gapR`;
`f` is bounded by `M` on `F`; and `‖fx‖ ^ 2`, `‖fy‖ ^ 2` are integrable on `F` (finite energy).
For the restriction of a function of class `W` (bounded, `C^1` on the upper half plane,
`y ‖grad‖` bounded) all of these hold; integrability follows from `‖fx‖ ^ 2 ≤ K ^ 2 / y ^ 2`. -/
structure GapHyp (f fx fy : ℝ → ℝ → ℂ) (M : ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) gapR
  contx : ContinuousOn (fun p : ℝ × ℝ => fx p.1 p.2) gapR
  conty : ContinuousOn (fun p : ℝ × ℝ => fy p.1 p.2) gapR
  derx : ∀ p ∈ gapR, HasDerivAt (fun x => f x p.2) (fx p.1 p.2) p.1
  dery : ∀ p ∈ gapR, HasDerivAt (fun y => f p.1 y) (fy p.1 p.2) p.2
  bound : ∀ p ∈ gapF, ‖f p.1 p.2‖ ≤ M
  intx : IntegrableOn (fun p : ℝ × ℝ => ‖fx p.1 p.2‖ ^ 2) gapF
  inty : IntegrableOn (fun p : ℝ × ℝ => ‖fy p.1 p.2‖ ^ 2) gapF

/-- Mean over `x ∈ [-1/2, 1/2]`. -/
noncomputable def gapMean (f : ℝ → ℝ → ℂ) (y : ℝ) : ℂ := ∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x y

/-- Variance over `x ∈ [-1/2, 1/2]`. -/
noncomputable def gapVar (f : ℝ → ℝ → ℂ) (y : ℝ) : ℝ :=
  ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖f x y - gapMean f y‖ ^ 2

/-! ## Elementary set facts -/

theorem gap2d_abs_iff {x : ℝ} : |x| ≤ 1 / 2 ↔ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  rw [abs_le]; rfl

theorem gapC_sub_F : gapC ⊆ gapF := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  refine ⟨h1, ?_, by linarith⟩
  nlinarith [sq_nonneg p.1]

theorem gapF1_sub_F : gapF1 ⊆ gapF := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩

theorem gapF_lower {p : ℝ × ℝ} (hp : p ∈ gapF) : 17 / 20 ≤ p.2 := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hx : p.1 ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp h1
    nlinarith
  nlinarith

theorem gapF_sub_R : gapF ⊆ gapR := by
  intro p hp
  have := gapF_lower hp
  exact ⟨gap2d_abs_iff.mp hp.1, mem_Ici.mpr (by linarith)⟩

theorem gapC_sub_R : gapC ⊆ gapR := gapC_sub_F.trans gapF_sub_R

theorem gapF1_sub_R : gapF1 ⊆ gapR := gapF1_sub_F.trans gapF_sub_R

theorem gapF_eq_union : gapF = gapC ∪ gapF1 := by
  ext p
  constructor
  · intro hp
    rcases le_or_gt 1 p.2 with h | h
    · exact Or.inl ⟨hp.1, h⟩
    · exact Or.inr ⟨hp.1, hp.2.1, hp.2.2, h⟩
  · rintro (hp | hp)
    · exact gapC_sub_F hp
    · exact gapF1_sub_F hp

theorem gapC_disj_F1 : Disjoint gapC gapF1 := by
  rw [Set.disjoint_left]
  intro p h1 h2
  have := h1.2
  have := h2.2.2.2
  linarith

theorem measurableSet_gapF : MeasurableSet gapF := by
  have m1 : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ 1 / 2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have m2 : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have m3 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have : gapF = {p : ℝ × ℝ | |p.1| ≤ 1 / 2} ∩ ({p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2} ∩
      {p : ℝ × ℝ | 0 < p.2}) := by
    ext p; rfl
  rw [this]
  exact m1.inter (m2.inter m3)

theorem measurableSet_gapC : MeasurableSet gapC := by
  have m1 : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ 1 / 2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have m2 : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  exact m1.inter m2

theorem measurableSet_gapF1 : MeasurableSet gapF1 := by
  have m4 : MeasurableSet {p : ℝ × ℝ | p.2 < 1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have : gapF1 = gapF ∩ {p : ℝ × ℝ | p.2 < 1} := by
    ext p
    simp only [gapF1, gapF, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [this]
  exact measurableSet_gapF.inter m4

theorem measurableSet_gapR : MeasurableSet gapR := measurableSet_Icc.prod measurableSet_Ici

/-! ## Generic lemmas -/

/-- Pointwise expansion of a weighted square. -/
theorem gap2d_sq_expand (w : ℝ) (a c : ℂ) :
    w * ‖a - c‖ ^ 2 = w * ‖a‖ ^ 2 - 2 * ((starRingEnd ℂ) c * ((w : ℂ) * a)).re + ‖c‖ ^ 2 * w := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Weighted expansion: the integral of `w ‖a - c‖ ^ 2`. -/
theorem gap2d_wexpand {α : Type*} [MeasurableSpace α] {μ : Measure α} {w : α → ℝ} {a : α → ℂ}
    (c : ℂ) (hw : Integrable w μ) (hwa : Integrable (fun t => (w t : ℂ) * a t) μ)
    (hwa2 : Integrable (fun t => w t * ‖a t‖ ^ 2) μ) :
    ∫ t, w t * ‖a t - c‖ ^ 2 ∂μ =
      (∫ t, w t * ‖a t‖ ^ 2 ∂μ) - 2 * ((starRingEnd ℂ) c * ∫ t, (w t : ℂ) * a t ∂μ).re +
        ‖c‖ ^ 2 * ∫ t, w t ∂μ := by
  have hre : Integrable (fun t => ((starRingEnd ℂ) c * ((w t : ℂ) * a t)).re) μ :=
    Complex.reCLM.integrable_comp (hwa.const_mul _)
  have e1 : ∫ t, ((starRingEnd ℂ) c * ((w t : ℂ) * a t)).re ∂μ =
      ((starRingEnd ℂ) c * ∫ t, (w t : ℂ) * a t ∂μ).re := by
    have := Complex.reCLM.integral_comp_comm (hwa.const_mul ((starRingEnd ℂ) c))
    simp only [Complex.reCLM_apply] at this
    rw [this, integral_const_mul]
  simp_rw [gap2d_sq_expand]
  have hA : ∫ t, (w t * ‖a t‖ ^ 2 - 2 * ((starRingEnd ℂ) c * ((w t : ℂ) * a t)).re +
      ‖c‖ ^ 2 * w t) ∂μ = ∫ t, (w t * ‖a t‖ ^ 2 - 2 * ((starRingEnd ℂ) c * ((w t : ℂ) * a t)).re) ∂μ
        + ∫ t, ‖c‖ ^ 2 * w t ∂μ := integral_add (hwa2.sub (hre.const_mul 2)) (hw.const_mul _)
  have hB : ∫ t, (w t * ‖a t‖ ^ 2 - 2 * ((starRingEnd ℂ) c * ((w t : ℂ) * a t)).re) ∂μ =
      ∫ t, w t * ‖a t‖ ^ 2 ∂μ - ∫ t, 2 * ((starRingEnd ℂ) c * ((w t : ℂ) * a t)).re ∂μ :=
    integral_sub hwa2 (hre.const_mul 2)
  rw [hA, hB, integral_const_mul, integral_const_mul, e1]

theorem gap2d_conj_mul_self_re (z : ℂ) : ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.conj_mul']
  norm_cast

/-- Pythagoras on the unit interval `[-1/2, 1/2]`. -/
theorem gap2d_pyth {a : ℝ → ℂ} (ha : ContinuousOn a (Icc (-(1 / 2) : ℝ) (1 / 2))) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖a x‖ ^ 2 =
      ‖∫ x in (-(1 / 2) : ℝ)..(1 / 2), a x‖ ^ 2 +
        ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖a x - ∫ t in (-(1 / 2) : ℝ)..(1 / 2), a t‖ ^ 2 := by
  have hle : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  set μ : Measure ℝ := volume.restrict (Ioc (-(1 / 2) : ℝ) (1 / 2))
  have hIa : Integrable a μ :=
    (ha.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hIa2 : Integrable (fun x => ‖a x‖ ^ 2) μ :=
    ((ha.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hμ1 : ∫ _x, (1 : ℝ) ∂μ = 1 := by
    simp only [μ, MeasureTheory.integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ, Real.volume_real_Ioc]
    norm_num
  have key := gap2d_wexpand (μ := μ) (w := fun _ => (1 : ℝ)) (a := a)
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2), a x) (integrable_const _) (by simpa using hIa)
    (by simpa using hIa2)
  simp only [one_mul, Complex.ofReal_one, hμ1, mul_one] at key
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle] at *
  rw [key, gap2d_conj_mul_self_re]
  ring

/-- Slicing a set integral on `ℝ × ℝ` along the first coordinate. -/
theorem gap2d_slice_x {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) {G : ℝ × ℝ → E} (hG : IntegrableOn G S) :
    (∫ p in S, G p = ∫ x, ∫ y in {y | (x, y) ∈ S}, G (x, y)) ∧
    Integrable (fun x => ∫ y in {y | (x, y) ∈ S}, G (x, y)) ∧
    ∀ᵐ x, IntegrableOn (fun y => G (x, y)) {y | (x, y) ∈ S} := by
  have hi : Integrable (S.indicator G) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hG.integrable_indicator hS
  have key : ∀ x, (fun y => S.indicator G (x, y)) = {y | (x, y) ∈ S}.indicator (fun y => G (x, y)) :=
    fun x => rfl
  have hmS : ∀ x, MeasurableSet {y | (x, y) ∈ S} := fun x => measurable_prodMk_left hS
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_indicator hS, Measure.volume_eq_prod, integral_prod _ hi]
    congr 1
    funext x
    rw [key x, integral_indicator (hmS x)]
  · have := hi.integral_prod_left
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [key x, integral_indicator (hmS x)]
  · filter_upwards [hi.prod_right_ae] with x hx
    rw [key x] at hx
    exact (integrable_indicator_iff (hmS x)).mp hx

/-- Slicing a set integral on `ℝ × ℝ` along the second coordinate. -/
theorem gap2d_slice_y {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) {G : ℝ × ℝ → E} (hG : IntegrableOn G S) :
    (∫ p in S, G p = ∫ y, ∫ x in {x | (x, y) ∈ S}, G (x, y)) ∧
    Integrable (fun y => ∫ x in {x | (x, y) ∈ S}, G (x, y)) ∧
    ∀ᵐ y, IntegrableOn (fun x => G (x, y)) {x | (x, y) ∈ S} := by
  have hi : Integrable (S.indicator G) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hG.integrable_indicator hS
  have key : ∀ y, (fun x => S.indicator G (x, y)) = {x | (x, y) ∈ S}.indicator (fun x => G (x, y)) :=
    fun y => rfl
  have hmS : ∀ y, MeasurableSet {x | (x, y) ∈ S} := fun y => measurable_prodMk_right hS
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_indicator hS, Measure.volume_eq_prod, integral_prod_symm _ hi]
    congr 1
    funext y
    rw [key y, integral_indicator (hmS y)]
  · have := hi.integral_prod_right
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only
    rw [key y, integral_indicator (hmS y)]
  · filter_upwards [hi.prod_left_ae] with y hy
    rw [key y] at hy
    exact (integrable_indicator_iff (hmS y)).mp hy

/-! ## Continuity of parametric integrals via clamping -/

/-- Clamp a point of the plane into `gapR`. -/
noncomputable def gapClamp (p : ℝ × ℝ) : ℝ × ℝ :=
  (max (-(1 / 2)) (min p.1 (1 / 2)), max p.2 (1 / 2))

theorem gapClamp_cont : Continuous gapClamp :=
  (continuous_const.max (continuous_fst.min continuous_const)).prodMk
    (continuous_snd.max continuous_const)

theorem gapClamp_mem (p : ℝ × ℝ) : gapClamp p ∈ gapR := by
  refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩, ?_⟩
  exact mem_Ici.mpr (le_max_right _ _)

theorem gapClamp_fix {p : ℝ × ℝ} (hp : p ∈ gapR) : gapClamp p = p := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have h3' : (1 / 2 : ℝ) ≤ p.2 := h3
  simp only [gapClamp, min_eq_left h2, max_eq_right h1, max_eq_left h3']

theorem gap2d_cont_slice {E : Type*} [TopologicalSpace E] {G : ℝ → ℝ → E}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) gapR) {y : ℝ} (hy : 1 / 2 ≤ y) :
    ContinuousOn (fun x => G x y) (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
  hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, hy⟩)

theorem gap2d_cont_vslice {E : Type*} [TopologicalSpace E] {G : ℝ → ℝ → E}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) gapR) {x : ℝ}
    (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    ContinuousOn (fun y => G x y) (Ici (1 / 2)) :=
  hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)

theorem gap2d_paramCont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → ℝ → E}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) gapR) :
    ContinuousOn (fun y => ∫ x in (-(1 / 2) : ℝ)..(1 / 2), G x y) (Ici (1 / 2)) := by
  let H : ℝ → ℝ → E := fun y x => G (gapClamp (x, y)).1 (gapClamp (x, y)).2
  have hH : Continuous (Function.uncurry H) := by
    have : Continuous (fun q : ℝ × ℝ => (fun p : ℝ × ℝ => G p.1 p.2) (gapClamp (q.2, q.1))) :=
      hG.comp_continuous (gapClamp_cont.comp continuous_swap) (fun q => gapClamp_mem _)
    exact this
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hH (-(1 / 2)) (1 / 2)
  refine hc.continuousOn.congr (fun y hy => ?_)
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le (by norm_num)] at hx
  have hfix := gapClamp_fix (p := (x, y)) ⟨hx, hy⟩
  simp only [H, hfix]

theorem gap2d_mean_cont {G : ℝ → ℝ → ℂ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) gapR) : ContinuousOn (gapMean G) (Ici (1 / 2)) :=
  gap2d_paramCont hG

theorem gap2d_varint_cont {G : ℝ → ℝ → ℂ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) gapR) :
    ContinuousOn (fun p : ℝ × ℝ => ‖G p.1 p.2 - gapMean G p.2‖ ^ 2) gapR := by
  have h2 : ContinuousOn (fun p : ℝ × ℝ => gapMean G p.2) gapR :=
    (gap2d_mean_cont hG).comp continuous_snd.continuousOn (fun p hp => hp.2)
  exact (hG.sub h2).norm.pow 2

theorem gap2d_var_cont {G : ℝ → ℝ → ℂ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) gapR) : ContinuousOn (gapVar G) (Ici (1 / 2)) :=
  gap2d_paramCont (G := fun x y => ‖G x y - gapMean G y‖ ^ 2) (gap2d_varint_cont hG)

theorem gap2d_var_nonneg (G : ℝ → ℝ → ℂ) (y : ℝ) : 0 ≤ gapVar G y :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)

/-! ## Differentiation of the mean -/

theorem gap2d_mean_hasDerivAt {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M) {y0 : ℝ}
    (hy0 : 1 / 2 < y0) : HasDerivAt (gapMean f) (gapMean fy y0) y0 := by
  have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) (y0 + 1) ⊆ gapR :=
    prod_mono le_rfl Icc_subset_Ici_self
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (h.conty.mono hsub)
  have hI : uIoc (-(1 / 2) : ℝ) (1 / 2) ⊆ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    rw [uIoc_of_le (by norm_num)]; exact Ioc_subset_Icc_self
  have hs : Ioo (1 / 2 : ℝ) (y0 + 1) ∈ 𝓝 y0 := Ioo_mem_nhds hy0 (by linarith)
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := -(1 / 2)) (b := 1 / 2) (F := fun y x => f x y) (F' := fun y x => fy x y) (x₀ := y0)
    (bound := fun _ => K) (s := Ioo (1 / 2 : ℝ) (y0 + 1)) hs ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact this.2
  · filter_upwards [hs] with y hy
    exact ((gap2d_cont_slice h.cont hy.1.le).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact (gap2d_cont_slice h.cont hy0.le).intervalIntegrable_of_Icc (by norm_num)
  · exact ((gap2d_cont_slice h.conty hy0.le).mono hI).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall (fun t ht y hy => ?_)
    exact hK (t, y) ⟨hI ht, hy.1.le, hy.2.le⟩
  · refine Eventually.of_forall (fun t ht y hy => ?_)
    exact h.dery (t, y) ⟨hI ht, mem_Ici.mpr hy.1.le⟩

/-! ## Integrability -/

theorem gap2d_int_invsq_Ioi {c : ℝ} (hc : 0 < c) : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi c) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hc).congr_fun
    (fun x hx => ?_) measurableSet_Ioi
  have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans hc hx)
  simp only
  rw [Real.rpow_neg hx0, Real.rpow_two]

theorem gap2d_int_invsq_R : IntegrableOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹) gapR := by
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    continuousOn_const.integrableOn_Icc
  have h2 : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ici (1 / 2)) :=
    (gap2d_int_invsq_Ioi (c := 1 / 4) (by norm_num)).mono_set
      (fun y hy => lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2) (mem_Ici.mp hy))
  have := h1.mul_prod h2
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at this
  change Integrable (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹)
    (volume.restrict (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (1 / 2 : ℝ)))
  simpa only [one_mul] using this

theorem gap2d_int_bdd {E : Type*} [NormedAddCommGroup E] {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hSR : S ⊆ gapR) {φ : ℝ × ℝ → E} (hφ : ContinuousOn φ S) {K : ℝ}
    (hK : ∀ p ∈ S, ‖φ p‖ ≤ K * (p.2 ^ 2)⁻¹) : IntegrableOn φ S := by
  refine Integrable.mono' ((gap2d_int_invsq_R.mono_set hSR).const_mul K)
    (hφ.aestronglyMeasurable hS) ?_
  exact (ae_restrict_iff' hS).mpr (Eventually.of_forall hK)

theorem gap2d_int_dom {φ ψ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 1)) (hψ : IntegrableOn ψ (Ioi 1))
    (h : ∀ y ∈ Ioi (1 : ℝ), 0 ≤ φ y ∧ φ y ≤ ψ y) : IntegrableOn φ (Ioi 1) := by
  refine Integrable.mono' hψ ((hφ.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (h y hy).1]
  exact (h y hy).2

/-- Slicing over the cusp strip. -/
theorem gap2d_sliceC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → ℝ → E}
    (hG : IntegrableOn (fun p : ℝ × ℝ => G p.1 p.2) gapC) :
    (∫ p in gapC, G p.1 p.2 = ∫ y in Ioi (1 : ℝ), ∫ x in (-(1 / 2) : ℝ)..(1 / 2), G x y) ∧
    IntegrableOn (fun y => ∫ x in (-(1 / 2) : ℝ)..(1 / 2), G x y) (Ioi 1) := by
  obtain ⟨h1, h2, -⟩ := gap2d_slice_y measurableSet_gapC hG
  have e : (fun y => ∫ x in {x | (x, y) ∈ gapC}, G (x, y).1 (x, y).2) =
      (Ici 1).indicator (fun y => ∫ x in (-(1 / 2) : ℝ)..(1 / 2), G x y) := by
    funext y
    by_cases hy : 1 ≤ y
    · have hs : {x | (x, y) ∈ gapC} = Icc (-(1 / 2) : ℝ) (1 / 2) := by
        ext x
        simp only [gapC, mem_ofPred_eq, hy, and_true]
        exact gap2d_abs_iff
      rw [hs, indicator_of_mem (mem_Ici.mpr hy), intervalIntegral.integral_of_le (by norm_num),
        integral_Icc_eq_integral_Ioc]
    · have hs : {x | (x, y) ∈ gapC} = ∅ := by
        ext x
        simp only [gapC, mem_ofPred_eq, hy, and_false, mem_empty_iff_false]
      rw [hs, Measure.restrict_empty, integral_zero_measure,
        indicator_of_notMem (by simpa using hy)]
  rw [e] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  · exact ((integrable_indicator_iff measurableSet_Ici).mp h2).mono_set Ioi_subset_Ici_self

/-! ## One-dimensional wrappers and pointwise facts on the strip -/

theorem gap2d_poinc {a a' : ℝ → ℂ} (hc : ContinuousOn a (Icc (-(1 / 2) : ℝ) (1 / 2)))
    (hd : ∀ x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), HasDerivAt a (a' x) x)
    (hc' : ContinuousOn a' (Icc (-(1 / 2) : ℝ) (1 / 2))) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖a x - ∫ t in (-(1 / 2) : ℝ)..(1 / 2), a t‖ ^ 2 ≤
      (1 / 2) * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖a' x‖ ^ 2 := by
  have e : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  have := poincare_unit_interval (a := -(1 / 2)) (h := a) (h' := a') (by rw [e]; exact hc)
    (by rw [e]; exact hd) (by rw [e]; exact hc')
  rw [e] at this
  exact this

theorem gap2d_invsq_integral : ∫ y in Ioi (1 : ℝ), (y ^ 2)⁻¹ = 1 := by
  have h := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) (c := 1) one_pos
  have e : ∫ y in Ioi (1 : ℝ), (y ^ 2)⁻¹ = ∫ y in Ioi (1 : ℝ), y ^ (-2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    rw [Real.rpow_neg (le_of_lt (lt_trans one_pos hy)), Real.rpow_two]
  rw [e, h]
  norm_num

theorem gap2d_pt_pyth {G : ℝ → ℝ → ℂ} (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) gapR)
    {y : ℝ} (hy : 1 / 2 ≤ y) :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖G x y‖ ^ 2) = ‖gapMean G y‖ ^ 2 + gapVar G y :=
  gap2d_pyth (gap2d_cont_slice hG hy)

theorem gap2d_pt_poinc {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M) {y : ℝ}
    (hy : 1 / 2 ≤ y) : gapVar f y ≤ (1 / 2) * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖fx x y‖ ^ 2 :=
  gap2d_poinc (gap2d_cont_slice h.cont hy)
    (fun x hx => h.derx (x, y) ⟨Ioo_subset_Icc_self hx, hy⟩) (gap2d_cont_slice h.contx hy)

theorem gap2d_mean_bound {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M) {y : ℝ}
    (hy : 1 ≤ y) : ‖gapMean f y‖ ≤ M := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(1 / 2)) (b := 1 / 2)
    (f := fun x => f x y) (C := M) (fun x hx => ?_)
  · have e : |(1 / 2 : ℝ) - -(1 / 2)| = 1 := by norm_num
    rw [e, mul_one] at this
    exact this
  · rw [uIoc_of_le (by norm_num)] at hx
    exact h.bound (x, y) (gapC_sub_F ⟨gap2d_abs_iff.mpr (Ioc_subset_Icc_self hx), hy⟩)

/-- The slices of the energy on the strip, and integrability of the variances. -/
theorem gap2d_strip_int {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M) :
    (∫ p in gapC, ‖fx p.1 p.2‖ ^ 2 =
      ∫ y in Ioi (1 : ℝ), ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖fx x y‖ ^ 2) ∧
    IntegrableOn (fun y => ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖fx x y‖ ^ 2) (Ioi 1) ∧
    (∫ p in gapC, ‖fy p.1 p.2‖ ^ 2 =
      ∫ y in Ioi (1 : ℝ), ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖fy x y‖ ^ 2) ∧
    IntegrableOn (fun y => ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖fy x y‖ ^ 2) (Ioi 1) ∧
    IntegrableOn (gapVar f) (Ioi 1) ∧ IntegrableOn (gapVar fy) (Ioi 1) ∧
    IntegrableOn (fun y => ‖gapMean fy y‖ ^ 2) (Ioi 1) := by
  obtain ⟨ex, iex⟩ := gap2d_sliceC (G := fun x y => ‖fx x y‖ ^ 2) (h.intx.mono_set gapC_sub_F)
  obtain ⟨ey, iey⟩ := gap2d_sliceC (G := fun x y => ‖fy x y‖ ^ 2) (h.inty.mono_set gapC_sub_F)
  have hIoi : ∀ y ∈ Ioi (1 : ℝ), 1 / 2 ≤ y := fun y hy => by
    have := mem_Ioi.mp hy; linarith
  have h1sub : Ici (1 : ℝ) ⊆ Ici (1 / 2) := Ici_subset_Ici.mpr (by norm_num)
  refine ⟨ex, iex, ey, iey, ?_, ?_, ?_⟩
  · exact gap2d_int_dom ((gap2d_var_cont h.cont).mono h1sub) (iex.const_mul (1 / 2))
      (fun y hy => ⟨gap2d_var_nonneg f y, gap2d_pt_poinc h (hIoi y hy)⟩)
  · refine gap2d_int_dom ((gap2d_var_cont h.conty).mono h1sub) iey (fun y hy => ⟨gap2d_var_nonneg _ _, ?_⟩)
    rw [gap2d_pt_pyth h.conty (hIoi y hy)]
    nlinarith [sq_nonneg ‖gapMean fy y‖]
  · refine gap2d_int_dom (((gap2d_mean_cont h.conty).mono h1sub).norm.pow 2) iey
      (fun y hy => ⟨sq_nonneg _, ?_⟩)
    rw [gap2d_pt_pyth h.conty (hIoi y hy)]
    linarith [gap2d_var_nonneg fy y]

/-! ## The cusp strip inequality (Steps 1 and 2 of Theorem 5.5) -/

theorem gap2d_cusp {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M) :
    (1 / 4) * ‖gapMean f 1‖ ^ 2 - (3 / 4) * ‖∫ p in gapC, f p.1 p.2 / (p.2 : ℂ) ^ 2‖ ^ 2 +
        (∫ y in Ioi (1 : ℝ), gapVar fy y) + (7 / 4) * ∫ y in Ioi (1 : ℝ), gapVar f y ≤
      (∫ p in gapC, ‖fx p.1 p.2‖ ^ 2) + (∫ p in gapC, ‖fy p.1 p.2‖ ^ 2) -
        (1 / 4) * ∫ p in gapC, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2 := by
  obtain ⟨ex, iex, ey, iey, iVf, iVfy, iG0⟩ := gap2d_strip_int h
  have hIoi : ∀ y ∈ Ioi (1 : ℝ), 1 / 2 ≤ y := fun y hy => by
    have := mem_Ioi.mp hy; linarith
  have h1sub : Ici (1 : ℝ) ⊆ Ici (1 / 2) := Ici_subset_Ici.mpr (by norm_num)
  have hne : ∀ y ∈ Ici (1 : ℝ), y ^ 2 ≠ 0 := fun y hy =>
    pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le one_pos (mem_Ici.mp hy)))
  -- the mass and the mean on the strip
  have iCf2 : IntegrableOn (fun p : ℝ × ℝ => ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2) gapC := by
    refine gap2d_int_bdd measurableSet_gapC gapC_sub_R (K := M ^ 2) ?_ ?_
    · exact ((h.cont.mono gapC_sub_R).norm.pow 2).div (continuous_snd.continuousOn.pow 2)
        (fun p hp => hne p.2 hp.2)
    · intro p hp
      have hb := h.bound p (gapC_sub_F hp)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity)
  have iCf : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2 / (p.2 : ℂ) ^ 2) gapC := by
    refine gap2d_int_bdd measurableSet_gapC gapC_sub_R (K := M) ?_ ?_
    · refine (h.cont.mono gapC_sub_R).div
        ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow 2) (fun p hp => ?_)
      have : (1 : ℝ) ≤ p.2 := hp.2
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (by linarith))
    · intro p hp
      have hb := h.bound p (gapC_sub_F hp)
      have hy : (1 : ℝ) ≤ p.2 := hp.2
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
  obtain ⟨en, ien⟩ := gap2d_sliceC (G := fun x y => ‖f x y‖ ^ 2 / y ^ 2) iCf2
  obtain ⟨em, iem⟩ := gap2d_sliceC (G := fun x y => f x y / (y : ℂ) ^ 2) iCf
  have pn : ∀ y : ℝ, (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖f x y‖ ^ 2 / y ^ 2) =
      (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖f x y‖ ^ 2) / y ^ 2 :=
    fun y => intervalIntegral.integral_div _ _
  have pm : ∀ y : ℝ, (∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x y / (y : ℂ) ^ 2) =
      gapMean f y / (y : ℂ) ^ 2 :=
    fun y => intervalIntegral.integral_div _ _
  simp only [pn] at en ien
  simp only [pm] at em iem
  have iP : IntegrableOn (fun y => ‖gapMean f y‖ ^ 2 / y ^ 2) (Ioi 1) := by
    refine gap2d_int_dom ((((gap2d_mean_cont h.cont).mono h1sub).norm.pow 2).div
      (continuous_pow 2).continuousOn hne) ien (fun y hy => ⟨by positivity, ?_⟩)
    rw [gap2d_pt_pyth h.cont (hIoi y hy)]
    gcongr
    linarith [gap2d_var_nonneg f y]
  -- the zero mode
  set m : ℂ := ∫ y in Ioi (1 : ℝ), gapMean f y / (y : ℂ) ^ 2 with hm
  have iinv : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi 1) := gap1d_integrableOn_inv_sq
  have hcast : ∀ y : ℝ, gapMean f y / (y : ℂ) ^ 2 = (((y ^ 2)⁻¹ : ℝ) : ℂ) * gapMean f y := by
    intro y; push_cast; ring
  have hmean : ∫ y in Ioi (1 : ℝ), (gapMean f y - m) / (y : ℂ) ^ 2 = 0 := by
    have e1 : ∀ y : ℝ, (gapMean f y - m) / (y : ℂ) ^ 2 =
        gapMean f y / (y : ℂ) ^ 2 - m * (((y ^ 2)⁻¹ : ℝ) : ℂ) := by
      intro y; push_cast; ring
    simp_rw [e1]
    have h2 : IntegrableOn (fun y : ℝ => m * (((y ^ 2)⁻¹ : ℝ) : ℂ)) (Ioi 1) := by
      have := iinv.ofReal (𝕜 := ℂ)
      exact this.const_mul m
    rw [integral_sub iem h2, integral_const_mul, integral_complex_ofReal,
      gap2d_invsq_integral, ← hm]
    simp
  have hzm := zero_mode_ineq (g := fun y => gapMean f y - m) (g' := gapMean fy)
    (((gap2d_mean_cont h.cont).mono h1sub).sub continuousOn_const)
    (fun y hy => (gap2d_mean_hasDerivAt h (by have := mem_Ioi.mp hy; linarith)).sub_const m)
    ((gap2d_mean_cont h.conty).mono h1sub) iG0 (M := M + ‖m‖)
    (fun y hy => by
      have hb := gap2d_mean_bound h (mem_Ici.mp hy)
      calc ‖gapMean f y - m‖ ≤ ‖gapMean f y‖ + ‖m‖ := norm_sub_le _ _
        _ ≤ M + ‖m‖ := by linarith) hmean
  -- weighted Pythagoras for the zero mode
  have hwe := gap2d_wexpand (μ := volume.restrict (Ioi (1 : ℝ))) (w := fun y => (y ^ 2)⁻¹)
    (a := gapMean f) m iinv (iem.congr_fun (fun y _ => hcast y) measurableSet_Ioi)
    (iP.congr_fun (fun y _ => div_eq_inv_mul _ _) measurableSet_Ioi)
  have hmm : ∫ y in Ioi (1 : ℝ), (((y ^ 2)⁻¹ : ℝ) : ℂ) * gapMean f y = m := by
    rw [hm]; exact setIntegral_congr_fun measurableSet_Ioi (fun y _ => (hcast y).symm)
  rw [hmm, gap2d_conj_mul_self_re, gap2d_invsq_integral] at hwe
  have hQ : ∫ y in Ioi (1 : ℝ), ‖gapMean f y - m‖ ^ 2 / y ^ 2 =
      ∫ y in Ioi (1 : ℝ), (y ^ 2)⁻¹ * ‖gapMean f y - m‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi (fun y _ => div_eq_inv_mul _ _)
  have hP : ∫ y in Ioi (1 : ℝ), ‖gapMean f y‖ ^ 2 / y ^ 2 =
      ∫ y in Ioi (1 : ℝ), (y ^ 2)⁻¹ * ‖gapMean f y‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi (fun y _ => div_eq_inv_mul _ _)
  -- energy and mass on the strip
  have I1 : ∫ y in Ioi (1 : ℝ), (2 * gapVar f y + ‖gapMean fy y‖ ^ 2 + gapVar fy y) ≤
      ∫ y in Ioi (1 : ℝ), ((∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖fx x y‖ ^ 2) +
        ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖fy x y‖ ^ 2) := by
    refine setIntegral_mono_on (((iVf.const_mul 2).add iG0).add iVfy) (iex.add iey)
      measurableSet_Ioi (fun y hy => ?_)
    rw [gap2d_pt_pyth h.conty (hIoi y hy)]
    linarith [gap2d_pt_poinc h (hIoi y hy)]
  have j1 := integral_add ((iVf.const_mul 2).add iG0) iVfy
  have j2 := integral_add (iVf.const_mul 2) iG0
  have j3 := integral_add iex iey
  simp only [Pi.add_apply] at j1 j2 j3
  rw [j1, j2, integral_const_mul, j3] at I1
  have I2 : ∫ y in Ioi (1 : ℝ), (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖f x y‖ ^ 2) / y ^ 2 ≤
      ∫ y in Ioi (1 : ℝ), (‖gapMean f y‖ ^ 2 / y ^ 2 + gapVar f y) := by
    refine setIntegral_mono_on ien (iP.add iVf) measurableSet_Ioi (fun y hy => ?_)
    rw [gap2d_pt_pyth h.cont (hIoi y hy), add_div]
    have hy1 : (1 : ℝ) ≤ y ^ 2 := one_le_pow₀ (le_of_lt (mem_Ioi.mp hy))
    linarith [div_le_self (gap2d_var_nonneg f y) hy1]
  rw [integral_add iP iVf] at I2
  -- assembly
  rw [ex, ey, en, em]
  have hB : ‖gapMean f 1‖ ^ 2 ≤ 2 * ‖gapMean f 1 - m‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
    have t := norm_sub_norm_le (gapMean f 1) m
    have t2 : ‖gapMean f 1‖ ≤ ‖gapMean f 1 - m‖ + ‖m‖ := by linarith
    have := pow_le_pow_left₀ (norm_nonneg _) t2 2
    nlinarith [sq_nonneg (‖gapMean f 1 - m‖ - ‖m‖)]
  rw [hQ, hwe] at hzm
  rw [hP] at I2
  linarith

/-! ## The trace bound at `y = 1` -/

theorem gap2d_swap {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) gapR) :
    IntervalIntegrable (fun x => ∫ y in (1 : ℝ)..2, G x y) volume (-(1 / 2)) (1 / 2) ∧
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ∫ y in (1 : ℝ)..2, G x y =
      ∫ y in (1 : ℝ)..2, ∫ x in (-(1 / 2) : ℝ)..(1 / 2), G x y := by
  have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 : ℝ) 2 ⊆ gapR :=
    prod_mono le_rfl (fun y hy => mem_Ici.mpr (le_trans (by norm_num) hy.1))
  have hK : IntegrableOn (fun p : ℝ × ℝ => G p.1 p.2)
      (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 : ℝ) 2) :=
    (hG.mono hsub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi : Integrable (Function.uncurry G) ((volume.restrict (Ioc (-(1 / 2) : ℝ) (1 / 2))).prod
      (volume.restrict (Ioc (1 : ℝ) 2))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hK.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have e1 : ∀ x, (∫ y in (1 : ℝ)..2, G x y) = ∫ y in Ioc (1 : ℝ) 2, G x y :=
    fun x => intervalIntegral.integral_of_le (by norm_num)
  have e2 : ∀ y, (∫ x in (-(1 / 2) : ℝ)..(1 / 2), G x y) = ∫ x in Ioc (-(1 / 2) : ℝ) (1 / 2), G x y :=
    fun y => intervalIntegral.integral_of_le (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [e1]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hi.integral_prod_left
  · simp only [e1, e2]
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
    exact integral_integral_swap hi

theorem gap2d_trace {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M) :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖f x 1‖ ^ 2) ≤
      ‖gapMean f 1‖ ^ 2 + 2 * (∫ y in Ioi (1 : ℝ), gapVar f y) + ∫ y in Ioi (1 : ℝ), gapVar fy y := by
  obtain ⟨-, -, -, -, iVf, iVfy, -⟩ := gap2d_strip_int h
  have hle : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  have hx : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ‖f x 1 - gapMean f 1‖ ^ 2 ≤
      2 * (∫ y in (1 : ℝ)..2, ‖f x y - gapMean f y‖ ^ 2) +
        ∫ y in (1 : ℝ)..2, ‖fy x y - gapMean fy y‖ ^ 2 := by
    intro x hx
    have e : (1 : ℝ) + 1 = 2 := by norm_num
    have hsub : Icc (1 : ℝ) (1 + 1) ⊆ Ici (1 / 2) :=
      fun y hy => mem_Ici.mpr (le_trans (by norm_num) hy.1)
    have := trace_unit_interval (a := 1) (h := fun y => f x y - gapMean f y)
      (h' := fun y => fy x y - gapMean fy y)
      (((gap2d_cont_vslice h.cont hx).sub (gap2d_mean_cont h.cont)).mono hsub)
      (fun y hy => (h.dery (x, y) ⟨hx, mem_Ici.mpr (by linarith [hy.1])⟩).sub
        (gap2d_mean_hasDerivAt h (by linarith [hy.1])))
      (((gap2d_cont_vslice h.conty hx).sub (gap2d_mean_cont h.conty)).mono hsub)
    rw [e] at this
    exact this
  have hA := gap2d_varint_cont h.cont
  have hB := gap2d_varint_cont h.conty
  obtain ⟨iA, sA⟩ := gap2d_swap (G := fun x y => ‖f x y - gapMean f y‖ ^ 2) hA
  obtain ⟨iB, sB⟩ := gap2d_swap (G := fun x y => ‖fy x y - gapMean fy y‖ ^ 2) hB
  have hmono := intervalIntegral.integral_mono_on hle
    ((gap2d_cont_slice (G := fun x y => ‖f x y - gapMean f y‖ ^ 2) hA (y := 1) (by norm_num)).intervalIntegrable_of_Icc hle)
    ((iA.const_mul 2).add iB) hx
  rw [intervalIntegral.integral_add (iA.const_mul 2) iB, intervalIntegral.integral_const_mul,
    sA, sB] at hmono
  have k1 : (∫ y in (1 : ℝ)..2, ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖f x y - gapMean f y‖ ^ 2) ≤
      ∫ y in Ioi (1 : ℝ), gapVar f y := by
    change (∫ y in (1 : ℝ)..2, gapVar f y) ≤ _
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_mono_set iVf (Eventually.of_forall fun y => gap2d_var_nonneg f y)
      (Eventually.of_forall (fun y (hy : y ∈ Ioc (1 : ℝ) 2) => Ioc_subset_Ioi_self hy))
  have k2 : (∫ y in (1 : ℝ)..2, ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖fy x y - gapMean fy y‖ ^ 2) ≤
      ∫ y in Ioi (1 : ℝ), gapVar fy y := by
    change (∫ y in (1 : ℝ)..2, gapVar fy y) ≤ _
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_mono_set iVfy (Eventually.of_forall fun y => gap2d_var_nonneg fy y)
      (Eventually.of_forall (fun y (hy : y ∈ Ioc (1 : ℝ) 2) => Ioc_subset_Ioi_self hy))
  have p1 : (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖f x 1‖ ^ 2) =
      ‖gapMean f 1‖ ^ 2 + ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖f x 1 - gapMean f 1‖ ^ 2 :=
    gap2d_pt_pyth h.cont (by norm_num)
  linarith

theorem gap2d_varint_nonneg (G : ℝ → ℝ → ℂ) : 0 ≤ ∫ y in Ioi (1 : ℝ), gapVar G y :=
  setIntegral_nonneg measurableSet_Ioi (fun y _ => gap2d_var_nonneg G y)

end DISoft
