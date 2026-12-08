import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisRectangleIntegrals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisRectangleInterpolation
-- Ported from AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.VerticalBoundaryShift in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


open Complex Real Set Filter MeasureTheory
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

noncomputable def verticalCauchyIntegral (F : ℂ → ℂ) (c : ℝ) : ℂ :=
  ∫ t : ℝ, F ((c:ℂ)+t*I)/((c:ℂ)+t*I)

theorem verticalCauchyIntegral_sub_neg {F : ℂ → ℂ} {c D : ℝ}
    (hF : ∀ z : ℂ, z.re ∈ Icc (-c) c → AnalyticAt ℂ F z)
    (hc : 0 < c) (hD : 0 ≤ D)
    (hbound : ∀ x ∈ Icc (-c) c, ∀ t : ℝ, ‖F ((x:ℂ)+t*I)‖ ≤ D/(1+t^2)) :
    verticalCauchyIntegral F c - verticalCauchyIntegral F (-c) = 2*π*F 0 := by
  let K (w : ℂ) := F w/w
  let L (t : ℝ) := K (-(c:ℂ)+t*I)
  let R (t : ℝ) := K ((c:ℂ)+t*I)
  let E (t : ℝ) := ∫ x in (-c)..c, K ((x:ℂ)+t*I)
  have hcc : -c ≤ c := by linarith
  have hi (a : ℝ) (ha : |a|=c) : Integrable (fun t : ℝ => K ((a:ℂ)+t*I)) := by
    have hc' (t : ℝ) : c ≤ ‖(a:ℂ)+t*I‖ := by simpa [ha] using Complex.abs_re_le_norm ((a:ℂ)+t*I)
    have hn (t : ℝ) : (a:ℂ)+t*I ≠ 0 := norm_pos_iff.mp (hc.trans_le (hc' t))
    have ham := abs_le.mp (le_of_eq ha)
    have hcomp : Continuous (fun t : ℝ => F ((a:ℂ)+t*I)) := by
      exact continuous_iff_continuousAt.mpr fun t => (hF _ (by simpa using ham)).continuousAt.comp ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const) : Continuous (fun t : ℝ => (a:ℂ)+t*I)).continuousAt)
    have hcont : Continuous (fun t : ℝ => K ((a:ℂ)+t*I)) :=
      hcomp.div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) hn
    apply (integrable_inv_one_add_sq.const_mul (D/c)).mono' hcont.aestronglyMeasurable
    filter_upwards with t
    dsimp only [K]; rw [norm_div]
    calc _ ≤ (D/(1+t^2))/c := div_le_div₀ (by positivity) (hbound a ham t) hc (hc' t)
         _ = _ := by ring
  have il : Integrable L := by simpa only [Complex.ofReal_neg] using hi (-c) (abs_neg c ▸ abs_of_pos hc)
  have ir : Integrable R := hi c (abs_of_pos hc)
  have hE {t : ℝ} (ht : 1 ≤ |t|) : ‖E t‖ ≤ (2*c*D)/(1+t^2) := by
    have hp (x : ℝ) (hx : x ∈ Icc (-c) c) : ‖K ((x:ℂ)+t*I)‖ ≤ D/(1+t^2) := by
      have h1 : 1 ≤ ‖(x:ℂ)+t*I‖ := ht.trans (by simpa using Complex.abs_im_le_norm ((x:ℂ)+t*I))
      dsimp only [K]
      rw [norm_div]
      exact (div_le_self (norm_nonneg _) h1).trans (hbound x hx t)
    have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := -c) (b := c)
      (f := fun x : ℝ => K ((x:ℂ)+t*I)) (C := D/(1+t^2))
      (fun x hx => hp x (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hcc] using hx)))
    change ‖E t‖ ≤ _ at he
    rw [abs_of_nonneg (sub_nonneg.mpr hcc)] at he
    exact he.trans_eq (by ring)
  have htail : Tendsto (fun t : ℝ => (2*c*D)/(1+t^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have hEu : Tendsto E atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (by filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht; exact hE (ht.trans (le_abs_self t))) htail)
  have hEl : Tendsto (fun t => E (-t)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (by filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht; simpa only [abs_neg, neg_sq] using hE (t := -t) (by rw [abs_neg]; exact ht.trans (le_abs_self t))) htail)
  have hL := intervalIntegral_tendsto_integral il tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hR := intervalIntegral_tendsto_integral ir tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hI : Tendsto (fun _ : ℝ => I) atTop (𝓝 I) := tendsto_const_nhds
  have H := (((hEl.sub hEu).add (hI.mul hR)).sub (hI.mul hL))
  change Tendsto (fun t : ℝ => E (-t)-E t + I*(∫ y in (-t)..t, R y) - I*(∫ y in (-t)..t, L y))
      atTop (𝓝 (0-0 + I*(∫ y, R y)-I*(∫ y, L y))) at H
  have H' : ∀ᶠ t : ℝ in atTop, E (-t)-E t + I*(∫ y in (-t)..t, R y) - I*(∫ y in (-t)..t, L y) = 2*π*I*F 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have he := rectangleBoundary_cauchy_on_strip (p := 0) (z := ⟨-c,-t⟩) (w := ⟨c,t⟩) hF
      (by simpa using hc) (by simpa using hc) (by simpa using ht) (by simpa using ht)
    simpa only [rectangleBoundary,sub_zero,Complex.ofReal_neg,E,R,L,K] using he
  have he := tendsto_nhds_unique H (tendsto_const_nhds.congr' (H'.mono fun _ hh => hh.symm))
  have hs : (∫ t, R t) - (∫ t, L t) = 2*π*F 0 := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination he
  simpa only [verticalCauchyIntegral,Complex.ofReal_neg,R,L,K] using hs

theorem verticalCauchyIntegral_add_reflect {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c D : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D)
    (hbound : ∀ x ∈ Icc (-c) c, ∀ t : ℝ, ‖F ((x:ℂ)+t*I)‖ ≤ D/(1+t^2)) :
    verticalCauchyIntegral F c + verticalCauchyIntegral (fun z => F (-z)) c = 2*π*F 0 := by
  let K (w : ℂ) := F w/w
  let L (t : ℝ) := K (-(c:ℂ)+t*I)
  have hs := verticalCauchyIntegral_sub_neg (fun z _ => hF.analyticAt z) hc hD hbound
  have hl : (∫ t, L t) = -verticalCauchyIntegral (fun z => F (-z)) c := by
    rw [← integral_neg_eq_self (f := L)]
    unfold verticalCauchyIntegral
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with t
    dsimp only [L,K]
    rw [Complex.ofReal_neg,show -(c:ℂ)+ -(t:ℂ)*I = -((c:ℂ)+t*I) by ring, div_neg]
  have hleft : verticalCauchyIntegral F (-c) = ∫ t, L t := by simp only [verticalCauchyIntegral,Complex.ofReal_neg,L,K]
  rw [hleft,hl,sub_neg_eq_add] at hs
  exact hs

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis


end

section


open Complex Real Set Filter MeasureTheory
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

theorem integral_verticalLine_eq_of_strip {F : ℂ → ℂ} {a b D : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Icc a b}) (hD : 0 ≤ D)
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖F ((x:ℂ)+t*I)‖ ≤ D/(1+t^2)) :
    (∫ t : ℝ, F ((a:ℂ)+t*I)) = ∫ t : ℝ, F ((b:ℂ)+t*I) := by
  let V (x t : ℝ) := F ((x:ℂ)+t*I)
  let E (y : ℝ) := ∫ x in a..b, V x y
  have hi (x : ℝ) (hx : x ∈ Icc a b) : Integrable (V x) := by
    have hcont : Continuous (V x) := by
      rw [← continuousOn_univ]
      apply hf.continuousOn.comp (by fun_prop)
      intro t _
      simpa using hx
    apply (integrable_inv_one_add_sq.const_mul D).mono' hcont.aestronglyMeasurable
    filter_upwards with t
    exact (hbound x hx t).trans_eq (by ring)
  have he (t : ℝ) : ‖E t‖ ≤ ((b-a)*D)/(1+t^2) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun x => V x t)
      (C := D/(1+t^2)) (fun x hx => hbound x (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hab] using hx)) t)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hh
    exact hh.trans_eq (by ring)
  have ht : Tendsto (fun t : ℝ => ((b-a)*D)/(1+t^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have hEu : Tendsto E atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) (Eventually.of_forall he) ht)
  have hEl : Tendsto (fun t => E (-t)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) (Eventually.of_forall fun t => by simpa only [neg_sq] using he (-t)) ht)
  have ha := intervalIntegral_tendsto_integral (hi a ⟨le_rfl,hab⟩) tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hb := intervalIntegral_tendsto_integral (hi b ⟨hab,le_rfl⟩) tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hI : Tendsto (fun _ : ℝ => I) atTop (𝓝 I) := tendsto_const_nhds
  have H := (((hEl.sub hEu).add (hI.mul hb)).sub (hI.mul ha))
  change Tendsto (fun t : ℝ => E (-t)-E t + I*(∫ y in (-t)..t, V b y)-I*(∫ y in (-t)..t, V a y))
    atTop (𝓝 (0-0 + I*(∫ y, V b y)-I*(∫ y, V a y))) at H
  have H' : ∀ t : ℝ, E (-t)-E t+I*(∫ y in (-t)..t, V b y)-I*(∫ y in (-t)..t, V a y)=0 := by
    intro t
    have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (⟨a,-t⟩:ℂ) (⟨b,t⟩:ℂ)
      (hf.mono (fun z hz => by
        change z.re ∈ Icc a b
        have hr : z.re ∈ uIcc a b := hz.1
        rwa [uIcc_of_le hab] at hr))
    simpa only [E,V,Complex.ofReal_neg,smul_eq_mul] using hh
  have heq := tendsto_nhds_unique H (tendsto_const_nhds.congr' (Eventually.of_forall fun t => (H' t).symm))
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination -heq

theorem integral_verticalLine_eq_of_strip_tail {F : ℂ → ℂ} {a b D T : ℝ} (hab : a≤b)
    (hf : DifferentiableOn ℂ F {z : ℂ | z.re∈Icc a b}) (hD : 0≤D)
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, T≤|t| → ‖F ((x:ℂ)+t*I)‖ ≤ D/(1+t^2)) :
    (∫ t : ℝ, F ((a:ℂ)+t*I)) = ∫ t : ℝ, F ((b:ℂ)+t*I) := by
  let K := Icc a b ×ˢ Icc (-T) T
  let Z (p : ℝ×ℝ) := (p.1:ℂ)+(p.2:ℂ)*I
  have hc : ContinuousOn (fun p : ℝ×ℝ => ‖F (Z p)‖*(1+p.2^2)) K :=
    ((hf.continuousOn.comp (by dsimp [Z]; fun_prop)
      (fun p hp => by simpa [Z] using hp.1)).norm).mul (by fun_prop)
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc
  apply integral_verticalLine_eq_of_strip hab hf (hD.trans (le_max_left D L))
  intro x hx t
  have hpos : 0<1+t^2 := by positivity
  by_cases ht : T≤|t|
  · exact (hbound x hx t ht).trans (div_le_div_of_nonneg_right (le_max_left D L) hpos.le)
  · apply (le_div_iff₀ hpos).mpr
    have hp : (x,t)∈K := ⟨hx, (abs_le.mp (not_le.mp ht).le)⟩
    exact (hL ⟨(x,t),hp,rfl⟩).trans (le_max_right D L)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis


end

section


open Complex Real Set Filter MeasureTheory
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

theorem integral_verticalLine_eq_of_boundary_decay {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Icc a b})
    (ha : Integrable (fun t : ℝ => F ((a : ℂ)+t*I)))
    (hb : Integrable (fun t : ℝ => F ((b : ℂ)+t*I)))
    {w : ℝ → ℝ} (hw : Tendsto w atTop (𝓝 0))
    (hbound : ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc a b, ∀ y ∈ ({-T,T} : Set ℝ),
      ‖F ((x : ℂ)+y*I)‖ ≤ w T) :
    (∫ t : ℝ, F ((a : ℂ)+t*I)) = ∫ t : ℝ, F ((b : ℂ)+t*I) := by
  have A := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have B := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have H := (A.sub B).norm
  have W : Tendsto (fun T => 2*w T*(b-a)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hw.const_mul 2).mul_const (b-a)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (le_of_tendsto_of_tendsto H W (by
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with T hT hT₀
    exact norm_vertical_integral_sub_le_horizontal (l := -T) (u := T) hab (by linarith) (hf.mono fun z hz => hz.1) hT)) (norm_nonneg _)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis


end
