import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumReference
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSeries
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumMeasure
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumDensity

open MeasureTheory Finset Filter

namespace BilateralAnchor

theorem spec_power_avg {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (S : Finset ι) (F : ι → X → ℂ) {C : ℝ}
    (hf : ∀ i ∈ S, Integrable (F i) μ)
    (hp : ∀ i ∈ S, Integrable (fun x => ‖F i x‖ ^ (5 / 2 : ℝ)) μ)
    (h : ∀ x, ∑ i ∈ S, ‖F i x‖ ^ (5 / 2 : ℝ) ≤ C) :
    ∑ i ∈ S, ‖∫ x, F i x ∂μ‖ ^ (5 / 2 : ℝ) ≤ C := by
  calc
    _ ≤ ∑ i ∈ S, ∫ x, ‖F i x‖ ^ (5 / 2 : ℝ) ∂μ := by
      refine sum_le_sum fun i hi => ?_
      apply (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm (F i))
        (by norm_num : (0 : ℝ) ≤ 5 / 2)).trans
      exact (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 5 / 2)).map_integral_le
        (Real.continuous_rpow_const (by norm_num)).continuousOn isClosed_Ici
        (Eventually.of_forall fun _ => norm_nonneg _) (hf i hi).norm (hp i hi)
    _ = ∫ x, ∑ i ∈ S, ‖F i x‖ ^ (5 / 2 : ℝ) ∂μ := (integral_finsetSum S hp).symm
    _ ≤ ∫ _ : X, C ∂μ := integral_mono (integrable_finsetSum S hp) (integrable_const C) h
    _ = C := by simp

theorem spec_power_split (a b c d : ℂ) :
    ‖a - b + Complex.I * (c - d)‖ ^ (5 / 2 : ℝ) ≤
      32 * (‖a‖ ^ (5 / 2 : ℝ) + ‖b‖ ^ (5 / 2 : ℝ) +
        ‖c‖ ^ (5 / 2 : ℝ) + ‖d‖ ^ (5 / 2 : ℝ)) := by
  let M := max (max ‖a‖ ‖b‖) (max ‖c‖ ‖d‖)
  have ha : ‖a‖ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hb : ‖b‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hc : ‖c‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hd : ‖d‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  have h₁ : ‖a - b + Complex.I * (c - d)‖ ≤ 4 * M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith [norm_sub_le a b, norm_sub_le c d]
  have h₂ : (4 : ℝ) ^ (5 / 2 : ℝ) = 32 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h₃ : (0 : ℝ) ≤ 5 / 2 := by norm_num
  refine (Real.rpow_le_rpow (norm_nonneg _) h₁ h₃).trans ?_
  rw [Real.mul_rpow (by norm_num) hM, h₂]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold M
  rw [Real.rpow_max (by positivity) (by positivity) h₃,
    Real.rpow_max (norm_nonneg _) (norm_nonneg _) h₃,
    Real.rpow_max (norm_nonneg _) (norm_nonneg _) h₃]
  have h₄ (z : ℂ) := Real.rpow_nonneg (norm_nonneg z) (5 / 2 : ℝ)
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith [h₄ a, h₄ b, h₄ c, h₄ d]

end BilateralAnchor

open MeasureTheory Finset

namespace BilateralAnchor

private noncomputable def specPowerClip (R x : ℝ) := min 1 (max (x / R) 0)

private theorem specPowerClip_sub {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    specPowerClip R x - specPowerClip R (-x) = x / R := by
  have h₁ : x / R ≤ 1 := (div_le_one hR).mpr (abs_le.mp hx).2
  have h₂ : -x / R ≤ 1 := (div_le_one hR).mpr (by linarith [(abs_le.mp hx).1])
  unfold specPowerClip
  rw [min_eq_right (max_le h₁ zero_le_one), min_eq_right (max_le h₂ zero_le_one),
    neg_div, max_zero_sub_max_neg_zero_eq_self]

private theorem specPowerClip_split {R : ℝ} (hR : 0 < R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    z = (R : ℂ) * ((specPowerClip R z.re : ℂ) - specPowerClip R (-z.re) +
      Complex.I * ((specPowerClip R z.im : ℂ) - specPowerClip R (-z.im))) := by
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub,
    specPowerClip_sub hR ((Complex.abs_re_le_norm z).trans hz),
    specPowerClip_sub hR ((Complex.abs_im_le_norm z).trans hz),
    Complex.ofReal_div, Complex.ofReal_div]
  have hne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  calc
    z = (z.re : ℂ) + z.im * Complex.I := (Complex.re_add_im z).symm
    _ = _ := by field_simp

/-- Upgrade the restriction bound for continuous densities in the unit
interval to all continuous complex tests bounded on the measure's support. -/
theorem spec_complex_power {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (S : Finset ι) (v : ι → X → ℂ) (hv : ∀ i, Continuous (v i)) (C : ℝ)
    (h : ∀ g : X → ℝ, Continuous g → (∀ t, g t ∈ Set.Icc (0 : ℝ) 1) →
      ∑ i ∈ S, ‖∫ t, (g t : ℂ) * v i t ∂μ‖ ^ (5 / 2 : ℝ) ≤ C)
    (g : X → ℂ) (hg : Continuous g) (R : ℝ) (hR : 0 < R) (hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ R) :
    ∑ i ∈ S, ‖∫ t, g t * v i t ∂μ‖ ^ (5 / 2 : ℝ) ≤ R ^ (5 / 2 : ℝ) * (128 * C) := by
  let a (t : X) := specPowerClip R (g t).re
  let b (t : X) := specPowerClip R (-(g t).re)
  let c (t : X) := specPowerClip R (g t).im
  let d (t : X) := specPowerClip R (-(g t).im)
  have hc : Continuous (specPowerClip R) := by unfold specPowerClip; fun_prop
  have ha : Continuous a := hc.comp (Complex.continuous_re.comp hg)
  have hb' : Continuous b := hc.comp (Complex.continuous_re.comp hg).neg
  have hc' : Continuous c := hc.comp (Complex.continuous_im.comp hg)
  have hd : Continuous d := hc.comp (Complex.continuous_im.comp hg).neg
  have hr (x : ℝ) : specPowerClip R x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩
  let T (u : X → ℝ) (i : ι) := ∫ t, (u t : ℂ) * v i t ∂μ
  have hi (u : X → ℝ) (hu : Continuous u) (i : ι) :
      Integrable (fun t => (u t : ℂ) * v i t) μ :=
    ((Complex.continuous_ofReal.comp hu).mul (hv i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (i : ι) : (∫ t, g t * v i t ∂μ) =
      (R : ℂ) * (T a i - T b i + Complex.I * (T c i - T d i)) := by
    calc
      _ = ∫ t, (R : ℂ) * ((a t : ℂ) * v i t - (b t : ℂ) * v i t +
          Complex.I * ((c t : ℂ) * v i t - (d t : ℂ) * v i t)) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hb] with t ht
        have hz : g t = (R : ℂ) * ((a t : ℂ) - b t + Complex.I * ((c t : ℂ) - d t)) :=
          specPowerClip_split hR _ ht
        rw [hz]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_add ((hi a ha i).sub' (hi b hb' i))
          (((hi c hc' i).sub' (hi d hd i)).const_mul _), integral_const_mul,
          integral_sub (hi a ha i) (hi b hb' i), integral_sub (hi c hc' i) (hi d hd i)]
  calc
    _ ≤ ∑ i ∈ S, R ^ (5 / 2 : ℝ) * (32 *
        (‖T a i‖ ^ (5 / 2 : ℝ) + ‖T b i‖ ^ (5 / 2 : ℝ) +
         ‖T c i‖ ^ (5 / 2 : ℝ) + ‖T d i‖ ^ (5 / 2 : ℝ))) := by
      refine sum_le_sum fun i _ => ?_
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Real.mul_rpow hR.le (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (spec_power_split _ _ _ _) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h₁ := h a ha (fun _ => hr _)
      have h₂ := h b hb' (fun _ => hr _)
      have h₃ := h c hc' (fun _ => hr _)
      have h₄ := h d hd (fun _ => hr _)
      unfold T
      linarith

end BilateralAnchor

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d} {j : Bool}

/-- The same restriction constant controls continuous masks of the
reference measure, by averaging translated tests against Haar measure. -/
theorem specEmbedding.orbit_power (e : specEmbedding d hd) (hs : specStable d)
    (α : Measure (ℕ → Solo)) [IsProbabilityMeasure α]
    (μ : Measure specSpace) [IsFiniteMeasure μ] (hw : specWeak d j μ)
    (g : specSpace → ℝ) (hg : Continuous g) (hb : ∀ t, g t ∈ Set.Icc (0:ℝ) 1)
    (S : Finset (specGroup d)) :
    (∑ i ∈ S, ‖∫ t, (g t:ℂ) * specCoord (specRep d i) t ∂e.orbit α μ‖ ^ (5/2:ℝ)) ≤
      specRestriction := by
  let F (i : specGroup d) (x : ℕ → Solo) (t : specSpace) :=
    (g (e.translate (x,t)):ℂ) * specCoord (specRep d i) (e.translate (x,t))
  have hu (i : specGroup d) : Continuous (fun t => (g t:ℂ) * specCoord (specRep d i) t) :=
    (Complex.continuous_ofReal.comp hg).mul (specCoord_continuous _)
  have hf (i : specGroup d) : Continuous (F i).uncurry := (hu i).comp e.translate_continuous
  have hc (i : specGroup d) : Continuous (fun x => ∫ t, F i x t ∂μ) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) (hf i) isCompact_univ
  have he (i : specGroup d) :
      (∫ t, (g t:ℂ) * specCoord (specRep d i) t ∂e.orbit α μ) =
      ∫ x, (∫ t, F i x t ∂μ) ∂α := by
    rw [specEmbedding.orbit,integral_map e.translate_continuous.measurable.aemeasurable
      (hu i).aestronglyMeasurable]
    exact integral_prod _ ((hf i).integrable_of_hasCompactSupport (.of_compactSpace _))
  simp_rw [he]
  apply spec_power_avg α S (fun i x => ∫ t, F i x t ∂μ)
  · exact fun i _ => (hc i).integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro i _
    have hp := (hc i).norm.rpow_const (p := 5/2) (fun _ => .inr (by norm_num))
    exact hp.integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact e.translated_mask hs μ hw g hg hb S

end BilateralAnchor

open Finset Filter Topology
namespace BilateralAnchor

variable {ι : Type*}

private theorem spec_interp_bound {g : ι → ℂ} {C d : ℝ}
    (h : ∀ S : Finset ι, ∑ i ∈ S, ‖g i‖ ^ (5/2 : ℝ) ≤ C) (hd : 0 ≤ d)
    (he : ∀ i, ‖g i‖ ≤ d) :
    (Summable fun i => ‖g i‖ ^ 3) ∧ (∑' i, ‖g i‖ ^ 3) ≤ C * d ^ (1/2 : ℝ) := by
  have hS (S : Finset ι) : (∑ i ∈ S, ‖g i‖ ^ 3) ≤ C * d ^ (1/2 : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h S) (Real.rpow_nonneg hd (1/2 : ℝ)))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← Real.rpow_natCast, show ((3 : ℕ) : ℝ) = 5/2 + 1/2 by norm_num,
      Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (he i) (by norm_num)) (by positivity)
  have hs : Summable fun i => ‖g i‖ ^ 3 := summable_of_sum_le (fun _ => by positivity) hS
  exact ⟨hs, hs.tsum_le_of_sum_le hS⟩

private theorem spec_interp_summable {g : ι → ℂ} {C : ℝ}
    (h : ∀ S : Finset ι, ∑ i ∈ S, ‖g i‖ ^ (5/2 : ℝ) ≤ C) :
    Summable fun i => ‖g i‖ ^ 3 := by
  refine (spec_interp_bound h (d := max 1 C) (by positivity) ?_).1
  intro i
  rcases le_total ‖g i‖ 1 with hi | hi
  · exact le_max_of_le_left hi
  · refine le_max_of_le_right (le_trans ?_ (show ‖g i‖ ^ (5/2 : ℝ) ≤ C by
      simpa using h {i}))
    simpa using Real.rpow_le_rpow_of_exponent_le hi (by norm_num : (1 : ℝ) ≤ 5/2)

theorem spec_interpolate_error {F f : ι → ℂ} {C d : ℝ}
    (h : ∀ S : Finset ι, ∑ i ∈ S, ‖F i‖ ^ (5/2 : ℝ) ≤ C)
    (hf : ∀ S : Finset ι, ∑ i ∈ S, ‖f i‖ ^ (5/2 : ℝ) ≤ C) (hd : 0 ≤ d)
    (he : ∀ i, ‖F i - f i‖ ≤ d) :
    (Summable fun i => ‖F i - f i‖ ^ 3) ∧
      (∑' i, ‖F i - f i‖ ^ 3) ≤ (2 : ℝ) ^ (5/2 : ℝ) * (C+C) * d ^ (1/2 : ℝ) := by
  refine spec_interp_bound (g := fun i => F i - f i) ?_ hd he
  intro S
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (h S) (hf S)) (by positivity))
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  let M := max ‖F i‖ ‖f i‖
  have hm : ‖F i - f i‖ ≤ 2 * M := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hp : (0 : ℝ) ≤ 5/2 := by norm_num
  refine (Real.rpow_le_rpow (norm_nonneg _) hm hp).trans ?_
  unfold M
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_max (norm_nonneg _) (norm_nonneg _) hp]
  exact mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
    (by positivity)

theorem spec_interpolate (F : ℕ → ι → ℂ) (f : ι → ℂ) {C : ℝ}
    (h : ∀ n (S : Finset ι), ∑ i ∈ S, ‖F n i‖ ^ (5/2 : ℝ) ≤ C)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (he : ∀ n i, ‖F n i - f i‖ ≤ δ n) :
    (∀ n, Summable fun i => ‖F n i‖ ^ 3) ∧ (Summable fun i => ‖f i‖ ^ 3) ∧
      Tendsto (fun n => ∑' i, ‖F n i - f i‖ ^ 3) atTop (𝓝 0) := by
  have hi (i : ι) : Tendsto (fun n => F n i) atTop (𝓝 (f i)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => he n i) ht)
  have hf (S : Finset ι) : (∑ i ∈ S, ‖f i‖ ^ (5/2 : ℝ)) ≤ C := by
    have hs : Tendsto (fun n => ∑ i ∈ S, ‖F n i‖ ^ (5/2 : ℝ)) atTop
        (𝓝 (∑ i ∈ S, ‖f i‖ ^ (5/2 : ℝ))) :=
      tendsto_finsetSum S fun i _ => (hi i).norm.rpow_const (.inr (by norm_num))
    exact le_of_tendsto hs (Eventually.of_forall fun n => h n S)
  refine ⟨fun n => spec_interp_summable (h n), spec_interp_summable hf, ?_⟩
  refine squeeze_zero (fun _ => tsum_nonneg fun _ => by positivity)
    (fun n => (spec_interpolate_error (h n) hf (hδ n) (he n)).2) ?_
  simpa only [Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0), mul_zero] using
    (ht.rpow_const (.inr (by norm_num : (0 : ℝ) ≤ 1/2))).const_mul
      ((2 : ℝ) ^ (5/2 : ℝ) * (C+C))

end BilateralAnchor

open Finset Filter Topology

namespace BilateralAnchor

def specApprox3 {ι : Type} (F : ℕ → ι → ℂ) (f : ι → ℂ) : Prop :=
  (∀ n, Summable fun i => ‖F n i‖ ^ 3) ∧
  (Summable fun i => ‖f i‖ ^ 3) ∧
  (∀ n, Summable fun i => ‖F n i - f i‖ ^ 3) ∧
  (∃ D : ℝ, ∀ n, (∑' i, ‖F n i‖ ^ 3) ≤ D) ∧
  Tendsto (fun n => ∑' i, ‖F n i - f i‖ ^ 3) atTop (𝓝 0)

theorem spec_approx3 {ι : Type} (F : ℕ → ι → ℂ) (f : ι → ℂ) {C : ℝ}
    (h : ∀ n (S : Finset ι), ∑ i ∈ S, ‖F n i‖ ^ (5/2 : ℝ) ≤ C)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (he : ∀ n i, ‖F n i - f i‖ ≤ δ n) : specApprox3 F f := by
  obtain ⟨hs, hf, hlim⟩ := spec_interpolate F f h δ hδ ht he
  refine ⟨hs, hf, ?_, ?_, hlim⟩
  · have hb (S : Finset ι) : (∑ i ∈ S, ‖f i‖ ^ (5/2 : ℝ)) ≤ C := by
      have hi (i : ι) : Tendsto (fun n => F n i) atTop (𝓝 (f i)) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ => norm_nonneg _) (fun n => he n i) ht)
      have hS : Tendsto (fun n => ∑ i ∈ S, ‖F n i‖ ^ (5/2 : ℝ)) atTop
          (𝓝 (∑ i ∈ S, ‖f i‖ ^ (5/2 : ℝ))) :=
        tendsto_finsetSum S fun i _ => (hi i).norm.rpow_const (.inr (by norm_num))
      exact le_of_tendsto hS (Eventually.of_forall fun n => h n S)
    exact fun n => (spec_interpolate_error (h n) hb (hδ n) (he n)).1
  · refine ⟨C * (max 1 C) ^ (1/2 : ℝ), fun n => (hs n).tsum_le_of_sum_le ?_⟩
    intro S
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h n S) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hi : ‖F n i‖ ≤ max 1 C := by
      rcases le_total ‖F n i‖ 1 with hu | hu
      · exact le_max_of_le_left hu
      · refine le_max_of_le_right (le_trans ?_ (show ‖F n i‖ ^ (5/2 : ℝ) ≤ C by
          simpa using h n {i}))
        simpa using Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (1 : ℝ) ≤ 5/2)
    rw [← Real.rpow_natCast, show ((3 : ℕ) : ℝ) = 5/2 + 1/2 by norm_num,
      Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hi (by norm_num)) (by positivity)

end BilateralAnchor

open Finset Filter Topology
namespace BilateralAnchor

/-- Sum first by the pair consisting of a node and the step frequency. -/
private theorem spec_node_bound {G : Type*} [AddCommGroup G]
    (π : G × G → G)
    (hc : ∀ (s : Finset (G × G)) (θ a : G),
      (∀ x ∈ s, (6:ℕ) • (x.1-x.2) = θ) → (∀ x ∈ s, π x = a) → s.card ≤ 12)
    {f k : G → ℂ} (hf : Summable fun i => ‖f i‖ ^ 3) (hk : Summable fun i => ‖k i‖)
    (s : Finset (G × G)) :
    (∑ w ∈ s, ‖f (π w)‖ ^ 3 * ‖k ((6 : ℕ) • (w.1-w.2))‖) ≤
      12 * (∑' i, ‖k i‖) * (∑' i, ‖f i‖ ^ 3) := by
  classical
  let p (w : G × G) := (π w, (6 : ℕ) • (w.1-w.2))
  let u (y : G × G) := ‖f y.1‖ ^ 3 * ‖k y.2‖
  have hu (y) : 0 ≤ u y := by unfold u; positivity
  have hm : Summable u := hf.mul_of_nonneg hk (fun _ => by positivity) (fun _ => norm_nonneg _)
  calc
    _ = ∑ w ∈ s, u (p w) := rfl
    _ ≤ 12 * ∑ y ∈ s.image p, u y := by
      rw [← sum_fiberwise_of_maps_to' (g := p) (t := s.image p)
        (fun x hx => mem_image_of_mem p hx) u, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [sum_const, nsmul_eq_mul]
      have hcard := hc (s.filter fun x => p x = y) y.2 y.1
        (fun _ h => congrArg Prod.snd (mem_filter.mp h).2)
        (fun _ h => congrArg Prod.fst (mem_filter.mp h).2)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hu _)
    _ ≤ 12 * ∑' y, u y :=
      mul_le_mul_of_nonneg_left (hm.sum_le_tsum _ fun _ _ => hu _) (by norm_num)
    _ = _ := by
      rw [mul_assoc, mul_comm (∑' i, ‖k i‖), hf.tsum_mul_tsum hk hm]

/-- Distributing a cube root of the step coefficient among the three factors
permits one application of cubic Hölder on an arbitrary finite set. -/
private theorem spec_holder_four {ι : Type*} (s : Finset ι) (f g h k : ι → ℂ) :
    ‖∑ w ∈ s, f w * g w * h w * k w‖ ^ 3 ≤
      (∑ w ∈ s, ‖f w‖^3 * ‖k w‖) * (∑ w ∈ s, ‖g w‖^3 * ‖k w‖) *
        (∑ w ∈ s, ‖h w‖^3 * ‖k w‖) := by
  choose r hr using fun w => IsAlgClosed.exists_pow_nat_eq (k w) (by decide : 0 < (3 : ℕ))
  have hn (w) : ‖r w‖^3 = ‖k w‖ := by rw [← norm_pow, hr]
  have he (w) : f w * r w * (g w * r w) * (h w * r w) = f w * g w * h w * k w := by
    rw [← hr]
    ring
  simpa only [he, norm_mul, mul_pow, hn] using
    spec_holder s (fun w => f w * r w) (fun w => g w * r w) (fun w => h w * r w)

theorem spec_series_bound {d : ℕ → specFrame} (hs : specStable d)
    {f g h k : specGroup d → ℂ}
    (hf : Summable fun i => ‖f i‖ ^ 3) (hg : Summable fun i => ‖g i‖ ^ 3)
    (hh : Summable fun i => ‖h i‖ ^ 3) (hk : Summable fun i => ‖k i‖) :
    ‖specSeries f g h k‖ ^ 3 ≤ (12 * (∑' x, ‖k x‖))^3 *
      (∑' x, ‖f x‖^3) * (∑' x, ‖g x‖^3) * (∑' x, ‖h x‖^3) := by
  have ht : Tendsto (fun s : Finset (specGroup d × specGroup d) =>
      ∑ w ∈ s, f w.1 * g w.2 * h (-(w.1+w.2)) * k ((6 : ℕ) • (w.1-w.2))) atTop
        (𝓝 (specSeries f g h k)) := (spec_summable hs hf hg hh hk).hasSum
  refine le_of_tendsto (ht.norm.pow 3) (Eventually.of_forall fun s => ?_)
  have h₁ := spec_node_bound Prod.fst hs.fibre_fst hf hk s
  have h₂ := spec_node_bound Prod.snd hs.fibre_snd hg hk s
  have h₃ := spec_node_bound (fun w => -(w.1+w.2)) hs.fibre_neg_add hh hk s
  refine (spec_holder_four s (fun w => f w.1) (fun w => g w.2) (fun w => h (-(w.1+w.2)))
    (fun w => k ((6 : ℕ) • (w.1-w.2)))).trans ?_
  refine (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
    (by positivity) (by positivity)).trans_eq ?_
  ring

end BilateralAnchor

open Filter Topology
namespace BilateralAnchor

private theorem spec_cube_vanish {u : ℕ → ℂ} (E : ℕ → ℝ)
    (he : Tendsto E atTop (𝓝 0)) (h : ∀ n, ‖u n‖ ^ 3 ≤ E n) :
    Tendsto u atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he.eventually (gt_mem_nhds (pow_pos hε 3))] with n hn
  rw [dist_zero_right]
  exact lt_of_not_ge fun hle => hn.not_ge ((pow_le_pow_left₀ hε.le hle 3).trans (h n))

/-- Cubic approximation of each long-variable spectrum suffices for convergence
of the series with any fixed absolutely summable step spectrum. -/
theorem spec_series_continuous {d : ℕ → specFrame} (hs : specStable d)
    {F G H : ℕ → specGroup d → ℂ} {f g h k : specGroup d → ℂ}
    (hF : specApprox3 F f) (hG : specApprox3 G g) (hH : specApprox3 H h)
    (hk : Summable fun i => ‖k i‖) :
    Tendsto (fun n => specSeries (F n) (G n) (H n) k) atTop (𝓝 (specSeries f g h k)) := by
  let K := (12 * (∑' i, ‖k i‖)) ^ 3
  let A := ∑' i, ‖f i‖ ^ 3
  let B := ∑' i, ‖g i‖ ^ 3
  obtain ⟨D, hD⟩ := hG.2.2.2.1
  obtain ⟨E, hE⟩ := hH.2.2.2.1
  have hK : 0 ≤ K := by unfold K; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hD' : 0 ≤ D := le_trans (by positivity) (hD 0)
  have ht₁ : Tendsto (fun n => specSeries (fun i => F n i - f i) (G n) (H n) k)
      atTop (𝓝 0) := by
    refine spec_cube_vanish (fun n => K * (∑' i, ‖F n i - f i‖^3) * D * E) ?_ ?_
    · simpa only [mul_zero, zero_mul] using
        (((hF.2.2.2.2.const_mul K).mul_const D).mul_const E)
    · intro n
      refine (spec_series_bound hs (f := fun i => F n i - f i)
        (hF.2.2.1 n) (hG.1 n) (hH.1 n) hk).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hD n) (by positivity))
        (hE n) (by positivity) (by positivity)
  have ht₂ : Tendsto (fun n => specSeries f (fun i => G n i - g i) (H n) k)
      atTop (𝓝 0) := by
    refine spec_cube_vanish (fun n => K * A * (∑' i, ‖G n i - g i‖^3) * E) ?_ ?_
    · simpa only [mul_zero, zero_mul] using
        ((hG.2.2.2.2.const_mul (K*A)).mul_const E)
    · intro n
      refine (spec_series_bound hs (g := fun i => G n i - g i)
        hF.2.1 (hG.2.2.1 n) (hH.1 n) hk).trans ?_
      exact mul_le_mul_of_nonneg_left (hE n) (by positivity)
  have ht₃ : Tendsto (fun n => specSeries f g (fun i => H n i - h i) k)
      atTop (𝓝 0) := by
    refine spec_cube_vanish (fun n => K * A * B * (∑' i, ‖H n i - h i‖^3)) ?_ ?_
    · simpa only [mul_zero] using hH.2.2.2.2.const_mul (K*A*B)
    · exact fun n => spec_series_bound hs (h := fun i => H n i - h i)
        hF.2.1 hG.2.1 (hH.2.2.1 n) hk
  have ht := (((ht₁.add ht₂).add ht₃).add_const (specSeries f g h k))
  simp only [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hs₁ := spec_summable hs (f := fun i => F n i - f i)
    (hF.2.2.1 n) (hG.1 n) (hH.1 n) hk
  have hs₂ := spec_summable hs (g := fun i => G n i - g i)
    hF.2.1 (hG.2.2.1 n) (hH.1 n) hk
  have hs₃ := spec_summable hs (h := fun i => H n i - h i)
    hF.2.1 hG.2.1 (hH.2.2.1 n) hk
  have hs₀ := spec_summable hs hF.2.1 hG.2.1 hH.2.1 hk
  unfold specSeries
  rw [← hs₁.tsum_add hs₂, ← (hs₁.add hs₂).tsum_add hs₃,
    ← ((hs₁.add hs₂).add hs₃).tsum_add hs₀]
  exact tsum_congr fun w => by ring

end BilateralAnchor

open MeasureTheory Filter Topology Finset
open scoped Pointwise ComplexConjugate

namespace BilateralAnchor

private def specPolyRel (t : specSpace) : Prop :=
  (∀ c c' : specCode, specCoord (c+c') t = specCoord c t * specCoord c' t) ∧ specCoord 0 t = 1

private abbrev specPolyDomain := {t : specSpace // specPolyRel t}

private def specPolyCoord (c : specCode) (t : specPolyDomain) : ℂ :=
  specCoord c t.val

private def specPolySpan := Submodule.span ℂ (Set.range specPolyCoord)

private theorem specPolySpan_mem (c : specCode) : specPolyCoord c ∈ specPolySpan :=
  Submodule.subset_span ⟨c, rfl⟩

private theorem specPolySpan_mul {u v : specPolyDomain → ℂ}
    (hu : u ∈ specPolySpan) (hv : v ∈ specPolySpan) : u * v ∈ specPolySpan := by
  unfold specPolySpan at hu hv
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    obtain ⟨c, rfl⟩ := hu
    obtain ⟨c', rfl⟩ := hv
    have h : specPolyCoord c * specPolyCoord c' = specPolyCoord (c+c') :=
      funext fun t => (t.property.1 c c').symm
    rw [h]
    exact specPolySpan_mem _
  | zero_left => rw [zero_mul]; exact specPolySpan.zero_mem
  | zero_right => rw [mul_zero]; exact specPolySpan.zero_mem
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact specPolySpan.add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact specPolySpan.add_mem h₁ h₂
  | smul_left z _ _ _ _ h => rw [smul_mul_assoc]; exact specPolySpan.smul_mem z h
  | smul_right z _ _ _ _ h => rw [mul_smul_comm]; exact specPolySpan.smul_mem z h

private noncomputable def specPolyCC (c : specCode) : C(specSpace, ℂ) :=
  ⟨specCoord c, specCoord_continuous c⟩

private theorem specPolyCC_sep :
    (StarAlgebra.adjoin ℂ (Set.range specPolyCC)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨c, hc⟩ : ∃ c, specPolyCC c x ≠ specPolyCC c y := by
    by_contra! he
    exact hxy (funext fun c => Subtype.ext (he c))
  exact ⟨_, ⟨specPolyCC c, StarAlgebra.subset_adjoin ℂ _ ⟨c, rfl⟩, rfl⟩, hc⟩

private theorem specPolyCC_span (f : C(specSpace, ℂ))
    (hf : f ∈ StarAlgebra.adjoin ℂ (Set.range specPolyCC)) :
    (fun t : specPolyDomain => f t.val) ∈ specPolySpan := by
  change f ∈ Algebra.adjoin ℂ (Set.range specPolyCC ∪ star (Set.range specPolyCC)) at hf
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨c, rfl⟩ | hg
    · exact specPolySpan_mem c
    obtain ⟨c, hc⟩ := Set.mem_star.mp hg
    have he : g = star (specPolyCC c) := by rw [hc, star_star]
    have h : (fun t : specPolyDomain => g t.val) = specPolyCoord (-c) := by
      funext t
      rw [he]
      change conj (specCoord c t.val) = specCoord (-c) t.val
      apply mul_left_cancel₀ (show specCoord c t.val ≠ 0 from norm_pos_iff.mp (by simp))
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_specCoord, ← t.property.1, add_neg_cancel,
        t.property.2]
      simp
    rw [h]
    exact specPolySpan_mem _
  | algebraMap z =>
    have h : (fun t : specPolyDomain => algebraMap ℂ C(specSpace, ℂ) z t.val) =
        z • specPolyCoord 0 := by
      funext t
      change z = z * specCoord 0 t.val
      rw [t.property.2, mul_one]
    rw [h]
    exact specPolySpan.smul_mem _ (specPolySpan_mem _)
  | add f g _ _ hf hg => exact specPolySpan.add_mem hf hg
  | mul f g _ _ hf hg => exact specPolySpan_mul hf hg

private theorem spec_poly_near (f : specSpace → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset specCode, ∃ b : specCode → ℂ, ∀ t, specPolyRel t →
      ‖(∑ c ∈ S, b c * specCoord c t) - (f t : ℂ)‖ ≤ ε := by
  let A := StarAlgebra.adjoin ℂ (Set.range specPolyCC)
  let u : C(specSpace, ℂ) := ⟨fun t => (f t : ℂ), Complex.continuous_ofReal.comp hf⟩
  have hu : u ∈ A.topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A specPolyCC_sep]
    exact StarSubalgebra.mem_top
  have hu' : u ∈ closure (A : Set C(specSpace, ℂ)) := hu
  obtain ⟨v, hv, hvu⟩ := Metric.mem_closure_iff.mp hu' ε hε
  rw [dist_comm, dist_eq_norm] at hvu
  have hmem := specPolyCC_span v hv
  unfold specPolySpan at hmem
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  refine ⟨a.support, fun c => a c, fun t ht => ?_⟩
  have he : (∑ c ∈ a.support, a c * specCoord c t) = v t := by
    have he' := congrFun ha (⟨t, ht⟩ : specPolyDomain)
    simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, specPolyCoord] using he'
  rw [he]
  exact (ContinuousMap.norm_coe_le_norm (v-u) t).trans hvu.le

/-- Continuous approximation followed by Stone-Weierstrass gives finite
frequency sums with a common bound on the character locus. -/
theorem spec_poly (μ : Measure specSpace) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, (∀ c c' : specCode, specCoord (c+c') t = specCoord c t * specCoord c' t) ∧
      specCoord 0 t = 1)
    (g : specSpace → ℝ) (hg : Measurable g) (hb : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ S : ℕ → Finset specCode, ∃ b : ℕ → specCode → ℂ,
      (∀ n, ∀ᵐ t ∂μ, ‖∑ c ∈ S n, b n c * specCoord c t‖ ≤ 2) ∧
      Tendsto (fun n => ∫ t, ‖(∑ c ∈ S n, b n c * specCoord c t) - (g t : ℂ)‖ ∂μ)
        atTop (𝓝 0) := by
  obtain ⟨f, hf, hfb, ht⟩ := spec_density_approx μ g hg hb
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  choose S b hn using fun n => spec_poly_near (f n) (hf n) (e n) (by unfold e; positivity)
  let F (n : ℕ) (t : specSpace) := ∑ c ∈ S n, b n c * specCoord c t
  refine ⟨S, b, ?_, ?_⟩
  · intro n
    filter_upwards [hμ] with t h
    have ht₁ : ‖(f n t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfb n t).1]
      exact (hfb n t).2
    have ht₂ : e n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    exact (norm_le_norm_sub_add (F n t) (f n t : ℂ)).trans
      ((add_le_add ((hn n t h).trans ht₂) ht₁).trans (by norm_num))
  · have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hz : Tendsto (fun n => μ.real Set.univ * e n + ∫ t, |f n t - g t| ∂μ)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_add] using (he.const_mul (μ.real Set.univ)).add ht
    refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) ?_ hz
    intro n
    have hg' : Integrable g μ := Integrable.of_mem_Icc 0 1 hg.aemeasurable (ae_of_all μ hb)
    have hf' : Integrable (f n) μ := Integrable.of_mem_Icc 0 1 (hf n).measurable.aemeasurable
      (ae_of_all μ (hfb n))
    have hF : Continuous (F n) := continuous_finsetSum _ fun c _ =>
      continuous_const.mul (specCoord_continuous c)
    have hi : Integrable (F n) μ :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi' : Integrable (fun t => |f n t - g t|) μ := (hf'.sub hg').abs
    calc
      _ ≤ ∫ t, e n + |f n t - g t| ∂μ := by
        refine integral_mono_ae (hi.sub hg'.ofReal).norm ((integrable_const _).add hi') ?_
        filter_upwards [hμ] with t h
        have ht₁ : ‖(f n t : ℂ) - (g t : ℂ)‖ = |f n t - g t| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (norm_sub_le_norm_sub_add_norm_sub (F n t) (f n t : ℂ) (g t : ℂ)).trans
          (add_le_add (hn n t h) ht₁.le)
      _ = _ := by rw [integral_add (integrable_const _) hi', integral_const, smul_eq_mul]

end BilateralAnchor

open MeasureTheory Filter Topology Finset

namespace BilateralAnchor

noncomputable def specPolynomial (S : Finset specCode) (b : specCode → ℂ) (t : specSpace) : ℂ :=
  ∑ c ∈ S, b c * specCoord c t

theorem specPolynomial_continuous (S : Finset specCode) (b : specCode → ℂ) :
    Continuous (specPolynomial S b) :=
  continuous_finsetSum _ fun c _ => continuous_const.mul (specCoord_continuous c)

/-- The positive scale `m + 1` treats all nonnegative bounds uniformly. -/
theorem spec_poly_scale (μ : Measure specSpace) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, (∀ c c' : specCode, specCoord (c+c') t = specCoord c t * specCoord c' t) ∧
      specCoord 0 t = 1)
    (g : specSpace → ℝ) (hg : Measurable g) (m : ℝ) (hm : 0 ≤ m)
    (hb : ∀ t, 0 ≤ g t ∧ g t ≤ m) :
    ∃ S : ℕ → Finset specCode, ∃ b : ℕ → specCode → ℂ,
      (∀ n, ∀ᵐ t ∂μ, ‖specPolynomial (S n) (b n) t‖ ≤ 2 * (m + 1)) ∧
      Tendsto (fun n => ∫ t, ‖specPolynomial (S n) (b n) t - (g t : ℂ)‖ ∂μ)
        atTop (𝓝 0) := by
  have hp : 0 < m + 1 := by positivity
  let u (t : specSpace) := g t / (m + 1)
  have hu : Measurable u := hg.div_const _
  have hub (t : specSpace) : u t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hb t).1 hp.le, (div_le_one hp).mpr ((hb t).2.trans (by linarith))⟩
  obtain ⟨S, b, hF, ht⟩ := spec_poly μ hμ u hu hub
  let a (n : ℕ) (c : specCode) := ((m + 1 : ℝ) : ℂ) * b n c
  have ha (n : ℕ) (t : specSpace) : specPolynomial (S n) (a n) t =
      ((m + 1 : ℝ) : ℂ) * (∑ c ∈ S n, b n c * specCoord c t) := by
    simp only [specPolynomial, a, mul_assoc, mul_sum]
  refine ⟨S, a, ?_, ?_⟩
  · intro n
    filter_upwards [hF n] with t ht'
    rw [ha, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, mul_comm]
    exact mul_le_mul_of_nonneg_right ht' hp.le
  · have ht' := ht.const_mul (m + 1)
    rw [mul_zero] at ht'
    refine ht'.congr' (Eventually.of_forall fun n => ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all μ fun t => ?_)
    have he : ((m + 1 : ℝ) : ℂ) * (u t : ℂ) = (g t : ℂ) := by
      rw [← Complex.ofReal_mul, show (m + 1) * u t = g t from mul_div_cancel₀ _ hp.ne']
    dsimp only
    rw [ha, ← he, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]

end BilateralAnchor

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

noncomputable def specTest (d : ℕ → specFrame) (ρ : Measure specSpace)
    (u : specSpace → ℂ) (i : specGroup d) : ℂ :=
  ∫ t, u t * specCoord (specRep d i) t ∂ρ

theorem spec_test_bound (d : ℕ → specFrame) (ρ : Measure specSpace) [IsFiniteMeasure ρ]
    (u : specSpace → ℂ) (hu : Continuous u)
    (g : specSpace → ℝ) (hg : Measurable g) (m : ℝ) (hb : ∀ t, 0 ≤ g t ∧ g t ≤ m)
    (i : specGroup d) :
    ‖specTest d ρ u i - specTransform d (ρ.withDensity (fun t => ENNReal.ofReal (g t))) i‖ ≤
      ∫ t, ‖u t - (g t:ℂ)‖ ∂ρ := by
  let v := specCoord (specRep d i)
  have hv : Continuous v := specCoord_continuous _
  have h₁ : Integrable (fun t => u t * v t) ρ :=
    (hu.mul hv).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun t => (g t:ℂ) * v t) ρ := by
    refine Integrable.of_bound (by fun_prop) m (ae_of_all _ fun t => ?_)
    simp only [v,norm_mul,norm_specCoord,mul_one,Complex.norm_real,Real.norm_of_nonneg (hb t).1]
    exact (hb t).2
  rw [specTest,specTransform,integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hb _).1,Complex.real_smul]
  rw [← integral_sub h₁ h₂]
  simpa only [v,← sub_mul,norm_mul,norm_specCoord,mul_one] using
    norm_integral_le_integral_norm (μ := ρ) (fun t => u t * v t - (g t:ℂ) * v t)

variable {d : ℕ → specFrame} {hd : specSeq d} {j : Bool}

theorem specEmbedding.reference_power (e : specEmbedding d hd) (hs : specStable d)
    (ρ : Measure specBaseAxis) (α : Measure (ℕ → Solo)) [IsFiniteMeasure ρ]
    [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (μ : Measure specSpace) [IsFiniteMeasure μ] (hw : specWeak d j μ)
    (h : ∀ c, specClass d c ∈ specBase d hd →
      Tendsto (fun k => (d k).coeff (.inl j) c) atTop
        (𝓝 (specMoment (e.reference ρ α) c)))
    (u : specSpace → ℂ) (hu : Continuous u) (R : ℝ) (hR : 0 < R)
    (hb : ∀ᵐ t ∂e.reference ρ α, ‖u t‖ ≤ R) (S : Finset (specGroup d)) :
    (∑ i ∈ S, ‖specTest d (e.reference ρ α) u i‖ ^ (5/2:ℝ)) ≤
      R ^ (5/2:ℝ) * (128 * specRestriction) := by
  rw [e.reference_eq_orbit ρ α μ hw h] at hb ⊢
  exact spec_complex_power _ S (fun i => specCoord (specRep d i)) (fun _ => specCoord_continuous _)
    specRestriction (fun g hg hbg => e.orbit_power hs α μ hw g hg hbg S) u hu R hR hb

end BilateralAnchor

open Filter Finset Topology MeasureTheory
namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d} {j : Bool}

theorem spec_poly_expand (d : ℕ → specFrame) (ρ : Measure specSpace)
    [IsFiniteMeasure ρ] (hρ : specCharMeasure ρ)
    (S : Finset specCode) (b : specCode → ℂ) (x : specGroup d) :
    specTest d ρ (specPolynomial S b) x =
      ∑ c ∈ S, b c * specMoment ρ (c + specRep d x) := by
  unfold specTest specMoment specPolynomial
  simp_rw [sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun c _ => ?_
    rw [integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [hρ] with t ht
    exact (ht.1 _ _).symm
  · exact fun c _ => (continuous_const.mul ((specCoord_continuous c).mul
      (specCoord_continuous _))).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- A single approximation is valid for every fixed step gate. Its cubic
convergence uses the restriction estimate for all continuous masks. -/
theorem specEmbedding.poly_approx (e : specEmbedding d hd) (hs : specStable d)
    (ρ : Measure specBaseAxis) (α : Measure (ℕ → Solo)) [IsFiniteMeasure ρ]
    [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (μ : Measure specSpace) [IsFiniteMeasure μ] (hw : specWeak d j μ)
    (h : ∀ c, specClass d c ∈ specBase d hd →
      Tendsto (fun k => (d k).coeff (.inl j) c) atTop
        (𝓝 (specMoment (e.reference ρ α) c)))
    (g : specSpace → ℝ) (hg : Measurable g) (m : ℝ) (hm : 0 ≤ m) (hb : ∀ t, 0 ≤ g t ∧ g t ≤ m) :
    ∃ (S : ℕ → Finset specCode) (b : ℕ → specCode → ℂ),
      (∀ n, ∀ᵐ t ∂e.reference ρ α, ‖specPolynomial (S n) (b n) t‖ ≤ 2 * (m + 1)) ∧
      Tendsto (fun n => ∫ t, ‖specPolynomial (S n) (b n) t - (g t:ℂ)‖ ∂e.reference ρ α)
        atTop (𝓝 0) ∧
      specApprox3 (fun n => specTest d (e.reference ρ α) (specPolynomial (S n) (b n)))
        (specTransform d ((e.reference ρ α).withDensity (fun t => ENNReal.ofReal (g t)))) := by
  obtain ⟨S,b,hsb,ht⟩ := spec_poly_scale _ (e.reference_char ρ α) g hg m hm hb
  refine ⟨S,b,hsb,ht,?_⟩
  refine spec_approx3 _ _
    (fun n => e.reference_power hs ρ α μ hw h _ (specPolynomial_continuous (S n) (b n))
      _ (by positivity) (hsb n)) _ (fun n => integral_nonneg fun _ => norm_nonneg _) ht ?_
  exact fun n i => spec_test_bound d _ _ (specPolynomial_continuous _ _) g hg m hb i

end BilateralAnchor

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d}

/-- Approximation in both directions, with convergence of all counts.
The index n is common to the two densities and independent of P. -/
theorem spec_polynomial_pair {A : specData d} (ha : specRepresents d A) (hs : specStable d)
    (e : specEmbedding d hd)
    (ρ : Bool → Measure specBaseAxis) (α : Measure (ℕ → Solo))
    [∀ j, IsFiniteMeasure (ρ j)] [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (μ : Bool → Measure specSpace) [∀ j, IsFiniteMeasure (μ j)]
    (hw : ∀ j, specWeak d j (μ j)) (m l : ℝ) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hin : ∀ j, ∃ u v, specSieveInput d hd j (e.reference (ρ j) α) m l u v) :
    ∃ (g : Bool → specSpace → ℝ) (S : Bool → ℕ → Finset specCode)
      (b : Bool → ℕ → specCode → ℂ),
      (∀ j, Measurable (g j) ∧ ∀ t, 0 ≤ g j t ∧ g j t ≤ m) ∧
      (∀ j, ∀ᵐ x ∂ρ j, 1-l ≤ ∫ y, g j (e.liftPoint (x,y)) ∂α) ∧
      (∀ j n, ∀ᵐ t ∂e.reference (ρ j) α, ‖specPolynomial (S j n) (b j n) t‖ ≤ 2 * (m + 1)) ∧
      (∀ j, Tendsto (fun n => ∫ t, ‖specPolynomial (S j n) (b j n) t - (g j t:ℂ)‖
          ∂e.reference (ρ j) α) atTop (𝓝 0)) ∧
      ∀ j, ∃ z : ℕ → ℂ, Tendsto z atTop (𝓝 0) ∧
        ∀ P, Tendsto (fun n =>
          let F := fun i => specTest d (e.reference (ρ i) α) (specPolynomial (S i n) (b i n))
          specSeries (F j) (F j) (F (!j)) (A (.inr P))) atTop (𝓝 (z P)) := by
  obtain ⟨ν,g,_,hg,he,hf,_,hv⟩ := spec_pair_fibres ha hs e ρ α μ hw m l hm hl hin
  choose u v huv using hin
  choose S b hb ht hc using fun j => e.poly_approx hs (ρ j) α (μ j) (hw j)
    (huv j).primes (g j) (hg j).1 m hm (hg j).2
  refine ⟨g,S,b,hg,hf,hb,ht,fun j => ⟨_,hv j,?_⟩⟩
  intro P
  rw [he j,he (!j)]
  exact spec_series_continuous hs (hc j) (hc j) (hc (!j))
    (spec_gate_sum_limits hs hd P (A := A (.inr P)) (ha (.inr P))).1

end BilateralAnchor
