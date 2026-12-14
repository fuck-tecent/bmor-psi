import Mathlib.Analysis.Convex.Intrinsic
import Mathlib
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Data.Finset.Preimage
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.LinearAlgebraSpectralBooks

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/LinearAlgebra/SpectralBooks/AffinePatch.lean -/
section

/- # Centering a Euclidean patch in its affine span -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- A nonempty convex patch admits affine Euclidean coordinates centered at a
relative interior point. This also applies to a singleton in its zero-dimensional span. -/
theorem exists_centered_affinePatch {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) :
    ∃ i : (affineSpan ℝ C).direction →ᵃⁱ[ℝ] E,
      C ⊆ range i ∧ (0 : (affineSpan ℝ C).direction) ∈ interior (i ⁻¹' C) := by
  let A := affineSpan ℝ C
  obtain ⟨x, hx⟩ := hne
  let : Nonempty A := ⟨⟨x, subset_affineSpan ℝ C hx⟩⟩
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := Set.Nonempty.intrinsicInterior hC (show C.Nonempty from ⟨x, hx⟩)
  let e : A.direction ≃ᵃⁱ[ℝ] A := AffineIsometryEquiv.vaddConst ℝ z
  let i := A.subtypeₐᵢ.comp e.toAffineIsometry
  refine ⟨i, ?_, ?_⟩
  · intro y hy
    let y' : A := ⟨y, subset_affineSpan ℝ C hy⟩
    obtain ⟨v, hv⟩ := e.surjective y'
    exact ⟨v, congrArg Subtype.val hv⟩
  · let B : Set A := Subtype.val ⁻¹' C
    change 0 ∈ interior (e.toHomeomorph ⁻¹' B)
    rw [← e.toHomeomorph.preimage_interior]
    change e 0 ∈ interior B
    simpa [e] using hz

end SpectralBooks
end LinearAlgebra
end OAI

end

/- OAI/Analysis/AffineBernstein/SphereIsometry.lean -/
section

namespace OAI

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff ENNReal
namespace AffineBernstein
open intervalIntegral
open scoped Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def linearIsometrySphereHomeomorph (f : E ≃ₗᵢ[ℝ] F) :
    Metric.sphere (0:E) 1 ≃ₜ Metric.sphere (0:F) 1 :=
  f.toHomeomorph.sets (by ext x; simp)

@[simp] lemma linearIsometrySphereHomeomorph_coe (f : E ≃ₗᵢ[ℝ] F)
    (e : Metric.sphere (0:E) 1) :
    ((linearIsometrySphereHomeomorph f e : Metric.sphere (0:F) 1) : F) = f e := rfl

lemma linearIsometrySphere_cone_preimage (f : E ≃ₗᵢ[ℝ] F)
    (s : Set (Metric.sphere (0:F) 1)) :
    f ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) =
      Ioo (0:ℝ) 1 • (Subtype.val '' ((linearIsometrySphereHomeomorph f) ⁻¹' s)) := by
  ext x
  constructor
  · rintro ⟨t,ht,y,⟨e,he,rfl⟩,h⟩
    let d : Metric.sphere (0:E) 1 := ⟨f.symm e,by
      simp⟩
    refine ⟨t,ht,d,⟨d,?_,rfl⟩,?_⟩
    · change linearIsometrySphereHomeomorph f d ∈ s
      have hd : linearIsometrySphereHomeomorph f d = e := by ext; simp [d]
      rwa [hd]
    · apply f.injective
      simpa [d] using h
  · rintro ⟨t,ht,y,⟨e,he,rfl⟩,h⟩
    refine ⟨t,ht,f e,⟨linearIsometrySphereHomeomorph f e,he,rfl⟩,?_⟩
    rw [← h,map_smul]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/- The Haar-induced sphere measure is preserved by every linear isometry.
No surface-measure normalization or Jacobian identity is assumed. -/
theorem linearIsometrySphere_measurePreserving (f : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (linearIsometrySphereHomeomorph f)
      (volume : Measure E).toSphere (volume : Measure F).toSphere := by
  refine ⟨(linearIsometrySphereHomeomorph f).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (linearIsometrySphereHomeomorph f).measurable hs,
    Measure.toSphere_apply' _ ((linearIsometrySphereHomeomorph f).measurable hs),
    Measure.toSphere_apply' _ hs,← linearIsometrySphere_cone_preimage]
  have hp (t : Set F) : volume (f ⁻¹' t) = volume t := by
    calc
      volume (f ⁻¹' t) = (Measure.map f volume) t :=
        (f.toHomeomorph.measurableEmbedding.map_apply volume t).symm
      _ = volume t := congrArg (fun μ : Measure F => μ t) f.measurePreserving.map_eq
  rw [hp,f.toLinearEquiv.finrank_eq]

end AffineBernstein
end

end OAI

end

/- OAI/LinearAlgebra/SpectralBooks/WidthSphere.lean -/
section

/- # Surface measure in the flat diagonal law

The area measure on the unit sphere is scaled by the reciprocal of the mean
support of a unit segment, so that every segment has width equal to its length. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric AffineBernstein
open scoped ENNReal InnerProductSpace

section
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/- The support integral of a unit segment against surface area. -/
def segmentMoment (e : (sphere (0 : E) 1)) := ∫ n : (sphere (0 : E) 1), max 0 ⟪(n : E), (e : E)⟫_ℝ ∂(Measure.toSphere (volume : Measure E))

theorem segmentMoment_pos (e : (sphere (0 : E) 1)) : 0 < segmentMoment e := by
  have he : ‖(e : E)‖ = 1 := by simp
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := e)
  · exact continuous_const.max (continuous_subtype_val.inner continuous_const)
  · exact HasCompactSupport.of_compactSpace _
  · exact fun _ ↦ le_max_left _ _
  · simp [he]

theorem segmentMoment_eq (u v : (sphere (0 : E) 1)) : segmentMoment u = segmentMoment v := by
  let g := Submodule.reflection (ℝ ∙ ((u : E) - v))ᗮ
  have huv : g u = v := Submodule.reflection_sub (by simp)
  have h := (linearIsometrySphere_measurePreserving g).integral_comp
    (linearIsometrySphereHomeomorph g).measurableEmbedding (fun n : (sphere (0 : E) 1) ↦ max 0 ⟪(n : E), (v : E)⟫_ℝ)
  unfold segmentMoment
  convert h using 1
  apply integral_congr_ae
  filter_upwards with n
  simp [← huv, g.inner_map_map]

/- The rotation-invariant surface measure in the sphere formula for mean width. -/
def widthSphereMeasure (e : (sphere (0 : E) 1)) : Measure (sphere (0 : E) 1) := ENNReal.ofReal (segmentMoment e)⁻¹ • (Measure.toSphere (volume : Measure E))

theorem widthSphereMeasure_eq (e v : (sphere (0 : E) 1)) : widthSphereMeasure e = widthSphereMeasure v := by
  simp only [widthSphereMeasure, segmentMoment_eq e v]

instance (e : (sphere (0 : E) 1)) : IsFiniteMeasure (widthSphereMeasure e) :=
  Measure.smul_finite (Measure.toSphere (volume : Measure E)) ENNReal.ofReal_ne_top

instance (e : (sphere (0 : E) 1)) : Measure.IsOpenPosMeasure (widthSphereMeasure e) :=
  Measure.isOpenPosMeasure_smul (Measure.toSphere (volume : Measure E)) (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (segmentMoment_pos e)))

theorem widthSphereMeasure_rotation (e : (sphere (0 : E) 1)) (g : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (linearIsometrySphereHomeomorph g) (widthSphereMeasure e) (widthSphereMeasure e) :=
  (linearIsometrySphere_measurePreserving g).smul_measure _

theorem widthSphereMeasure_segment (e v : (sphere (0 : E) 1)) :
    ∫ n : (sphere (0 : E) 1), max 0 ⟪(n : E), (v : E)⟫_ℝ ∂widthSphereMeasure e = 1 := by
  rw [widthSphereMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (segmentMoment_pos e).le)]
  change (segmentMoment e)⁻¹ * segmentMoment v = 1
  rw [segmentMoment_eq v e, inv_mul_cancel₀ (segmentMoment_pos e).ne']

theorem widthSphereMeasure_segment_from_zero (e : (sphere (0 : E) 1)) (v : E) :
    ∫ n : (sphere (0 : E) 1), max 0 ⟪(n : E), v⟫_ℝ ∂widthSphereMeasure e = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  let w : (sphere (0 : E) 1) := ⟨NormedSpace.normalize v, by simp [NormedSpace.norm_normalize hv]⟩
  have hw : ‖v‖ • (w : E) = v := NormedSpace.norm_smul_normalize v
  calc
    _ = ∫ n : (sphere (0 : E) 1), ‖v‖ * max 0 ⟪(n : E), (w : E)⟫_ℝ ∂widthSphereMeasure e := by
      apply integral_congr_ae
      filter_upwards with n
      conv_lhs => rw [← hw, real_inner_smul_right]
      rw [mul_max_of_nonneg _ _ (norm_nonneg v), mul_zero]
    _ = _ := by rw [integral_const_mul, widthSphereMeasure_segment, mul_one]

theorem widthSphereMeasure_inner (e : (sphere (0 : E) 1)) (v : E) :
    ∫ n : (sphere (0 : E) 1), ⟪(n : E), v⟫_ℝ ∂widthSphereMeasure e = 0 := by
  let g : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have h := (widthSphereMeasure_rotation e g).integral_comp
    (linearIsometrySphereHomeomorph g).measurableEmbedding (fun n : (sphere (0 : E) 1) ↦ ⟪(n : E), v⟫_ℝ)
  simp [g, integral_neg] at h
  linarith

theorem widthSphereMeasure_segment_length (e : (sphere (0 : E) 1)) (x y : E) :
    ∫ n : (sphere (0 : E) 1), max ⟪(n : E), x⟫_ℝ ⟪(n : E), y⟫_ℝ ∂widthSphereMeasure e = dist x y := by
  have hsub : Continuous (fun n : (sphere (0 : E) 1) ↦ max 0 ⟪(n : E), (y - x)⟫_ℝ) :=
    continuous_const.max (continuous_subtype_val.inner continuous_const)
  have hx : Continuous (fun n : (sphere (0 : E) 1) ↦ ⟪(n : E), x⟫_ℝ) := continuous_subtype_val.inner continuous_const
  calc
    _ = ∫ n : (sphere (0 : E) 1), ⟪(n : E), x⟫_ℝ + max 0 ⟪(n : E), (y - x)⟫_ℝ ∂widthSphereMeasure e := by
      apply integral_congr_ae
      filter_upwards with n
      rw [inner_sub_right, add_max, add_zero, add_sub_cancel]
    _ = _ := by
      rw [integral_add (hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hsub.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        widthSphereMeasure_inner, widthSphereMeasure_segment_from_zero, zero_add, dist_eq_norm, norm_sub_rev]

end
end

end SpectralBooks
end LinearAlgebra
end OAI

end

/- OAI/Probability/Perceptron/Sphere/GaussianPolar.lean -/
section

namespace OAI
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace SphericalPerceptronFreeEnergy

-- Model.lean, lines 17 to 17
abbrev Spin (N : ℕ) := EuclideanSpace ℝ (Fin N)

-- Model.lean, lines 25 to 27
def unitSphereLaw (N : ℕ) : Measure (Metric.sphere (0 : Spin N) 1) :=
  let s := (volume : Measure (Spin N)).toSphere
  (s Set.univ)⁻¹ • s

-- Variational/Trial.lean, lines 104 to 108
instance (N : ℕ) : IsProbabilityMeasure (unitSphereLaw (N + 1)) := by
  have : NeZero ((volume : Measure (Spin (N + 1))).toSphere) :=
    ⟨Measure.toSphere_ne_zero volume⟩
  unfold unitSphereLaw
  infer_instance

-- Pressure/FiniteTerminal.lean, lines 342 to 394
abbrev RadialSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

def radialNormalizer (n : ℕ) : ℝ := ((2*Real.pi)^(((n+1 : ℕ) : ℝ)/2))⁻¹

def canonicalRadialDensity (n : ℕ) (b : ℝ) (x : RadialSpace n) : ℝ :=
  radialNormalizer n * Real.exp (-(b/2)*‖x‖^2)

def canonicalRadialMass (n : ℕ) (b : ℝ) : Measure (RadialSpace n) :=
  volume.withDensity (fun x => ENNReal.ofReal (canonicalRadialDensity n b x))

lemma radialNormalizer_pos (n : ℕ) : 0 < radialNormalizer n := by
  unfold radialNormalizer
  positivity

lemma canonicalRadialDensity_pos (n : ℕ) (b : ℝ) (x : RadialSpace n) :
    0 < canonicalRadialDensity n b x := mul_pos (radialNormalizer_pos n) (Real.exp_pos _)

lemma canonicalRadialDensity_continuous (n : ℕ) (b : ℝ) :
    Continuous (canonicalRadialDensity n b) := by unfold canonicalRadialDensity; fun_prop

lemma integrable_exp_neg_norm_sq (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : RadialSpace n => Real.exp (-(b/2)*‖x‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := ((b/2 : ℝ) : ℂ)) (by simpa using half_pos hb) 0 (0 : RadialSpace n)).re
  convert h using 1
  ext x
  simp only [zero_mul,add_zero,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_neg,
    ]
  exact (Complex.exp_ofReal_re _).symm

lemma canonicalRadialDensity_integrable (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (canonicalRadialDensity n b) :=
  (integrable_exp_neg_norm_sq n hb).const_mul _

lemma canonicalRadialDensity_integral (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x, canonicalRadialDensity n b x) = b ^ (-((n+1 : ℕ) : ℝ)/2) := by
  simp only [canonicalRadialDensity]
  rw [integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hb)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [show Real.pi/(b/2) = (2*Real.pi)/b by ring,Real.div_rpow (by positivity) hb.le]
  unfold radialNormalizer
  rw [show -((n+1 : ℕ) : ℝ)/2 = -(((n+1 : ℕ) : ℝ)/2) by ring, Real.rpow_neg hb.le]
  field_simp

instance (n : ℕ) : IsProbabilityMeasure (canonicalRadialMass n 1) := by
  constructor
  rw [canonicalRadialMass,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal
      (canonicalRadialDensity_integrable n (by norm_num : (0:ℝ)<1))
      (Eventually.of_forall fun x => (canonicalRadialDensity_pos n 1 x).le),
    canonicalRadialDensity_integral n (by norm_num : (0:ℝ)<1)]
  simp

-- Sphere/SphereBridge.lean, lines 215 to 245
lemma canonicalRadialDensity_complete_square (n : ℕ) {b : ℝ} (hb : 0 < b)
    (z x : Spin (n+1)) :
    canonicalRadialDensity n b x * Real.exp (inner ℝ z x) =
      Real.exp (‖z‖^2/(2*b)) * canonicalRadialDensity n b (x - b⁻¹ • z) := by
  have he : -(b/2)*‖x‖^2 + inner ℝ z x = ‖z‖^2/(2*b) - (b/2)*‖x-b⁻¹ • z‖^2 := by
    rw [norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hb),mul_pow,real_inner_comm x z]
    field_simp
    ring
  unfold canonicalRadialDensity
  calc
    _ = radialNormalizer n * Real.exp (-(b/2)*‖x‖^2 + inner ℝ z x) := by rw [Real.exp_add]; ring
    _ = _ := by rw [he,Real.exp_sub,neg_mul,Real.exp_neg]; ring

lemma canonicalRadial_linear_integral (n : ℕ) {b : ℝ} (hb : 0 < b)
    (z : Spin (n+1)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (inner ℝ z x)) ∂canonicalRadialMass n b) =
      ENNReal.ofReal (Real.exp (-((n+1:ℕ):ℝ)*Real.log b/2 + ‖z‖^2/(2*b))) := by
  rw [canonicalRadialMass,lintegral_withDensity_eq_lintegral_mul _
    (canonicalRadialDensity_continuous n b).measurable.ennreal_ofReal (by fun_prop)]
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (canonicalRadialDensity_pos n b _).le,
    canonicalRadialDensity_complete_square n hb]
  simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (canonicalRadialDensity n b x)) (b⁻¹ • z)]
  rw [← ofReal_integral_eq_lintegral_ofReal (canonicalRadialDensity_integrable n hb)
    (Eventually.of_forall fun x => (canonicalRadialDensity_pos n b x).le),
    canonicalRadialDensity_integral n hb,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.rpow_def_of_pos hb,← Real.exp_add]
  congr 2
  ring

-- Sphere/SphereHeat.lean, lines 58 to 69
lemma integral_exp_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) (a : ℝ) : (∫ x, Real.exp (a*inner ℝ v x) ∂stdGaussian E)=
      Real.exp (a^2*‖v‖^2/2) := by
  have H := mgf_gaussianReal
    ⟨(innerSL ℝ v).continuous.measurable.aemeasurable,
      IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)⟩ a
  simp only [integral_strongDual_stdGaussian,variance_dual_stdGaussian,innerSL_apply_norm,Real.coe_toNNReal (‖v‖^2) (sq_nonneg ‖v‖),zero_mul,zero_add] at H
  change (∫ x, Real.exp (a*inner ℝ v x) ∂stdGaussian E)=Real.exp (‖v‖^2*a^2/2) at H
  convert H using 1
  congr 1
  ring

section Polar

-- Variational/NormSquareBand.lean, lines 272 to 323
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

lemma polar_lintegral (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ u : Metric.sphere (0:E) 1, ∫⁻ r : Ioi (0:ℝ),
        f ((r:ℝ) • (u:E)) ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) ∂μ.toSphere := by
  let h := homeomorphUnitSphereProd E
  let F : Metric.sphere (0:E) 1 × Ioi (0:ℝ) → ℝ≥0∞ :=
    fun p => f ((p.2:ℝ) • (p.1:E))
  have hF : Measurable F := hf.comp (measurable_snd.subtype_val.smul measurable_fst.subtype_val)
  calc
    _ = ∫⁻ x : ({(0:E)}ᶜ : Set E), f (x:E) ∂μ.comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
        restrict_compl_singleton]
    _ = ∫⁻ p, F p ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      convert (μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp hF) using 1
      apply lintegral_congr
      intro x
      change f (x:E) = f ((h x).2.val • (h x).1.val)
      have he := congrArg Subtype.val (h.symm_apply_apply x)
      exact congrArg f he.symm
    _ = _ := lintegral_prod _ hF.aemeasurable

lemma polar_lintegral_swap (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ r : Ioi (0:ℝ), ∫⁻ u : Metric.sphere (0:E) 1,
        f ((r:ℝ) • (u:E)) ∂μ.toSphere ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := by
  rw [polar_lintegral μ f hf]
  exact lintegral_lintegral_swap
    (hf.comp (measurable_snd.subtype_val.smul measurable_fst.subtype_val)).aemeasurable

def normalizedAngular : Measure (Metric.sphere (0:E) 1) :=
  (μ.toSphere univ)⁻¹ • μ.toSphere

def haarRadiusMeasure : Measure (Ioi (0:ℝ)) :=
  μ.toSphere univ • Measure.volumeIoiPow (Module.finrank ℝ E - 1)

lemma angular_total_ne_zero : μ.toSphere univ ≠ 0 := by
  exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero μ)

lemma polar_lintegral_normalized (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ r : Ioi (0:ℝ), ∫⁻ u : Metric.sphere (0:E) 1,
        f ((r:ℝ) • (u:E)) ∂normalizedAngular μ ∂haarRadiusMeasure μ := by
  rw [haarRadiusMeasure,lintegral_smul_measure]
  simp only [normalizedAngular,lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (angular_total_ne_zero μ)),← mul_assoc,
    ENNReal.mul_inv_cancel (angular_total_ne_zero μ) (measure_ne_top _ _),one_mul]
  exact polar_lintegral_swap μ f hf

-- Variational/NormSquareBand.lean, lines 335 to 346
lemma polar_weighted_lintegral (f : E → ℝ≥0∞) (hf : Measurable f)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g ‖x‖ * f x ∂μ) =
      ∫⁻ r : Ioi (0:ℝ), g r * (∫⁻ u : Metric.sphere (0:E) 1,
        f ((r:ℝ) • (u:E)) ∂normalizedAngular μ) ∂haarRadiusMeasure μ := by
  rw [polar_lintegral_normalized μ (fun x => g ‖x‖ * f x) ((hg.comp measurable_norm).mul hf)]
  apply lintegral_congr
  intro r
  have hnorm (u : Metric.sphere (0:E) 1) : ‖(r:ℝ) • (u:E)‖ = (r:ℝ) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.property]; simp
  simp only [hnorm]
  exact lintegral_const_mul _ ((hf.comp (measurable_subtype_coe.const_smul (r:ℝ))))

end Polar

-- Sphere/GaussianPolar.lean, lines 12 to 72
lemma canonicalRadial_exp_integrable (n : ℕ) (z : Spin (n+1)) :
    Integrable (fun x => Real.exp (inner ℝ z x)) (canonicalRadialMass n 1) := by
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Eventually.of_forall fun x => (Real.exp_pos _).le)).mp
  rw [canonicalRadial_linear_integral n (by norm_num)]
  exact ENNReal.ofReal_ne_top

lemma canonicalRadial_exp_integral (n : ℕ) (z : Spin (n+1)) :
    (∫ x, Real.exp (inner ℝ z x) ∂canonicalRadialMass n 1)=Real.exp (‖z‖^2/2) := by
  have h := canonicalRadial_linear_integral n (b:=1) (by norm_num) z
  rw [←ofReal_integral_eq_lintegral_ofReal (canonicalRadial_exp_integrable n z)
    (Eventually.of_forall fun x => (Real.exp_pos _).le)] at h
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => (Real.exp_pos _).le) (Real.exp_pos _).le).mp
  simpa using h

lemma canonicalRadialMass_eq_stdGaussian (n : ℕ) :
    canonicalRadialMass n 1=stdGaussian (Spin (n+1)) := by
  apply Measure.ext_of_charFun
  funext z
  have hm : mgf (fun x => inner ℝ z x) (canonicalRadialMass n 1)=
      mgf (fun x => inner ℝ z x) (stdGaussian (Spin (n+1))) := by
    funext t
    change (∫ x, Real.exp (t*inner ℝ z x) ∂canonicalRadialMass n 1)=
      (∫ x, Real.exp (t*inner ℝ z x) ∂stdGaussian (Spin (n+1)))
    rw [integral_exp_inner_stdGaussian]
    have h := canonicalRadial_exp_integral n (t • z)
    simp only [real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    exact h
  have hs : integrableExpSet (fun x => inner ℝ z x) (canonicalRadialMass n 1)=univ := by
    apply eq_univ_of_forall
    intro t
    change Integrable (fun x => Real.exp (t*inner ℝ z x)) _
    simpa only [real_inner_smul_left] using canonicalRadial_exp_integrable n (t • z)
  have h := eqOn_complexMGF_of_mgf hm (show (Complex.I:ℂ)∈{w | w.re∈interior
    (integrableExpSet (fun x => inner ℝ z x) (canonicalRadialMass n 1))} by simp [hs])
  simpa only [complexMGF,charFun_apply,real_inner_comm z, mul_comm Complex.I] using h

def gaussianRadialWeight (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (radialNormalizer n * Real.exp (-(1/2:ℝ)*r^2))

def gaussianRadiusLaw (n : ℕ) : Measure (Ioi (0:ℝ)) :=
  (haarRadiusMeasure (volume : Measure (Spin (n+1)))).withDensity
    (fun r => gaussianRadialWeight n r)

lemma stdGaussian_polar_lintegral (n : ℕ) (f : Spin (n+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂stdGaussian (Spin (n+1)))=
      ∫⁻ r : Ioi (0:ℝ), ∫⁻ u : Metric.sphere (0:Spin (n+1)) 1,
        f (r.val • u.val) ∂unitSphereLaw (n+1) ∂gaussianRadiusLaw n := by
  rw [←canonicalRadialMass_eq_stdGaussian,canonicalRadialMass,
    lintegral_withDensity_eq_lintegral_mul _
      (canonicalRadialDensity_continuous n 1).measurable.ennreal_ofReal hf]
  change (∫⁻ x, gaussianRadialWeight n ‖x‖ * f x)=_
  rw [polar_weighted_lintegral volume f hf (gaussianRadialWeight n) (by unfold gaussianRadialWeight; fun_prop)]
  rw [gaussianRadiusLaw,lintegral_withDensity_eq_lintegral_mul _ (by unfold gaussianRadialWeight; fun_prop)]
  · rfl
  · exact Measurable.lintegral_prod_right (hf.comp (measurable_fst.subtype_val.smul measurable_snd.subtype_val))

instance gaussianRadiusLaw_probability (n : ℕ) : IsProbabilityMeasure (gaussianRadiusLaw n) := by
  constructor
  have h := stdGaussian_polar_lintegral n (fun _ => 1) measurable_const
  simpa using h.symm

end SphericalPerceptronFreeEnergy
end
end OAI

end

/- OAI/LinearAlgebra/SpectralBooks/AngularWidth.lean -/
section

/- # Gaussian and spherical forms of mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace
section

section Coordinates
open SphericalPerceptronFreeEnergy

private theorem exists_gaussian_radial_factor (d : ℕ) :
    ∃ k : ℝ, ∀ (f : Spin (d+1) → ℝ) (_ : Measurable f)
      (_ : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r * f x),
      (∫ x, f x ∂stdGaussian (Spin (d+1))) =
        k * ∫ n : sphere (0 : Spin (d+1)) 1, f n.1 ∂(volume : Measure (Spin (d+1))).toSphere := by
  let R := Set.Ioi (0 : ℝ)
  let S := sphere (0 : Spin (d+1)) 1
  let μ := gaussianRadiusLaw d
  let ν := (volume : Measure (Spin (d+1))).toSphere
  let ρ : Measure (R × S) := μ.prod (unitSphereLaw (d+1))
  let scale : R × S → Spin (d+1) := fun p ↦ p.1.1 • p.2.1
  have hm : Measurable scale := measurable_fst.subtype_val.smul measurable_snd.subtype_val
  have he : ρ.map scale = stdGaussian (Spin (d+1)) := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg hm, stdGaussian_polar_lintegral d g hg]
    exact lintegral_prod _ (hg.comp hm).aemeasurable
  refine ⟨(∫ r : R, r.1 ∂μ) * (ν Set.univ)⁻¹.toReal, ?_⟩
  intro f hf hscale
  rw [← he, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  change (∫ p : R × S, f (p.1.1 • p.2.1) ∂μ.prod _) = _
  have hsplit (p : R × S) : f (p.1.1 • p.2.1) = p.1.1 * f p.2.1 := hscale _ p.1.2 _
  simp only [hsplit]
  rw [integral_prod_mul (fun r : R ↦ r.1) (fun n : S ↦ f n.1), unitSphereLaw, integral_smul_measure, smul_eq_mul, mul_assoc]

end Coordinates

open AffineBernstein
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem exists_gaussian_factor (e : (sphere (0 : E) 1)) :
    ∃ k : ℝ, ∀ (f : E → ℝ) (_ : Measurable f)
      (_ : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r * f x),
      (∫ x, f x ∂stdGaussian E) = k * ∫ n : (sphere (0 : E) 1), f n.1 ∂(Measure.toSphere (volume : Measure E)) := by
  have hne : (e : E) ≠ 0 := by
    intro h
    have he : ‖(e : E)‖ = 1 := by simp
    simp [h] at he
  let _ : Nontrivial E := ⟨_, _, hne⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
  let g : EuclideanSpace ℝ (Fin (d+1)) ≃ₗᵢ[ℝ] E := by
    change EuclideanSpace ℝ (Fin d.succ) ≃ₗᵢ[ℝ] E
    rw [← hd]
    exact (stdOrthonormalBasis ℝ E).repr.symm
  obtain ⟨k, hk⟩ := exists_gaussian_radial_factor d
  refine ⟨k, fun f hf hscale ↦ ?_⟩
  have hgm : MeasurePreserving g (stdGaussian _) (stdGaussian E) :=
    ⟨g.continuous.measurable, stdGaussian_map g⟩
  have h₁ := hgm.integral_comp g.toHomeomorph.measurableEmbedding f
  have h₂ := (linearIsometrySphere_measurePreserving g).integral_comp
    (linearIsometrySphereHomeomorph g).measurableEmbedding (fun n : (sphere (0 : E) 1) ↦ f n.1)
  rw [← h₁, ← h₂]
  exact hk (f ∘ g) (hf.comp g.continuous.measurable) (fun r hr x ↦ by
    simp only [Function.comp_apply, map_smul, hscale r hr])

/- The normalized spherical integral agrees with the Gaussian width integral for
any measurable, positively homogeneous integrand of degree one. -/
theorem gaussian_integral_eq_widthSphereMeasure (e : (sphere (0 : E) 1)) (f : E → ℝ) (hf : Measurable f)
    (hscale : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r * f x) :
    Real.sqrt (2 * Real.pi) * (∫ x, f x ∂stdGaussian E) =
      ∫ n : (sphere (0 : E) 1), f n.1 ∂widthSphereMeasure e := by
  classical
  obtain ⟨k, hk⟩ := exists_gaussian_factor e
  let seg (x : E) := max 0 ⟪x, (e : E)⟫
  have hseg : Real.sqrt (2 * Real.pi) * (∫ x, seg x ∂stdGaussian E) = 1 := by
    simpa only [meanWidth, support, Finset.sup'_insert (Finset.singleton_nonempty _),
      Finset.sup'_singleton, inner_zero_right, dist_zero_left, seg,
      mem_sphere_zero_iff_norm.mp e.prop] using meanWidth_pair (0 : E) (e : E)
  have hmoment := hk seg (measurable_const.max (by fun_prop)) (fun r hr x ↦ by
    simp [seg, real_inner_smul_left, mul_max_of_nonneg _ _ hr.le])
  change (∫ x, seg x ∂stdGaussian E) = k * segmentMoment e at hmoment
  rw [hmoment, ← mul_assoc] at hseg
  have hcal : Real.sqrt (2 * Real.pi) * k = (segmentMoment e)⁻¹ := by
    rw [← one_div, eq_div_iff (segmentMoment_pos e).ne']
    exact hseg
  rw [hk f hf hscale, ← mul_assoc, hcal, widthSphereMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (segmentMoment_pos e).le), smul_eq_mul]

/- The two definitions of mean width in the flat diagonal law. -/
theorem meanWidth_eq_sphereIntegral (e : (sphere (0 : E) 1)) (T : Finset E) (hT : T.Nonempty) :
    meanWidth T hT = ∫ n : (sphere (0 : E) 1), support T hT n.1 ∂widthSphereMeasure e := by
  apply gaussian_integral_eq_widthSphereMeasure
  · have heq : support T hT = T.sup' hT (fun x u ↦ ⟪u, x⟫) := by
      funext u
      exact (Finset.sup'_apply hT (fun (x u : E) ↦ ⟪u, x⟫) u).symm
    rw [heq]
    exact Finset.sup'_induction hT _ (p := fun f : E → ℝ ↦ Measurable f)
      (fun _ hg _ hh ↦ hg.max hh) (fun x _ ↦ by fun_prop)
  · intro r hr x
    unfold support
    simp only [real_inner_smul_left]
    exact (Finset.apply_sup'_eq_sup'_comp hT (r * ·)
      (fun b c ↦ mul_max_of_nonneg b c hr.le) (f := fun v ↦ ⟪x, v⟫)).symm

/- The normal-cone increment on the unit sphere in the width-marginal formula. -/
theorem gaussian_normalConeIntegral_eq_sphereIntegral (e : (sphere (0 : E) 1)) (T : Finset E) (v : E) :
    Real.sqrt (2 * Real.pi) * (∫ w in normalConeAtZero T, max ⟪w, v⟫ 0 ∂stdGaussian E) =
      ∫ n : (sphere (0 : E) 1) in Subtype.val ⁻¹' normalConeAtZero T,
        max ⟪(n : E), v⟫ 0 ∂widthSphereMeasure e := by
  classical
  let C := normalConeAtZero T
  have hm : MeasurableSet C := measurableSet_normalConeAtZero T
  have hs (r : ℝ) (hr : 0 < r) (x : E) : r • x ∈ C ↔ x ∈ C := by
    change (∀ v ∈ T, ⟪r • x, v⟫ ≤ 0) ↔ (∀ v ∈ T, ⟪x, v⟫ ≤ 0)
    simp only [real_inner_smul_left, mul_nonpos_iff, hr.le, not_le_of_gt hr,
      true_and, false_and, or_false]
  have h := gaussian_integral_eq_widthSphereMeasure e
    (C.indicator fun w ↦ max ⟪w, v⟫ 0) ((by fun_prop : Measurable (fun w ↦ max ⟪w, v⟫ 0)).indicator hm)
    (fun r hr x ↦ by
      by_cases hx : x ∈ C
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem ((hs r hr x).2 hx),
          real_inner_smul_left, mul_max_of_nonneg _ _ hr.le]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hs r hr x).1 hx)])
  rw [← integral_indicator hm, ← integral_indicator (hm.preimage measurable_subtype_coe)]
  exact h

/- Translation adds a linear function to the support. Its Gaussian expectation vanishes. -/
theorem meanWidth_translate [DecidableEq E] (T : Finset E) (hT : T.Nonempty) (a : E) :
    meanWidth (T.image (· + a)) (hT.image _) = meanWidth T hT := by
  have heq (u : E) : support (T.image (· + a)) (hT.image _) u =
      support T hT u + ⟪u, a⟫ := by
    simp only [support, Finset.sup'_image, Function.comp_apply, inner_add_right,
      Finset.sup'_add]
  have hlin : (∫ u, ⟪u, a⟫ ∂stdGaussian E) = 0 := by
    simpa only [innerSL_apply_apply, real_inner_comm a] using
      integral_strongDual_stdGaussian (innerSL ℝ a)
  simp only [meanWidth, heq, integral_add (integrable_support T hT)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const a), hlin, add_zero]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/- Embedding the sites linearly and isometrically preserves their mean width,
including when the ambient dimension increases. -/
theorem meanWidth_linearIsometry [DecidableEq F] (i : E →ₗᵢ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  let p := ContinuousLinearMap.adjoint i.toContinuousLinearMap
  have hmap : (stdGaussian F).map p = stdGaussian E := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, integral_map p.continuous.aemeasurable (by fun_prop)]
    simp only [p, ContinuousLinearMap.adjoint_inner_left]
    change charFun (stdGaussian F) (i t) = charFun (stdGaussian E) t
    simp [charFun_stdGaussian]
  have heq (u : F) : support (T.image i) (hT.image _) u = support T hT (p u) := by
    simp only [support, Finset.sup'_image, Function.comp_apply, p,
      ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
  have h := integral_map p.continuous.aemeasurable
    (f := support T hT) (μ := stdGaussian F) (by
      rw [hmap]
      exact (integrable_support T hT).aestronglyMeasurable)
  rw [hmap] at h
  simp only [meanWidth, heq, h]

/- The support-integral mean width is invariant under affine isometric embeddings. -/
theorem meanWidth_affineIsometry [DecidableEq F] (i : E →ᵃⁱ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  have heq : T.image i = (T.image i.linearIsometry).image (· + i 0) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simpa using i.map_vadd (0 : E) x
  rw [show meanWidth (T.image i) (hT.image _) =
      meanWidth ((T.image i.linearIsometry).image (· + i 0)) ((hT.image _).image _) by simp only [← heq],
    meanWidth_translate _ (hT.image _) _, meanWidth_linearIsometry i.linearIsometry T hT]

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

/- OAI/LinearAlgebra/SpectralBooks/PatchPullback.lean -/
section

/- # Restricting finite prices to an affine subspace -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical

/- Intersecting submodularity pulls back along an injection of sites. -/
theorem IntersectingSubmodular.pullback {E F : Type*} [DecidableEq E] [DecidableEq F]
    {δ : Finset F → ℝ} (h : IntersectingSubmodular δ) (f : E → F) (hf : Function.Injective f) :
    IntersectingSubmodular (fun S ↦ δ (S.image f)) := by
  intro A B hI
  simpa only [Finset.image_union, Finset.image_inter A B hf] using
    h (A := A.image f) (B := B.image f) (Finset.image_inter A B hf ▸ hI.image f)

/- Monotonicity of prices is preserved under a relabeling or an identification of sites. -/
theorem monotone_price_image {E F : Type*} [DecidableEq F] {δ : Finset F → ℝ}
    (h : Monotone δ) (f : E → F) : Monotone (fun S : Finset E ↦ δ (S.image f)) :=
  fun _ _ hST ↦ h (Finset.image_subset_image hST)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/- Joint convexity pulls back by any affine map carrying the source patch into
the target patch. In particular this applies to an affine isometry onto the
affine span of a finite configuration. -/
theorem JointlyConvexPriceOn.pullback {C : Set E} {C' : Set F} {δ : Finset F → ℝ}
    (hj : JointlyConvexPriceOn C' δ) (f : E →ᵃ[ℝ] F) (hf : Set.MapsTo f C C') :
    JointlyConvexPriceOn C (fun S ↦ δ (S.image f)) := by
  intro P hP hPC a b ha hb hab
  let pair := fun p : E × E ↦ (f p.1, f p.2)
  have hmap : ∀ p ∈ P.image pair, p.1 ∈ C' ∧ p.2 ∈ C' := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hf (hPC q hq).1, hf (hPC q hq).2⟩
  have h := hj (P.image pair) (hP.image _) hmap a b ha hb hab
  have hcomb (p : E × E) : f (a • p.1 + b • p.2) = a • f p.1 + b • f p.2 := by
    rw [show a = 1-b by linarith, ← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
    exact f.apply_lineMap _ _ _
  simpa only [pair, Finset.image_image, Function.comp_def, hcomb] using h

/- Restrict all the diagonal price laws along an affine isometric embedding. -/
theorem DiagonalPriceLawsOn.comp_affineIsometry {C : Set F} {δ : Finset F → ℝ}
    (H : DiagonalPriceLawsOn C δ) (f : E →ᵃⁱ[ℝ] F) :
    DiagonalPriceLawsOn (f ⁻¹' C) (fun S ↦ δ (S.image f)) where
  monotone := monotone_price_image H.monotone f
  submodular := H.submodular.pullback f f.injective
  jointlyConvex := H.jointlyConvex.pullback f.toAffineMap (fun _ hx ↦ hx)
  wire a ha b hb := by simpa using H.wire (f a) ha (f b) hb
  triangle_le := by
    intro a ha b hb c hc
    simpa using H.triangle_le (f a) ha (f b) hb (f c) hc

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

/- OAI/LinearAlgebra/SpectralBooks/MinkowskiDensity.lean -/
section

/- # From triangle support density to the homogeneous flat diagonal law

Subtracting Gaussian mean width from the price leaves a function unchanged by
addition of triangles. Every linear combination of triangle support functions is
the difference of support functions of two finite Minkowski sums of triangles.
The Lipschitz bound in the support norm then determines the price on every
polytope. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Metric MeasureTheory ProbabilityTheory Filter
open scoped Pointwise Classical Topology

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def InvariantUnder (D : (S : Finset E) → S.Nonempty → ℝ)
    (P : Finset E) (hP : P.Nonempty) : Prop :=
  ∀ (S : Finset E) (hS : S.Nonempty), D (S + P) (hS.add hP) = D S hS

omit [InnerProductSpace ℝ E] in
private theorem invariantUnder_zero (D : (S : Finset E) → S.Nonempty → ℝ) :
    InvariantUnder D {0} (Finset.singleton_nonempty _) := by
  intro S hS
  simp [show ({0} : Finset E) = 0 from rfl]

omit [InnerProductSpace ℝ E] in
private theorem invariantUnder_add {D : (S : Finset E) → S.Nonempty → ℝ}
    {P Q : Finset E} {hP : P.Nonempty} {hQ : Q.Nonempty}
    (hp : InvariantUnder D P hP) (hq : InvariantUnder D Q hQ) :
    InvariantUnder D (P + Q) (hP.add hQ) := by
  intro S hS
  simpa only [add_assoc] using (hq (S + P) (hS.add hP)).trans (hp S hS)

private theorem span_difference_of_triangles (D : (S : Finset E) → S.Nonempty → ℝ)
    (htri : ∀ a b c : E, InvariantUnder D {a, b, c} (Finset.insert_nonempty _ _))
    {f : C(sphere (0 : E) 1, ℝ)} (hf : f ∈ Submodule.span ℝ (triangleSupports E)) :
    ∃ (P M : Finset E) (hP : P.Nonempty) (hM : M.Nonempty),
      InvariantUnder D P hP ∧ InvariantUnder D M hM ∧
        f = sphereSupport P hP - sphereSupport M hM := by
  induction hf using Submodule.closure_induction with
  | zero =>
    refine ⟨{0}, {0}, _, _, invariantUnder_zero D, invariantUnder_zero D, ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨P, M, hP, hM, p, m, rfl⟩ := hx
    obtain ⟨Q, N, hQ, hN, q, n, rfl⟩ := hy
    refine ⟨P + Q, M + N, hP.add hQ, hM.add hN, invariantUnder_add p q, invariantUnder_add m n, ?_⟩
    rw [sphereSupport_add P Q hP hQ, sphereSupport_add M N hM hN]
    abel
  | smul_mem r g hg =>
    obtain ⟨a, b, c, rfl⟩ := hg
    let T : Finset E := {a, b, c}
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    have scaled (s : ℝ) (hs : 0 ≤ s) :
        s • sphereSupport T hT =
          sphereSupport {s • a, s • b, s • c} (Finset.insert_nonempty _ _) := by
      ext u
      have h := support_smul T hT (u : E) hs
      change s * support T hT (u : E) = support {s • a, s • b, s • c} (Finset.insert_nonempty _ _) (u : E)
      simpa [T, Finset.image_insert] using h.symm
    by_cases hr : 0 ≤ r
    · refine ⟨{r • a, r • b, r • c}, {0}, _, _, htri _ _ _, invariantUnder_zero D, ?_⟩
      rw [sphereSupport_zero, sub_zero]
      exact scaled r hr
    · refine ⟨{0}, {-r • a, -r • b, -r • c}, _, _, invariantUnder_zero D, htri _ _ _, ?_⟩
      rw [sphereSupport_zero, zero_sub, ← scaled (-r) (by linarith)]
      simp [T]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/- Triangle additivity identifies a support-Lipschitz price on the homogeneous
flat once the continuous triangle supports have dense linear span. -/
theorem price_eq_meanWidth_of_dense_triangleSupports
    (hdense : Dense (Submodule.span ℝ (triangleSupports E) : Set C(sphere (0 : E) 1, ℝ)))
    (δ : Finset E → ℝ)
    (htriangle : ∀ a b c : E, δ {a, b, c} = (dist a b + dist b c + dist c a) / 2)
    (hadd : ∀ (S : Finset E), S.Nonempty → ∀ a b c : E,
      δ (S + {a, b, c}) = δ S + δ {a, b, c})
    (hL : ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
        |δ S - δ T| ≤ C * ε)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  let D (P : Finset E) (hP : P.Nonempty) := δ P - meanWidth P hP
  have tri (a b c : E) : InvariantUnder D {a, b, c} (Finset.insert_nonempty _ _) := by
    intro Q hQ
    simp only [D, hadd Q hQ, htriangle, meanWidth_add Q _ hQ (Finset.insert_nonempty _ _),
      meanWidth_triangle]
    ring
  have h0 : D {0} (Finset.singleton_nonempty _) = 0 := by
    have hp := htriangle (0 : E) 0 0
    have hw := meanWidth_triangle (0 : E) 0 0
    simp at hp hw
    simp [D, hp, hw]
  obtain ⟨C, hC⟩ := hL
  let A := Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E
  have hbound (ε : ℝ) (hε : 0 < ε) : |D S hS| ≤ (C + A) * ε := by
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp (hdense (sphereSupport S hS)) ε hε
    obtain ⟨P, M, hP, hM, p, m, rfl⟩ := span_difference_of_triangles D tri hg
    have hclose (u : E) (hu : u ∈ sphere (0 : E) 1) :
        |support (S + M) (hS.add hM) u - support P hP u| ≤ ε := by
      let v : sphere (0 : E) 1 := ⟨u, hu⟩
      rw [dist_eq_norm] at hd
      have h := ((sphereSupport S hS - (sphereSupport P hP - sphereSupport M hM)).norm_coe_le_norm v).trans hd.le
      change |support S hS u - (support P hP u - support M hM u)| ≤ ε at h
      rw [support_add S M hS hM]
      convert h using 2
      ring
    have hp : D P hP = 0 := by
      have h := (p {0} (Finset.singleton_nonempty _)).trans h0
      simpa only [show ({0} : Finset E) = 0 from rfl, zero_add] using h
    have hm := m S hS
    have hpclose := hC ε hε (S + M) P (hS.add hM) hP hclose
    have hwclose := abs_meanWidth_sub_le (S + M) P (hS.add hM) hP hclose
    calc
      |D S hS| = |(δ (S + M) - δ P) -
          (meanWidth (S + M) (hS.add hM) - meanWidth P hP)| := by
        rw [← hm]
        unfold D at hp ⊢
        congr 1
        linarith
      _ ≤ _ := by
        rw [add_mul]
        exact (abs_sub _ _).trans (add_le_add hpclose hwclose)
  have hz : |D S hS| ≤ 0 := by
    apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε ↦ (C + A) * ε)
    · simpa using (tendsto_const_nhds (x := C + A)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hbound ε hε
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

/- For a homogeneous price, wire normalization and the half-perimeter upper
bound suffice for the flat diagonal law. The three edge segments of a triangle
sum to its difference body, forcing the upper bound to be attained. -/
theorem homogeneousFlatLaw_of_triangle_le
    (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsubmod : IntersectingSubmodular δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S)
    (hpair : ∀ a b : E, δ {a, b} = dist a b)
    (hupper : ∀ a b c : E, δ {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  have hsingle (x : E) : δ {x} = 0 := by simpa using hpair x x
  have hsum := price_add_le_of_jointConvex δ hjoint hscale
  have htrans := price_translate_of_add_le δ hsum hsingle
  have hseg := price_add_segment δ hmono htrans hsubmod hsum hpair
  have htriangle (a b c : E) : δ {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
    apply le_antisymm (hupper a b c)
    have hab : ({0, b - a} : Finset E).Nonempty := Finset.insert_nonempty _ _
    have hbc : ({0, c - b} : Finset E).Nonempty := Finset.insert_nonempty _ _
    have hbody : δ (({a, b, c} : Finset E) + {-a, -b, -c}) =
        dist a b + dist b c + dist c a := by
      rw [triangle_add_neg_eq_segments, hseg _ (hab.add hbc), hseg _ hab, hpair]
      simp [dist_eq_norm']
    have hbound := hsum {a, b, c} {-a, -b, -c} (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
    rw [hbody] at hbound
    have hneg := hupper (-a) (-b) (-c)
    simp only [dist_neg_neg] at hneg
    linarith
  exact price_eq_meanWidth_of_dense_triangleSupports dense_span_triangleSupports δ htriangle
    (price_add_triangle δ hsum hseg htriangle)
    (exists_price_lipschitz_of_jointConvex δ hjoint hmono hscale) S hS

/- The homogeneous case of the flat diagonal law follows from triangle density,
joint convexity, monotonicity, intersecting submodularity and the planar law. -/
theorem homogeneousFlatLaw
    (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsubmod : IntersectingSubmodular δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S)
    (htriangle : ∀ a b c : E, δ {a, b, c} = (dist a b + dist b c + dist c a) / 2)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  apply homogeneousFlatLaw_of_triangle_le δ hjoint hmono hsubmod hscale _ _ S hS
  · intro a b
    simpa [dist_comm b a] using htriangle a b b
  · exact fun a b c ↦ (htriangle a b c).le

end

end SpectralBooks
end LinearAlgebra
end OAI

end

/- OAI/LinearAlgebra/SpectralBooks/TangentProperties.lean -/
section

/- # Structural properties of tangent diagonal prices

Blowing up a patch at an interior point preserves its finite price
inequalities and makes the limiting price homogeneous. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ D : Finset E → ℝ} {y : E}

theorem IsTangentPriceAt.monotone (ht : IsTangentPriceAt δ y D) (hy : y ∈ interior C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    ⦃S T : Finset E⦄ (hS : S.Nonempty) (hST : S ⊆ T) : D S ≤ D T := by
  apply le_of_tendsto_of_tendsto (ht S hS) (ht T (hS.mono hST))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy T] with h (hh : 0 < h) hTC
  apply div_le_div_of_nonneg_right _ hh.le
  exact hmono (hS.image _) (Finset.image_subset_image hST) hTC

theorem IsTangentPriceAt.intersectingSubmodular (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C)
    (hsubmod : ∀ ⦃A B : Finset E⦄, (A : Set E) ⊆ C → (B : Set E) ⊆ C → (A ∩ B).Nonempty →
      δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B) :
    IntersectingSubmodular D := by
  intro A B hI
  have hA := hI.mono Finset.inter_subset_left
  have hB := hI.mono Finset.inter_subset_right
  have hU := hA.mono (Finset.subset_union_left (s₂ := B))
  apply le_of_tendsto_of_tendsto ((ht _ hU).add (ht _ hI)) ((ht _ hA).add (ht _ hB))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy A,
    eventually_patch_image_subset hy B] with h (hh : 0 < h) hAC hBC
  let g := fun x : E ↦ y + h • x
  have hinj : Function.Injective g := (add_right_injective y).comp (smul_right_injective E hh.ne')
  have heq := Finset.image_inter A B hinj
  have hsub := hsubmod hAC hBC (heq ▸ hI.image g)
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  change δ ((A ∪ B).image g) + δ ((A ∩ B).image g) ≤ _
  rw [Finset.image_union, heq]
  exact hsub

theorem IsTangentPriceAt.jointlyConvex (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C) (hj : JointlyConvexPriceOn C δ) : JointlyConvexPrice D := by
  intro P hP a b ha hb hab
  let M (p : E × E) := a • p.1 + b • p.2
  apply le_of_tendsto_of_tendsto (ht (P.image M) (hP.image _))
    (((ht (P.image Prod.fst) (hP.image _)).const_mul a).add
      ((ht (P.image Prod.snd) (hP.image _)).const_mul b))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy (P.image Prod.fst),
    eventually_patch_image_subset hy (P.image Prod.snd)] with h (hh : 0 < h) h₁ h₂
  let g := fun x : E ↦ y + h • x
  let mapPair := fun p : E × E ↦ (g p.1, g p.2)
  have hin : ∀ p ∈ P.image mapPair, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨h₁ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)),
      h₂ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq))⟩
  have hineq := hj (P.image mapPair) (hP.image _) hin a b ha hb hab
  have hmap (p : E × E) : a • (g p.1) + b • (g p.2) = g (M p) := by
    dsimp [g, M]
    rw [smul_add, smul_add, smul_add, smul_comm a h, smul_comm b h]
    calc
      _ = (a • y + b • y) + (h • a • p.1 + h • b • p.2) := by abel
      _ = _ := by rw [← add_smul, hab, one_smul]
  simp only [Finset.image_image, Function.comp_def, mapPair, hmap] at hineq
  change δ ((P.image M).image g) / _ ≤ a * (δ ((P.image Prod.fst).image g) / _) +
    b * (δ ((P.image Prod.snd).image g) / _)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  simpa only [Finset.image_image, Function.comp_def] using hineq

theorem IsTangentPriceAt.homogeneous (ht : IsTangentPriceAt δ y D)
    (S : Finset E) (hS : S.Nonempty) (t : ℝ) (htpos : 0 < t) :
    D (S.image (t • ·)) = t * D S := by
  have hlim := tangentPrice_rescale (f := fun h : ℝ ↦ δ (S.image fun x ↦ y + h • x))
    (ht S hS) htpos
  apply tendsto_nhds_unique (ht _ (hS.image _))
  simpa only [Finset.image_image, Function.comp_def, smul_smul, mul_comm t] using hlim

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

/- OAI/LinearAlgebra/SpectralBooks/CenteredFlatLaw.lean -/
section

/- # Diagonal prices in a convex Euclidean patch

Rescale the finite price inequalities directly at an interior point. Their
limits have the homogeneous flat law, and the normal-cone estimates integrate
these local price identities along dilations of the configuration. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Topology Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {C : Set E} {δ : Finset E → ℝ}

/- At every interior point the tangent price exists and is normalized mean width. -/
theorem DiagonalPriceLawsOn.hasTangentMeanWidth (H : DiagonalPriceLawsOn C δ) {y : E}
    (hy : y ∈ interior C) : HasTangentMeanWidth δ y := by
  obtain ⟨D, hD⟩ := exists_tangentPriceAt H.jointlyConvex hy (H.singleton (interior_subset hy))
    H.nonneg
  have hpair (a b : E) : D {a,b} = dist a b := by
    have hAB : ({a,b} : Finset E).Nonempty := Finset.insert_nonempty _ _
    apply tendsto_nhds_unique (hD _ hAB)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy {a,b}]
      with h (hh : 0 < h) hsub
    have hmem (x : E) (hx : x ∈ ({a,b} : Finset E)) := hsub (Finset.mem_image_of_mem _ hx)
    simp only [Finset.image_insert, Finset.image_singleton, H.wire _ (hmem a (by simp)) _ (hmem b (by simp)),
      dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  have htriangle (a b c : E) : D {a,b,c} ≤ (dist a b + dist b c + dist c a) / 2 := by
    have hABC : ({a,b,c} : Finset E).Nonempty := Finset.insert_nonempty _ _
    apply le_of_tendsto (hD _ hABC)
    filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy {a,b,c}]
      with h (hh : 0 < h) hsub
    have hmem (x : E) (hx : x ∈ ({a,b,c} : Finset E)) := hsub (Finset.mem_image_of_mem _ hx)
    have htri := H.triangle_le _ (hmem a (by simp)) _ (hmem b (by simp)) _ (hmem c (by simp))
    simp only [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hh] at htri
    simp only [Finset.image_insert, Finset.image_singleton, div_le_iff₀ hh]
    linarith only [htri]
  intro S hS
  have hflat := homogeneousFlatLaw_of_triangle_le D (hD.jointlyConvex hy H.jointlyConvex)
    (fun _ _ hne hst ↦ hD.monotone hy (fun _ _ _ h _ ↦ H.monotone h) hne hst)
    (hD.intersectingSubmodular hy (fun _ _ _ _ hab ↦ H.submodular hab)) hD.homogeneous hpair htriangle S hS
  rw [← hflat]
  exact hD S hS

/- The flat diagonal law with the origin chosen in the relative interior and
adjoined to the finite set of sites. -/
theorem centeredFlatDiagonalLaw (H : DiagonalPriceLawsOn C δ) (hC : Convex ℝ C)
    (h0int : (0 : E) ∈ interior C) (S : Finset E) (hS0 : 0 ∈ S) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S ⟨0,hS0⟩ := by
  have hS : S.Nonempty := ⟨0, hS0⟩
  have hl (t : ℝ) (ht : t ∈ Icc 0 1) (x : E) (hx : x ∈ S) : t • x ∈ C := by
    simpa using hC (interior_subset h0int) (hSC hx)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  apply flatDiagonalLaw_of_tangentMeanWidth δ H.monotone H.submodular hS0
    (H.singleton (interior_subset h0int))
  · intro t ht T hT
    refine H.jointlyConvex.price_union_of_subset_convexHull hC (fun _ _ _ h _ ↦ H.monotone h)
      _ T (hS.image _) ?_ hT
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hl t (Ioo_subset_Icc_self ht) x hx
  · simpa using H.jointlyConvex.convexOn_dilation S hS 0 (convex_Icc (0 : ℝ) 1)
      (fun t ht x hx ↦ by simpa using hl t ht x hx)
  · exact continuousOn_price_image δ (fun _ _ _ h ↦ H.monotone h) H.submodular
      (fun _ hx _ hy ↦ H.pair hx hy) S hS (fun x t ↦ t • x)
      (fun x hx t ht ↦ hl t ht x hx) (by fun_prop)
  · intro t ht v hv
    apply H.hasTangentMeanWidth
    simpa using hC.combo_interior_self_mem_interior h0int (hSC hv)
      (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

/- OAI/LinearAlgebra/SpectralBooks/FlatLaw.lean -/
section

/- # The flat diagonal law on an arbitrary convex Euclidean patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped Classical RealInnerProductSpace
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/- On every convex Euclidean patch satisfying the diagonal price laws, the
price of a nonempty finite configuration equals its normalized Gaussian mean width. -/
theorem flatDiagonalLaw {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)
    (hC : Convex ℝ C) (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S hS := by
  let K := convexHull ℝ (S : Set E)
  have hSK : (S : Set E) ⊆ K := subset_convexHull ℝ (S : Set E)
  have hKC : K ⊆ C := convexHull_min hSC hC
  obtain ⟨i, hrange, hint⟩ := exists_centered_affinePatch (convex_convexHull ℝ (S : Set E))
    (hS.to_set.mono hSK)
  let P := S.preimage i i.injective.injOn
  have himage : P.image i = S := by
    rw [Finset.image_preimage]
    exact Finset.filter_eq_self.mpr fun _ hx ↦ hrange (hSK hx)
  have h0K : (0 : (affineSpan ℝ K).direction) ∈ i ⁻¹' K := interior_subset hint
  have hup : (↑(insert 0 P) : Set (affineSpan ℝ K).direction) ⊆ i ⁻¹' C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hKC h0K
    · exact hSC (Finset.mem_preimage.mp hx)
  have hh := centeredFlatDiagonalLaw (H.comp_affineIsometry i) (hC.affine_preimage i.toAffineMap)
    (interior_mono (Set.preimage_mono hKC) hint) (insert 0 P) (Finset.mem_insert_self _ _) hup
  have hi : (insert 0 P).image i = insert (i 0) S := by rw [Finset.image_insert, himage]
  have hprice := H.jointlyConvex.price_insert_of_mem_convexHull hC
    (fun _ _ _ h _ ↦ H.monotone h) S hS hSC h0K
  calc
    δ S = δ ((insert 0 P).image i) := by rw [hi, hprice]
    _ = meanWidth (insert 0 P) (Finset.insert_nonempty _ _) := hh
    _ = meanWidth ((insert 0 P).image i) ((Finset.insert_nonempty _ _).image _) :=
      (meanWidth_affineIsometry i _ (Finset.insert_nonempty _ _)).symm
    _ = meanWidth S hS := by
      have hmem : (({i 0} : Finset E) : Set E) ⊆ K := by
        simp only [Finset.coe_singleton, Set.singleton_subset_iff]
        exact h0K
      simpa only [hi, Finset.union_singleton] using meanWidth_union_of_subset_convexHull hS hmem

end

end SpectralBooks
end LinearAlgebra
end OAI

end
