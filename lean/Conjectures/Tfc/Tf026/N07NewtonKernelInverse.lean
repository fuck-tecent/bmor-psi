import Conjectures.Tfc.Tf026.N07NewtonKernelCoefficient
import Conjectures.Tfc.Tf026.N07NewtonKernelSpaces
import Conjectures.Tfc.Tf026.N07NewtonLevelPohozaev
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual fixed-level inverse Jacobi variation

F041 / D2. The inverse radius/speed are the already constructed original
ground objects. Their genuine derivatives and the physical Jacobi equation
pay both level derivatives of the actual variation. The fixed nonlinear
source derivative cancels algebraically. No family of ground states or
inverse-variation ODE is an input to the original consumers.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonKernelInverse

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseEquation TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelSpaces

/-- The literal derivative expression of a fixed-level Jacobi variation. -/
def inverseJacobiSlope (n : ℝ) (R W F Z D : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(D t + Z t * ((n - 1) / R t - F t / W t)) / (W t) ^ 2

/-- Direct quotient differentiation, before any second-order identity. -/
theorem quotient_variation_hasDerivAt {n t : ℝ} {R W F Z D : ℝ → ℝ}
    (hW0 : W t ≠ 0)
    (hW : HasDerivAt W ((n - 1) / R t - F t / W t) t)
    (hZ : HasDerivAt Z (-D t / W t) t) :
    HasDerivAt (fun s => Z s / W s) (inverseJacobiSlope n R W F Z D t) t := by
  have h := hZ.div hW hW0
  change HasDerivAt (fun s => Z s / W s) _ t at h
  apply h.congr_deriv
  dsimp only [inverseJacobiSlope]
  field_simp [hW0] <;> ring

/-- The source's exact inverse Jacobi equation is differentiated from the
physical state derivatives, with no assumed inverse operator equation. -/
theorem inverseJacobiSlope_hasDerivAt {n t Fp : ℝ} {R W F Z D : ℝ → ℝ}
    (hR0 : R t ≠ 0) (hW0 : W t ≠ 0)
    (hR : HasDerivAt R (-1 / W t) t)
    (hW : HasDerivAt W ((n - 1) / R t - F t / W t) t)
    (hF : HasDerivAt F Fp t)
    (hZ : HasDerivAt Z (-D t / W t) t)
    (hD : HasDerivAt D (((n - 1) / R t * D t + Fp * Z t) / W t) t) :
    HasDerivAt (inverseJacobiSlope n R W F Z D)
      ((-2 * (n - 1) / (R t * W t) + 3 * F t / (W t) ^ 2) *
        inverseJacobiSlope n R W F Z D t -
        (n - 1) * (Z t / W t) / ((R t) ^ 2 * (W t) ^ 2)) t := by
  have hB := ((hasDerivAt_const t (n - 1)).div hR hR0).sub (hF.div hW hW0)
  have hnum := (hD.add (hZ.mul hB)).neg
  have h := hnum.div (hW.pow 2) (pow_ne_zero 2 hW0)
  change HasDerivAt (inverseJacobiSlope n R W F Z D) _ t at h
  apply h.congr_deriv
  dsimp only [inverseJacobiSlope, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  field_simp [hR0, hW0] <;> ring

/-- Actual fixed-level inverse-radius variation; no parameter family. -/
def inverseVariation (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  z (inverseRadius params u theta t) / inverseSpeed params u theta t

/-- An explicit level derivative of the actual variation. -/
def inverseVariationSlope (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) : ℝ → ℝ :=
  inverseJacobiSlope (params.N : ℝ) (inverseRadius params u theta)
    (inverseSpeed params u theta) (sourceReaction params)
    (fun t => z (inverseRadius params u theta t))
    (fun t => deriv z (inverseRadius params u theta t))

private theorem actual_inverseVariation_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseRadius params u theta) (-1 / inverseSpeed params u theta t) t ∧
    HasDerivAt (inverseSpeed params u theta)
      (((params.N : ℝ) - 1) / inverseRadius params u theta t -
        sourceReaction params t / inverseSpeed params u theta t) t ∧
    HasDerivAt (sourceReaction params) (deriv (sourceReaction params) t) t ∧
    HasDerivAt (fun s => z (inverseRadius params u theta s))
      (-deriv z (inverseRadius params u theta t) / inverseSpeed params u theta t) t ∧
    HasDerivAt (fun s => deriv z (inverseRadius params u theta s))
      ((((params.N : ℝ) - 1) / inverseRadius params u theta t *
        deriv z (inverseRadius params u theta t) +
        deriv (sourceReaction params) t * z (inverseRadius params u theta t)) /
        inverseSpeed params u theta t) t := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  have hR := ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA
  have hW := ground_inverseSpeed_hasDerivAt hu hN ha w theta hsl htA
  have hF := (sourceReaction_hasDerivAt hu.isAdmissible hsl).differentiableAt.hasDerivAt
  have hr : 0 < inverseRadius params u theta t := ground_inverseRadius_pos hu w theta ht htA
  have heq : rayPotential params u theta (inverseRadius params u theta t) = t :=
    (ground_inverseRadius_mem_and_right hu w theta ht htA.le).2
  have hj := hODE (inverseRadius params u theta t) hr
  change deriv (deriv z) (inverseRadius params u theta t) +
    ((params.N : ℝ) - 1) * deriv z (inverseRadius params u theta t) /
      inverseRadius params u theta t +
    deriv (sourceReaction params) (rayPotential params u theta (inverseRadius params u theta t)) *
      z (inverseRadius params u theta t) = 0 at hj
  rw [heq] at hj
  refine ⟨hR, hW, hF, ?_, ?_⟩
  · have h := ((hz.regular.differentiable (by norm_num)
      (inverseRadius params u theta t)).hasDerivAt).comp t hR
    change HasDerivAt (fun s => z (inverseRadius params u theta s)) _ t at h
    apply h.congr_deriv
    ring
  · have h := ((hz.regular.differentiable_deriv_two
      (inverseRadius params u theta t)).hasDerivAt).comp t hR
    change HasDerivAt (fun s => deriv z (inverseRadius params u theta s)) _ t at h
    apply h.congr_deriv
    linear_combination (-1 / inverseSpeed params u theta t) * hj

/-- First level derivative of the actual fixed-level variation, paid from
original physical data and the frozen constructed inverse. -/
theorem ground_inverseVariation_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseVariation params u theta z) (inverseVariationSlope params u theta z t) t := by
  obtain ⟨hR, hW, hF, hZ, hD⟩ := actual_inverseVariation_inputs hu hN ha w hp2 theta hz hODE ht htA
  exact quotient_variation_hasDerivAt (ground_inverseSpeed_pos hu hN ha w theta ht htA).ne' hW hZ

/-- The genuine second level derivative expression of the actual variation. -/
theorem ground_inverseVariationSlope_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseVariationSlope params u theta z)
      ((-2 * ((params.N : ℝ) - 1) /
          (inverseRadius params u theta t * inverseSpeed params u theta t) +
        3 * sourceReaction params t / (inverseSpeed params u theta t) ^ 2) *
          inverseVariationSlope params u theta z t -
        ((params.N : ℝ) - 1) * inverseVariation params u theta z t /
          ((inverseRadius params u theta t) ^ 2 * (inverseSpeed params u theta t) ^ 2)) t := by
  obtain ⟨hR, hW, hF, hZ, hD⟩ := actual_inverseVariation_inputs hu hN ha w hp2 theta hz hODE ht htA
  exact inverseJacobiSlope_hasDerivAt (ground_inverseRadius_pos hu w theta ht htA).ne'
    (ground_inverseSpeed_pos hu hN ha w theta ht htA).ne' hR hW hF hZ hD

/-- Literal D2.1 for the derivative of the actual inverse-radius variation.
Neither h' nor h'' is a supplied operator datum. -/
theorem ground_inverseVariation_hasDerivAt_deriv {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (deriv (inverseVariation params u theta z))
      ((2 * ((params.N : ℝ) - 1) * deriv (inverseRadius params u theta) t /
          inverseRadius params u theta t +
        3 * sourceReaction params t * (deriv (inverseRadius params u theta) t) ^ 2) *
          deriv (inverseVariation params u theta z) t -
        ((params.N : ℝ) - 1) * (deriv (inverseRadius params u theta) t) ^ 2 *
          inverseVariation params u theta z t / (inverseRadius params u theta t) ^ 2) t := by
  have h := ground_inverseVariationSlope_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA
  have heq : deriv (inverseVariation params u theta z) =ᶠ[𝓝 t]
      inverseVariationSlope params u theta z := by
    filter_upwards [Ioo_mem_nhds ht htA] with s hs
    exact (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2).deriv
  have hw := (ground_inverseSpeed_pos hu hN ha w theta ht htA).ne'
  have hr := (ground_inverseRadius_pos hu w theta ht htA).ne'
  apply (h.congr_deriv _).congr_of_eventuallyEq heq
  rw [(ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA).deriv,
    (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA).deriv]
  field_simp [hw, hr] <;> ring

end TfcTf000.NewtonKernelInverse
