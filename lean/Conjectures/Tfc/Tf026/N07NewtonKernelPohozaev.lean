import Conjectures.Tfc.Tf026.N07NewtonKernelInverse
import Conjectures.Tfc.Tf026.N07NewtonLevelPohozaev
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The literal fixed-level Jacobi Pohozaev variation

F041 / D2.2-D2.3. The actual variation is differentiated using the paid
inverse Jacobi equation and the actual primitive H'=F, H=FK. The source
nonlinearity and its primitive are fixed functions of the potential level.
No differentiable family, sign premise, or Pohozaev variation equation is
assumed by the original-ground consumers.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonKernelPohozaev

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonPohozaev
open TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelInverse

/-- The source's literal fixed-level variation formula D2.2. -/
def levelJacobiPohozaev (R W H h S : ℝ → ℝ) (t : ℝ) : ℝ :=
  h t * (W t / 2 + H t / W t) + R t * ((W t) ^ 2 / 2 - H t) * S t

/-- Exact D2.3, including the negative sign and the factor two. Its input
is the differentiated physical Jacobi state, not the desired T identity. -/
theorem levelJacobiPohozaev_hasDerivAt {n t : ℝ} {R W F H K h S : ℝ → ℝ}
    (hR0 : R t ≠ 0) (hW0 : W t ≠ 0)
    (hR : HasDerivAt R (-1 / W t) t)
    (hW : HasDerivAt W ((n - 1) / R t - F t / W t) t)
    (hH : HasDerivAt H (F t) t)
    (hh : HasDerivAt h (S t) t)
    (hS : HasDerivAt S
      ((-2 * (n - 1) / (R t * W t) + 3 * F t / (W t) ^ 2) * S t -
        (n - 1) * h t / ((R t) ^ 2 * (W t) ^ 2)) t)
    (hHK : H t = F t * K t) :
    HasDerivAt (levelJacobiPohozaev R W H h S)
      (F t / (W t) ^ 2 * levelJacobiPohozaev R W H h S t -
        2 * F t * levelY n R W H K t / W t * S t) t := by
  have hfirst := (hW.div_const 2).add (hH.div hW hW0)
  have hsecond := ((hW.pow 2).div_const 2).sub hH
  have hd := (hh.mul hfirst).add ((hR.mul hsecond).mul hS)
  change HasDerivAt (levelJacobiPohozaev R W H h S) _ t at hd
  apply hd.congr_deriv
  dsimp only [levelJacobiPohozaev, levelY, Pi.neg_apply, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  rw [hHK]
  field_simp [hR0, hW0] <;> ring

/-- The actual original ground's fixed-level Jacobi Pohozaev variation. -/
def inverseVariationPohozaev (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) : ℝ → ℝ :=
  levelJacobiPohozaev (inverseRadius params u theta) (inverseSpeed params u theta)
    (sourcePrimitive params) (inverseVariation params u theta z)
    (inverseVariationSlope params u theta z)

/-- Actual D2.3. The exact original Jacobi and ground admission pay every
radius, speed and variation derivative appearing in this identity. -/
theorem ground_inverseVariationPohozaev_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseVariationPohozaev params u theta z)
      (sourceReaction params t / (inverseSpeed params u theta t) ^ 2 *
          inverseVariationPohozaev params u theta z t -
        2 * sourceReaction params t * actualInverseY params u theta t /
          inverseSpeed params u theta t * deriv (inverseVariation params u theta z) t) t := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  have hR := ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA
  have hW := ground_inverseSpeed_hasDerivAt hu hN ha w theta hsl htA
  have hh := ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA
  have hS := ground_inverseVariationSlope_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA
  have hHK : sourcePrimitive params t = sourceReaction params t * sourceRatio params t := by
    simp only [sourceRatio]
    field_simp [(sourceReaction_pos hu.isAdmissible hsl).ne'] <;> ring
  have hd := levelJacobiPohozaev_hasDerivAt
    (ground_inverseRadius_pos hu w theta ht htA).ne'
    (ground_inverseSpeed_pos hu hN ha w theta ht htA).ne'
    hR hW (sourcePrimitive_hasDerivAt hu.isAdmissible hsl) hh hS hHK
  simpa only [inverseVariationPohozaev, actualInverseY, hh.deriv] using hd

/-- At a genuine critical point, the actual T value is the actual h value
multiplied by the strictly positive source factor. -/
theorem ground_inverseVariationPohozaev_at_critical {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0)
    (hc : deriv (inverseVariation params u theta z) t = 0) :
    inverseVariationPohozaev params u theta z t = inverseVariation params u theta z t *
        (inverseSpeed params u theta t / 2 + sourcePrimitive params t / inverseSpeed params u theta t) ∧
      0 < inverseSpeed params u theta t / 2 + sourcePrimitive params t / inverseSpeed params u theta t := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht htA
  have hs : inverseVariationSlope params u theta z t = 0 :=
    (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA).deriv.symm.trans hc
  constructor
  · simp only [inverseVariationPohozaev, levelJacobiPohozaev, hs, mul_zero, add_zero]
  · exact add_pos (div_pos hw (by norm_num))
      (div_pos (sourcePrimitive_pos hu.isAdmissible hsl) hw)

end TfcTf000.NewtonKernelPohozaev
