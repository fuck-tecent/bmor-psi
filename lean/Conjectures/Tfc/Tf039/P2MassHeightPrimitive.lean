import Conjectures.Tfc.Tf039.P2MassHeightInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Lemmas

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Endpoint continuity and the genuine height primitive

The inverse of the actual clipped mass is continuous on the closed unit
interval.  Its positive derivative is integrable even if unbounded near
s=1, and its integral equals the actual maximum height.  Geometric
level-nullness is explicit and remains to be discharged for original
radial representatives; it is not a premise of a uniqueness theorem.
-/

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace TfcTf000.P2Mass

def NullPositiveLevels {N : ℕ} (sigma : Profile N) : Prop :=
  ∀ h ∈ Ioo 0 (sigma 0), lebesgue N {x | sigma x = h} = 0

def heightSlope {N : ℕ} (sigma : Profile N) (s : ℝ) : ℝ :=
  ((lebesgue N).real {x | height sigma s < sigma x})⁻¹

theorem heightSlope_nonnegative {N : ℕ} (sigma : Profile N) (s : ℝ) :
    0 ≤ heightSlope sigma s := inv_nonneg.mpr ENNReal.toReal_nonneg

theorem height_continuousOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    ContinuousOn (height sigma) (Icc 0 1) := by
  letI : CompactSpace (Icc (0 : ℝ) (sigma 0)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc (0 : ℝ) (sigma 0) ≃ Icc (0 : ℝ) 1 :=
    { toFun := fun h => ⟨heightMass sigma h,
        ⟨heightMass_nonnegative hsigma h.2.1, heightMass_le_one hsigma h.2.1⟩⟩
      invFun := fun s => ⟨height sigma s, height_mem hsigma hcont hzero hmax s.2⟩
      left_inv := fun h => by
        apply Subtype.ext
        exact height_heightMass hsigma hcont h.2
      right_inv := fun s => by
        apply Subtype.ext
        exact heightMass_height hsigma hcont hzero hmax s.2 }
  have hc : Continuous e := by
    have hcI : ContinuousOn (heightMass sigma) (Icc 0 (sigma 0)) :=
      (heightMass_continuousOn hsigma.2.1).mono (fun _ hx => hx.1)
    have hcraw := hcI.restrict
    exact hcraw.subtype_mk _
  have hi : Continuous e.symm := hc.continuous_symm_of_equiv_compact_to_t2
  apply continuousOn_iff_continuous_restrict.mpr
  exact continuous_subtype_val.comp hi

theorem height_hasDerivAt_slope {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (height sigma) (heightSlope sigma s) s :=
  height_hasDerivAt hsigma hcont hzero hmax hs
    (hlevels _ (height_mem_open hsigma hcont hzero hmax hs))

theorem heightSlope_intervalIntegrable {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    IntervalIntegrable (heightSlope sigma) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
  · simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      height_continuousOn hsigma hcont hzero hmax
  · intro s hs
    simp only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at hs
    exact height_hasDerivAt_slope hsigma hcont hzero hmax hlevels hs
  · intro s _
    exact heightSlope_nonnegative sigma s

/-- This also pays the total height mass; no bounded derivative near s=1
is required or silently introduced. -/
theorem heightSlope_integral {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    (∫ s in (0 : ℝ)..1, heightSlope sigma s) = sigma 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    (height_continuousOn hsigma hcont hzero hmax)
    (fun s hs => height_hasDerivAt_slope hsigma hcont hzero hmax hlevels hs)
    (heightSlope_intervalIntegrable hsigma hcont hzero hmax hlevels),
    height_at_one hsigma hcont hzero hmax, height_at_zero hsigma hcont hzero, sub_zero]

theorem heightSlope_primitive {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ s in (0 : ℝ)..t, heightSlope sigma s) = height sigma t := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  have hint : IntervalIntegrable (heightSlope sigma) volume 0 t :=
    (heightSlope_intervalIntegrable hsigma hcont hzero hmax hlevels).mono_set (by
      simpa only [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hsub)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((height_continuousOn hsigma hcont hzero hmax).mono hsub)
    (fun s hs => height_hasDerivAt_slope hsigma hcont hzero hmax hlevels
      ⟨hs.1, hs.2.trans_le ht.2⟩) hint,
    height_at_zero hsigma hcont hzero, sub_zero]

end TfcTf000.P2Mass
