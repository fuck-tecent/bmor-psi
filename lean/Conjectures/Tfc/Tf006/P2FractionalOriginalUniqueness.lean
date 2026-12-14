import Conjectures.Tfc.Tf006.P2FractionalComparisonDensityScaling
import Conjectures.Tfc.Tf006.P2FractionalGroundPotential
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf001.FinalRadialJump
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The literal original fractional p=2 uniqueness consumers

F044 / TF006, original consumer-proof Section6 lines172-180 and Section7.
The actual normalized density scaling fixes the rescaled potentials. The
matched origin then fixes the amplitude and literal dilation to one, so
original nonnegative grounds agree almost everywhere at the same center.
Only the paid original symmetry and radial witness conversion are used
for the final translation-only and same-center radial interfaces.

All N>=1, 0<alpha<min(2,N), p=2 and strict 4N/(N+alpha)<q<4 are retained.
There is no fixed mass, H1, assumed scaled ground, potential/profile
equality, extension identity or uniqueness premise. The q>=4 uniqueness
result is not assumed; only its public-wrapper control flow is reused.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary OriginalSymmetry

/-- Actual normalized potential equality and the true matched origin force amplitude one. -/
theorem ground_centerMatchingAmplitude_eq_one {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    centerMatchingAmplitude params u v = 1 := by
  have hpot := ground_centerMatching_scaled_potentials_eq hp w z hu hv (0 : Space params.N)
  simp only [smul_zero] at hpot
  have hmatch := plasmaComparisonTrace_origin hp w z hu hv
  simp only [plasmaComparisonTrace, smul_zero] at hmatch
  nlinarith

/-- The matching dilation is its actual real power, hence equals one after amplitude one. -/
theorem ground_centerMatchingDilation_eq_one {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    centerMatchingDilation params u v = 1 := by
  unfold centerMatchingDilation
  rw [ground_centerMatchingAmplitude_eq_one hp w z hu hv, Real.one_rpow]

/-- The original fixed-coefficient centered potentials agree at every spatial point. -/
theorem original_centered_fractional_p2_potentials_eq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    potential params u x = potential params v x := by
  have h := ground_centerMatching_scaled_potentials_eq hp w z hu hv x
  rw [ground_centerMatchingAmplitude_eq_one hp w z hu hv,
    ground_centerMatchingDilation_eq_one hp w z hu hv, one_smul, one_mul] at h
  exact h

/-- The proved full global inverse recovers the original centered nonnegative profiles AE. -/
theorem original_centered_fractional_p2_ground_ae_eq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    u =ᵐ[lebesgue params.N] v := by
  filter_upwards [ground_ae_global_inverse w hu hp.p_eq_two,
    ground_ae_global_inverse z hv hp.p_eq_two] with x hx hy
  rw [hx, hy, original_centered_fractional_p2_potentials_eq hp w z hu hv x]

/-- The exact original all-ground translation-only predicate throughout the strict fractional slice. -/
theorem original_fractional_p2_groundStateUniqueness {params : Parameters}
    (hp : OriginalSlice params) : GroundStateUniqueness params := by
  intro u v hu hv
  obtain ⟨u0, hu0, htu, hwu⟩ := original_ground_has_translated_weakRadialWitness hu
  obtain ⟨v0, hv0, htv, hwv⟩ := original_ground_has_translated_weakRadialWitness hv
  obtain ⟨wu⟩ := hwu
  obtain ⟨wv⟩ := hwv
  have heq := original_centered_fractional_p2_ground_ae_eq hp wu wv hu0 hv0
  have hcenter : TranslationEquivalent u0 v0 := by
    refine ⟨0, ?_⟩
    simpa only [translate_zero] using heq
  exact htu.trans (hcenter.trans htv.symm)

/-- The exact same-center radial original predicate, with no dilation in the conclusion. -/
theorem original_fractional_radial_p2_groundStateUniqueness {params : Parameters}
    (hp : OriginalSlice params) : RadialGroundStateUniqueness params := by
  intro u v hu hv hru hrv
  obtain ⟨wu⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hru hu.isSolution.2.1
  obtain ⟨wv⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hrv hv.isSolution.2.1
  exact original_centered_fractional_p2_ground_ae_eq hp wu wv hu hv

end TfcTf000.P2Fractional
