import Conjectures.Tfc.Tf000.ReflectionDirection
import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf004.SolutionPotential

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Strict radial decrease for the actual general Riesz potential

The p=2 height consumer needs arbitrary 0 < alpha < N, including N=1.
This proof uses the existing literal reflection, Gamma-kernel ordering,
finite original convolution rows, and the L1 exclusion of a nonzero
translation period.  It does not restrict to the Newton alpha=2 formula.
No strict radiality, positive reflection gap, or uniqueness is an input.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace TfcTf000.P2Mass

open HalfspacePolarization PolarizationOrbit PolarizationAlgebra RadialBoundary

def reflectionGain (params : Parameters) (rho : Profile params.N)
    (n : Space params.N) (t : ℝ) (x z : Space params.N) : ℝ :=
  (rieszKernel params.N params.alpha (x - z) -
      rieszKernel params.N params.alpha (reflection n t x - z)) *
    (rho (reflection n t z) - rho z)

theorem reflectionGain_eq_pairDifference (params : Parameters)
    (rho : Profile params.N) (n : Space params.N) (t : ℝ)
    (x z : Space params.N) :
    reflectionGain params rho n t x z =
      (rieszKernel params.N params.alpha (reflection n t x - z) * rho z -
        rieszKernel params.N params.alpha (x - z) * rho z) +
      (rieszKernel params.N params.alpha (reflection n t x - reflection n t z) *
          rho (reflection n t z) -
        rieszKernel params.N params.alpha (x - reflection n t z) *
          rho (reflection n t z)) := by
  unfold reflectionGain
  rw [kernel_reflection_both, ← kernel_reflection_left]
  ring

private theorem integral_reflected_difference {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (r : X → X) (hr : MeasurePreserving r μ μ)
    (hemb : MeasurableEmbedding r) (f g gain : X → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (heq : ∀ z, gain z = (f z - g z) + (f (r z) - g (r z))) :
    Integrable gain μ ∧ (∫ z, gain z ∂μ) = 2 * ((∫ z, f z ∂μ) - ∫ z, g z ∂μ) := by
  let d := fun z => f z - g z
  have hd : Integrable d μ := hf.sub hg
  have hdr : Integrable (fun z => d (r z)) μ := hr.integrable_comp_of_integrable hd
  have hsum : (fun z => d z + d (r z)) =ᵐ[μ] gain := Eventually.of_forall fun z => (heq z).symm
  refine ⟨(hd.add hdr).congr hsum, ?_⟩
  calc
    _ = ∫ z, d z + d (r z) ∂μ := integral_congr_ae hsum.symm
    _ = (∫ z, d z ∂μ) + ∫ z, d (r z) ∂μ := integral_add hd hdr
    _ = 2 * ∫ z, d z ∂μ := by rw [hr.integral_comp hemb d, two_mul]
    _ = _ := congrArg (fun a : ℝ => 2 * a) (integral_sub hf hg)

theorem reflectionGain_integrable_and_integral {params : Parameters}
    {rho : Profile params.N} {n x : Space params.N} {t : ℝ}
    (hx : Integrable (fun z => rieszKernel params.N params.alpha (x - z) * rho z)
      (lebesgue params.N))
    (hrx : Integrable (fun z =>
      rieszKernel params.N params.alpha (reflection n t x - z) * rho z)
      (lebesgue params.N)) :
    Integrable (reflectionGain params rho n t x) (lebesgue params.N) ∧
      (∫ z, reflectionGain params rho n t x z ∂lebesgue params.N) =
        2 * ((∫ z, rieszKernel params.N params.alpha (reflection n t x - z) *
          rho z ∂lebesgue params.N) -
        ∫ z, rieszKernel params.N params.alpha (x - z) * rho z ∂lebesgue params.N) := by
  exact integral_reflected_difference (μ := lebesgue params.N) (reflection n t)
    (reflection_measurePreserving n t) (reflection_measurableEmbedding n t)
    (fun z => rieszKernel params.N params.alpha (reflection n t x - z) * rho z)
    (fun z => rieszKernel params.N params.alpha (x - z) * rho z)
    (reflectionGain params rho n t x) hrx hx (reflectionGain_eq_pairDifference params rho n t x)

/-- A genuine strict convolution comparison.  The weak inward order is
enough: equality of the finite integral forces a second reflection
symmetry and hence a nonzero translation period, contradicting L1 mass. -/
theorem riesz_potential_reflection_strict {params : Parameters}
    (hp : params.IsAdmissible) {rho : Profile params.N}
    (hrho : Integrable rho (lebesgue params.N))
    (hmass : 0 < ∫ z, rho z ∂lebesgue params.N)
    {n x : Space params.N} (hn : ‖n‖ = 1) {t : ℝ} (ht : 0 < t)
    (hxs : x ∈ side n t)
    (hcenter : rho =ᵐ[lebesgue params.N] rho ∘ reflection n 0)
    (horder : ∀ᵐ z ∂lebesgue params.N,
      z ∈ side n t → rho z ≤ rho (reflection n t z))
    (hx : Integrable (fun z => rieszKernel params.N params.alpha (x - z) * rho z)
      (lebesgue params.N))
    (hrx : Integrable (fun z =>
      rieszKernel params.N params.alpha (reflection n t x - z) * rho z)
      (lebesgue params.N)) :
    (∫ z, rieszKernel params.N params.alpha (x - z) * rho z ∂lebesgue params.N) <
      ∫ z, rieszKernel params.N params.alpha (reflection n t x - z) *
        rho z ∂lebesgue params.N := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  have hne (a : Space params.N) : ∀ᵐ z ∂lebesgue params.N, z ≠ a := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne a
  have hplus : ∀ z : Space params.N, z ∈ side n t → z ≠ x →
      rieszKernel params.N params.alpha (reflection n t x - z) <
        rieszKernel params.N params.alpha (x - z) := by
    intro z hz hzx
    simpa only [kernel_reflection_left] using
      riesz_cross_lt_same hp hn hxs hz hzx.symm
  have hminus : ∀ z : Space params.N, ⟪n, z⟫_ℝ < t →
      z ≠ reflection n t x →
      rieszKernel params.N params.alpha (x - z) <
        rieszKernel params.N params.alpha (reflection n t x - z) := by
    intro z hz hzx
    have hzs : reflection n t z ∈ side n t := by
      change t < ⟪n, reflection n t z⟫_ℝ
      rw [reflection_height hn]
      linarith
    have hxr : x ≠ reflection n t z := by
      intro heq
      apply hzx
      have h := congrArg (reflection n t) heq
      exact (h.trans (reflection_involutive n t z)).symm
    have hk := riesz_cross_lt_same hp hn hxs hzs hxr
    rw [reflection_involutive] at hk
    exact hk.trans_eq (kernel_reflection_left params.alpha n t x z).symm
  have horderR := (reflection_measurePreserving n t).quasiMeasurePreserving.ae horder
  have hgeom := ReflectionMass.ae_height_ne hn t
  have hgain : 0 ≤ᵐ[lebesgue params.N] reflectionGain params rho n t x := by
    filter_upwards [horder, horderR, hgeom, hne x, hne (reflection n t x)] with
      z hz hzr hzt hzx hzrx
    unfold reflectionGain
    by_cases hzs : z ∈ side n t
    · exact mul_nonneg (sub_nonneg.mpr (hplus z hzs hzx).le) (sub_nonneg.mpr (hz hzs))
    · have hzlt : ⟪n, z⟫_ℝ < t := lt_of_le_of_ne (le_of_not_gt hzs) hzt
      have hzrs : reflection n t z ∈ side n t := by
        change t < ⟪n, reflection n t z⟫_ℝ
        rw [reflection_height hn]
        linarith
      have hro := hzr hzrs
      rw [reflection_involutive] at hro
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hminus z hzlt hzrx).le) (sub_nonpos.mpr hro)
  obtain ⟨hgi, hidentity⟩ := reflectionGain_integrable_and_integral hx hrx
  have hnonneg := integral_nonneg_of_ae hgain
  have hle : (∫ z, rieszKernel params.N params.alpha (x - z) * rho z ∂lebesgue params.N) ≤
      ∫ z, rieszKernel params.N params.alpha (reflection n t x - z) * rho z
        ∂lebesgue params.N := by
    rw [hidentity] at hnonneg
    linarith
  apply lt_of_le_of_ne hle
  intro hequal
  have hzero : (∫ z, reflectionGain params rho n t x z ∂lebesgue params.N) = 0 := by
    rw [hidentity, hequal]
    ring
  have hzeroAE := (integral_eq_zero_iff_of_nonneg_ae hgain hgi).1 hzero
  have hsymmetric : rho =ᵐ[lebesgue params.N] rho ∘ reflection n t := by
    filter_upwards [hzeroAE, hgeom, hne x, hne (reflection n t x)] with
      z hz hzt hzx hzrx
    change reflectionGain params rho n t x z = 0 at hz
    unfold reflectionGain at hz
    have hknz : rieszKernel params.N params.alpha (x - z) -
        rieszKernel params.N params.alpha (reflection n t x - z) ≠ 0 := by
      apply sub_ne_zero.mpr
      by_cases hzs : z ∈ side n t
      · exact (hplus z hzs hzx).ne'
      · exact (hminus z (lt_of_le_of_ne (le_of_not_gt hzs) hzt) hzrx).ne
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hknz)).symm
  have hsymmetricR := (reflection_measurePreserving n 0).quasiMeasurePreserving.ae hsymmetric
  have hperiod : rho =ᵐ[lebesgue params.N] rho ∘
      (fun z : Space params.N => z + (2 * t) • n) := by
    filter_upwards [hcenter, hsymmetricR] with z hz hzr
    change rho z = rho (z + (2 * t) • n)
    change rho z = rho (reflection n 0 z) at hz
    change rho (reflection n 0 z) = rho (reflection n t (reflection n 0 z)) at hzr
    rw [ReflectionDirection.reflection_parallel_comp hn, sub_zero] at hzr
    exact hz.trans hzr
  have hpositive : 0 < ⟪n, (2 * t) • n⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    simpa using mul_pos (by norm_num : (0 : ℝ) < 2) ht
  exact hmass.ne' (ReflectionDirection.integral_zero_of_translation_invariance
    hrho hpositive hperiod)

/-- The weak radial witness supplies both reflection inputs from the
original profile a.e.; its arbitrary value at radius zero is never used. -/
theorem original_density_reflection_inputs {params : Parameters}
    {u : Profile params.N} (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : WeakRadialWitness u) {n : Space params.N} (hn : ‖n‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    absPow params.p u =ᵐ[lebesgue params.N] absPow params.p u ∘ reflection n 0 ∧
      (∀ᵐ z ∂lebesgue params.N, z ∈ side n t →
        absPow params.p u z ≤ absPow params.p u (reflection n t z)) := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  have hne : ∀ᵐ z ∂lebesgue params.N, z ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  have hrep0 := (reflection_measurePreserving n 0).quasiMeasurePreserving.ae w.ae_eq
  have hrept := (reflection_measurePreserving n t).quasiMeasurePreserving.ae w.ae_eq
  have hnet := (reflection_measurePreserving n t).quasiMeasurePreserving.ae hne
  refine ⟨?_, ?_⟩
  · filter_upwards [w.ae_eq, hrep0] with z hz hzr
    change absPow params.p u z = absPow params.p u (reflection n 0 z)
    have hnorm : ‖reflection n 0 z‖ = ‖z‖ := by
      simpa only [reflection, zero_smul, sub_zero, map_zero, add_zero] using
        reflection_sub_norm n 0 z 0
    simp only [absPow, hz, hzr, hnorm]
  · filter_upwards [w.ae_eq, hrept, hne, hnet] with z hz hzr hz0 hzr0 hzs
    have hzpos := norm_pos_iff.mpr hz0
    have hzrpos := norm_pos_iff.mpr hzr0
    have hgap := cross_distance_sq_gap hn t (0 : Space params.N) z
    simp only [zero_sub, norm_neg, inner_zero_right] at hgap
    have hnorm : ‖reflection n t z‖ ≤ ‖z‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      have hprod : 0 < 4 * t * (⟪n, z⟫_ℝ - t) :=
        mul_pos (mul_pos (by norm_num) ht) (sub_pos.mpr hzs)
      nlinarith
    have hvalue := w.antitone hzrpos hzpos hnorm
    simp only [absPow, hz, hzr, abs_of_nonneg (w.nonnegative _ hzpos),
      abs_of_nonneg (w.nonnegative _ hzrpos)]
    exact Real.rpow_le_rpow (w.nonnegative _ hzpos) hvalue (zero_lt_one.trans hp.p_gt_one).le

/-- Arbitrary-alpha strict decrease of the literal original potential,
including the origin and N=1.  It is a consequence of original inputs. -/
theorem ground_potential_strictAntiOn_general {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (w : WeakRadialWitness u)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    StrictAntiOn (fun r : ℝ => potential params u (r • theta)) (Ici 0) := by
  intro a ha b hb hab
  let t : ℝ := (a + b) / 2
  have ha0 : 0 ≤ a := ha
  have ht : 0 < t := by dsimp [t]; linarith
  have hbs : b • theta ∈ side theta t := by
    change t < ⟪theta, b • theta⟫_ℝ
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, htheta]
    dsimp [t]
    linarith
  have hreflection : reflection theta t (b • theta) = a • theta := by
    rw [reflection_apply htheta, real_inner_smul_right, real_inner_self_eq_norm_sq, htheta]
    dsimp [t]
    module
  obtain ⟨hcenter, horder⟩ := original_density_reflection_inputs
    hu.isSolution hu.isAdmissible w htheta ht
  have h := riesz_potential_reflection_strict hu.isAdmissible
    (hu.isSolution.density_integrable hu.isAdmissible)
    (hu.isSolution.density_integral_pos hu.isAdmissible) htheta ht hbs hcenter horder
    (hu.isSolution.potential_row_integrable hu.isAdmissible (b • theta))
    (hu.isSolution.potential_row_integrable hu.isAdmissible (reflection theta t (b • theta)))
  rw [hreflection] at h
  exact h

end TfcTf000.P2Mass
