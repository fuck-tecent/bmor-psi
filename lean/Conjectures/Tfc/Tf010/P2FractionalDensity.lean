import Conjectures.Tfc.Tf000.BallRadial
import Conjectures.Tfc.Tf000.ReflectionDirection
import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf004.SolutionPotential
import Conjectures.Tfc.Tf010.P2FractionalParameters
import Conjectures.Tfc.Tf010.P2MassHeightLayers
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The actual exterior threshold and global plasma density

F044 / TF006, original consumer-proof Sections 1--3. The full original real
own-P IsGroundState is retained. Exterior thresholds are proved from the
already paid strict potential order and the actual support sphere value.
The representative is then identified with the GLOBAL positive-part inverse,
not only the inverse on the positive ball. No fractional inversion, Poisson
extension, Hamiltonian comparison or uniqueness is claimed here.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TfcTf000.P2Fractional

open OriginalPositiveInverse RadialBoundary

theorem ground_potential_lt_one_outside {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x : Space params.N} (hx : w.supportRadius < ‖x‖) :
    potential params u x < 1 := by
  have hs := ground_support_p_eq_two w hu hp2
  have hR : 0 < w.supportRadius := hs.1
  have hxpos : 0 < ‖x‖ := lt_trans hR hx
  let theta : Space params.N := ‖x‖⁻¹ • x
  have htheta : ‖theta‖ = 1 := by
    simp only [theta, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos]
    exact inv_mul_cancel₀ hxpos.ne'
  have hxray : ‖x‖ • theta = x := by
    dsimp [theta]
    rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
  have hboundary : potential params u (w.supportRadius • theta) = 1 := by
    apply hs.2.2.2.2.2
    rw [norm_smul, htheta, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have hlt := (TfcTf000.P2Mass.ground_potential_strictAntiOn_general hu w htheta)
    (show w.supportRadius ∈ Ici 0 from hR.le)
    (show ‖x‖ ∈ Ici 0 from norm_nonneg x) hx
  change potential params u (‖x‖ • theta) <
    potential params u (w.supportRadius • theta) at hlt
  rwa [hxray, hboundary] at hlt

theorem ground_potential_le_one_exterior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x : Space params.N} (hx : w.supportRadius ≤ ‖x‖) :
    potential params u x ≤ 1 := by
  by_cases hlt : w.supportRadius < ‖x‖
  · exact (ground_potential_lt_one_outside w hu hp2 hlt).le
  · have heq : ‖x‖ = w.supportRadius := le_antisymm (le_of_not_gt hlt) hx
    exact (ground_support_p_eq_two w hu hp2).2.2.2.2.2 x heq |>.le

theorem ground_potential_gt_one_iff {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    1 < potential params u x ↔ ‖x‖ < w.supportRadius := by
  constructor
  · intro hx
    apply lt_of_not_ge
    intro hn
    exact not_le_of_gt hx (ground_potential_le_one_exterior w hu hp2 hn)
  · exact ground_potential_gt_one_p_eq_two w hu hp2

/-- The indicator in the frozen canonical representative is now removed by
the proved exterior potential inequality. -/
theorem ground_canonical_eq_global_inverse {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    quadraticGroundRepresentative (params := params) w =
      fun x => quadraticInverse params.q (potential params u x) := by
  funext x
  by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
  · exact Set.indicator_of_mem hx _
  · have hn : w.supportRadius ≤ ‖x‖ := by
      have : ¬ ‖x‖ < w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right] using hx
      exact le_of_not_gt this
    have hpot := ground_potential_le_one_exterior w hu hp2 hn
    have hzero : max (potential params u x - 1) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hpot)
    have hexp : (params.q - 2)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr hu.isAdmissible.q_gt_two).ne'
    simp only [quadraticGroundRepresentative, Set.indicator_of_notMem hx,
      Pi.zero_apply, quadraticInverse, hzero, Real.zero_rpow hexp]

theorem ground_ae_global_inverse {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    u =ᵐ[lebesgue params.N] fun x => quadraticInverse params.q (potential params u x) := by
  rw [← ground_canonical_eq_global_inverse w hu hp2]
  exact (ground_canonical_p_eq_two w hu hp2).1

theorem ground_canonical_nonnegative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    0 ≤ quadraticGroundRepresentative (params := params) w x := by
  rw [ground_canonical_eq_global_inverse w hu hp2]
  exact Real.rpow_nonneg (le_max_right _ _) _

/-- The actual density square is the arbitrary REAL plasma power. -/
theorem ground_canonical_square_eq_positivePart {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    (quadraticGroundRepresentative (params := params) w x) ^ 2 =
      max (potential params u x - 1) 0 ^ plasmaExponent params.q := by
  rw [ground_canonical_eq_global_inverse w hu hp2]
  unfold quadraticInverse
  calc
    (max (potential params u x - 1) 0 ^ (params.q - 2)⁻¹) ^ 2 =
        (max (potential params u x - 1) 0 ^ (params.q - 2)⁻¹) ^ (2 : ℝ) :=
      (Real.rpow_two _).symm
    _ = max (potential params u x - 1) 0 ^ ((params.q - 2)⁻¹ * (2 : ℝ)) :=
      (Real.rpow_mul (le_max_right _ _) _ _).symm
    _ = max (potential params u x - 1) 0 ^ plasmaExponent params.q := by
      congr 1
      unfold plasmaExponent
      rw [div_eq_mul_inv]
      ring

theorem ground_density_ae_positivePart {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    absPow params.p u =ᵐ[lebesgue params.N]
      fun x => max (potential params u x - 1) 0 ^ plasmaExponent params.q := by
  filter_upwards [(ground_canonical_p_eq_two w hu hp2).1] with x hx
  change |u x| ^ params.p = _
  rw [hp2, Real.rpow_two, sq_abs, hx]
  exact ground_canonical_square_eq_positivePart w hu hp2 x

theorem ground_positivePart_integrable {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    Integrable (fun x => max (potential params u x - 1) 0 ^ plasmaExponent params.q)
      (lebesgue params.N) :=
  (hu.isSolution.density_integrable hu.isAdmissible).congr
    (ground_density_ae_positivePart w hu hp2)

theorem ground_positivePart_memLp_top {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    MemLp (fun x => max (potential params u x - 1) 0 ^ plasmaExponent params.q)
      ∞ (lebesgue params.N) :=
  (memLp_congr_ae (ground_density_ae_positivePart w hu hp2)).1
    (hu.isSolution.density_memLp_top hu.isAdmissible)

end TfcTf000.P2Fractional
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Original p=2 grounds supply the actual height hypotheses

Continuous compact support, full radiality, strict radial decrease and
positive-level nullness are derived for the original canonical density.
The chosen weak witness's value at radius zero remains unconstrained.
This pays the original-input side of DYY Lemma 2.1; interaction convexity
along the interpolated ball layers is a separate unproved dependency.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace TfcTf000.P2Mass

open HalfspacePolarization PolarizationOrbit OriginalPositiveInverse RadialBoundary

theorem original_potential_same_norm {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (w : WeakRadialWitness u)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    potential params u x = potential params u y := by
  by_cases heq : x = y
  · rw [heq]
  obtain ⟨n, hn, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm
    (a := (0 : Space params.N)) heq (by simpa only [sub_zero] using hxy)
  simp only [inner_zero_right] at hswap
  have hcenter := (original_density_reflection_inputs hu hp w hn zero_lt_one).1
  let f : Profile params.N := fun z =>
    rieszKernel params.N params.alpha (x - z) * absPow params.p u z
  calc
    potential params u x = ∫ z, f (reflection n 0 z) ∂lebesgue params.N :=
      ((reflection_measurePreserving n 0).integral_comp
        (reflection_measurableEmbedding n 0) f).symm
    _ = ∫ z, rieszKernel params.N params.alpha (reflection n 0 x - z) *
        absPow params.p u z ∂lebesgue params.N := by
      apply integral_congr_ae
      filter_upwards [hcenter] with z hz
      change absPow params.p u z = absPow params.p u (reflection n 0 z) at hz
      dsimp [f]
      rw [← kernel_reflection_left, ← hz]
    _ = potential params u y := by rw [hswap]; rfl

theorem quadraticGroundRepresentative_nonnegative {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (x : Space params.N) :
    0 ≤ quadraticGroundRepresentative (params := params) w x := by
  classical
  unfold quadraticGroundRepresentative
  by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
  · rw [indicator_of_mem hx]
    exact Real.rpow_nonneg (le_max_right _ _) _
  · rw [indicator_of_notMem hx]

theorem quadraticGroundRepresentative_same_norm {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    quadraticGroundRepresentative (params := params) w x =
      quadraticGroundRepresentative (params := params) w y := by
  classical
  have hpot := original_potential_same_norm hu.isSolution hu.isAdmissible w hxy
  unfold quadraticGroundRepresentative
  have hball : (x ∈ Metric.ball (0 : Space params.N) w.supportRadius) ↔
      y ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
    simp only [Metric.mem_ball, dist_zero_right, hxy]
  by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
  · rw [indicator_of_mem hx, indicator_of_mem (hball.mp hx), hpot]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun hy => hx (hball.mpr hy))]

def canonicalDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  normalizedDensity (quadraticGroundRepresentative (params := params) w)

def canonicalRadialDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (theta : Space params.N) (r : ℝ) : ℝ :=
  canonicalDensity (params := params) w (r • theta)

theorem canonicalDensity_domain {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u) :
    DensityDomain params (canonicalDensity (params := params) w) := by
  have hae := (ground_canonical_p_eq_two w hu hp2).1
  exact ground_normalizedDensity_domain ((isGroundState_congr_ae hae).mp hu)

theorem canonicalDensity_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u) :
    Continuous (canonicalDensity (params := params) w) := by
  have hc := (ground_canonical_p_eq_two w hu hp2).2.1
  unfold canonicalDensity normalizedDensity
  exact continuous_const.mul (hc.abs.pow 2)

theorem canonicalDensity_nonnegative {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u)
    (x : Space params.N) : 0 ≤ canonicalDensity (params := params) w x := by
  unfold canonicalDensity normalizedDensity
  exact mul_nonneg (inv_nonneg.mpr (massL2_nonneg _)) (sq_nonneg _)

theorem canonicalDensity_radial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (x : Space params.N) :
    canonicalDensity (params := params) w x =
      canonicalRadialDensity (params := params) w theta ‖x‖ := by
  have hnorm : ‖‖x‖ • theta‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), htheta, mul_one]
  unfold canonicalRadialDensity canonicalDensity normalizedDensity
  rw [quadraticGroundRepresentative_same_norm hu hp2 w hnorm.symm]

theorem canonicalRadialDensity_zero_outside {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) {r : ℝ}
    (hR : 0 < w.supportRadius) (hr : w.supportRadius ≤ r) :
    canonicalRadialDensity (params := params) w theta r = 0 := by
  have hr0 := hR.le.trans hr
  have hnorm : ‖r • theta‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, htheta, mul_one]
  have hnot : r • theta ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
    simpa only [Metric.mem_ball, dist_zero_right, hnorm] using not_lt.mpr hr
  simp only [canonicalRadialDensity, canonicalDensity, normalizedDensity,
    quadraticGroundRepresentative, indicator_of_notMem hnot, abs_zero, pow_two,
    zero_mul, mul_zero]

/-- Strict decrease includes the zero-trace support boundary and the
continuous center, using the actual original potential comparison. -/
theorem canonicalRadialDensity_strictAntiOn {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    StrictAntiOn (canonicalRadialDensity (params := params) w theta)
      (Icc 0 w.supportRadius) := by
  have hcanonical := ground_canonical_p_eq_two w hu hp2
  let v := quadraticGroundRepresentative (params := params) w
  have hvground : IsGroundState params v := (isGroundState_congr_ae hcanonical.1).mp hu
  have hA := hvground.isPohozaevCompetitor.1.massL2_pos hvground.isPohozaevCompetitor.2.1
  have hR := (ground_support_p_eq_two w hu hp2).1
  intro a ha b hb hab
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • theta‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, htheta, mul_one]
  have hapos : 0 < v (a • theta) :=
    (hcanonical.2.2.1 _).mpr (by rw [hnorm a ha.1]; exact hab.trans_le hb.2)
  have hbnonneg := quadraticGroundRepresentative_nonnegative w (b • theta)
  have haltn : v (b • theta) < v (a • theta) := by
    by_cases hbR : b = w.supportRadius
    · have hnot : b • theta ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right, hnorm b hb.1] using
          (not_lt.mpr (show w.supportRadius ≤ b from hbR.ge))
      change quadraticGroundRepresentative (params := params) w (b • theta) < _
      rw [quadraticGroundRepresentative, indicator_of_notMem hnot]
      exact hapos
    · have hbRlt : b < w.supportRadius := lt_of_le_of_ne hb.2 hbR
      have hva := hcanonical.2.2.2 (a • theta) (by rw [hnorm a ha.1]; exact hab.trans hbRlt)
      have hvb := hcanonical.2.2.2 (b • theta) (by rw [hnorm b hb.1]; exact hbRlt)
      have hpot := ground_potential_strictAntiOn_general hu w htheta ha.1 hb.1 hab
      have hmono := boundary_strictMonoOn_le_two hp2.le hu.isAdmissible.q_gt_p
      by_contra hnot
      have hbound := hmono.monotoneOn hapos.le hbnonneg (le_of_not_gt hnot)
      rw [hva, hvb] at hbound
      exact (not_le_of_gt hpot) hbound
  have hsq : |v (b • theta)| ^ 2 < |v (a • theta)| ^ 2 := by
    rw [abs_of_nonneg hbnonneg, abs_of_pos hapos]
    exact (sq_lt_sq₀ hbnonneg hapos.le).2 haltn
  exact mul_lt_mul_of_pos_left hsq (inv_pos.mpr hA)

theorem canonicalDensity_peak_and_null_levels {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) :
    (∀ x, canonicalDensity (params := params) w x ≤ canonicalDensity (params := params) w 0) ∧
      NullPositiveLevels (canonicalDensity (params := params) w) := by
  let i : Fin params.N := ⟨0, hu.isAdmissible.N_pos⟩
  let theta := ReflectionCenter.axis i
  have htheta : ‖theta‖ = 1 := ReflectionCenter.axis_norm i
  have hR := (ground_support_p_eq_two w hu hp2).1
  have hanti := canonicalRadialDensity_strictAntiOn hu hp2 w htheta
  have hrep := canonicalDensity_radial hu hp2 w htheta
  have hzero : canonicalRadialDensity (params := params) w theta 0 =
      canonicalDensity (params := params) w 0 := by simp [canonicalRadialDensity]
  refine ⟨?_, nullPositiveLevels_of_strict_radial hR hanti
    (fun r hr => canonicalRadialDensity_zero_outside w htheta hR hr) hrep⟩
  intro x
  rw [hrep x, ← hzero]
  by_cases hx : ‖x‖ ≤ w.supportRadius
  · exact hanti.antitoneOn ⟨le_rfl, hR.le⟩ ⟨norm_nonneg x, hx⟩ (norm_nonneg x)
  · rw [canonicalRadialDensity_zero_outside w htheta hR (le_of_not_ge hx)]
    rw [hzero]
    exact canonicalDensity_nonnegative hu hp2 w 0

/-- Every radial original p=2 ground supplies all analytic inputs used by
the actual clipped-mass inverse and layer reconstruction, with no profile
height or level-nullness hypothesis imposed on the original ground. -/
theorem original_ground_height_inputs {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) :
    DensityDomain params (canonicalDensity (params := params) w) ∧
      Continuous (canonicalDensity (params := params) w) ∧
      (∀ x, 0 ≤ canonicalDensity (params := params) w x) ∧
      (∀ x, canonicalDensity (params := params) w x ≤ canonicalDensity (params := params) w 0) ∧
      NullPositiveLevels (canonicalDensity (params := params) w) := by
  obtain ⟨hpeak, hnull⟩ := canonicalDensity_peak_and_null_levels hu hp2 w
  exact ⟨canonicalDensity_domain hu hp2 w, canonicalDensity_continuous hu hp2 w,
    canonicalDensity_nonnegative hu hp2 w, hpeak, hnull⟩

end TfcTf000.P2Mass
end
end


section

/-!
# Original unnormalized compact plasma density

F044 / TF006 consumer Steps 1--3. This density is the square of the actual
continuous canonical original representative. It is NOT the mass-normalized
P2Mass density. Every norm, compactness, finite row and positive mass property
is derived from the original ground and its permitted weak radial witness.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TfcTf000.P2Fractional

open OriginalPositiveInverse RadialBoundary

def plasmaDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  fun x => (quadraticGroundRepresentative (params := params) w x) ^ 2

theorem plasmaDensity_continuous {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    Continuous (plasmaDensity (params := params) w) :=
  (ground_canonical_p_eq_two w hu hp2).2.1.pow 2

theorem plasmaDensity_nonnegative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (x : Space params.N) :
    0 ≤ plasmaDensity (params := params) w x := sq_nonneg _

theorem plasmaDensity_zero_exterior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) {x : Space params.N} (hx : w.supportRadius ≤ ‖x‖) :
    plasmaDensity (params := params) w x = 0 := by
  have hn : x ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
    simpa only [Metric.mem_ball, dist_zero_right] using not_lt.mpr hx
  simp only [plasmaDensity, quadraticGroundRepresentative, indicator_of_notMem hn,
    Pi.zero_apply, zero_pow two_ne_zero]

theorem plasmaDensity_hasCompactSupport {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : HasCompactSupport (plasmaDensity (params := params) w) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space params.N) w.supportRadius)
  intro x hx
  have hn : w.supportRadius < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  exact plasmaDensity_zero_exterior w hn.le

theorem plasmaDensity_eq_positivePart {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    plasmaDensity (params := params) w x =
      max (potential params u x - 1) 0 ^ plasmaExponent params.q :=
  ground_canonical_square_eq_positivePart w hu hp2 x

theorem original_density_ae_plasmaDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    absPow params.p u =ᵐ[lebesgue params.N] plasmaDensity (params := params) w := by
  filter_upwards [(ground_canonical_p_eq_two w hu hp2).1] with x hx
  change |u x| ^ params.p = (quadraticGroundRepresentative (params := params) w x) ^ 2
  rw [hp2, Real.rpow_two, sq_abs, hx]

theorem plasmaDensity_integrable {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    Integrable (plasmaDensity (params := params) w) (lebesgue params.N) :=
  (hu.isSolution.density_integrable hu.isAdmissible).congr
    (original_density_ae_plasmaDensity w hu hp2)

theorem plasmaDensity_pointwise_bound {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖plasmaDensity (params := params) w x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (plasmaDensity_hasCompactSupport (params := params) w).exists_bound_of_continuous
    (plasmaDensity_continuous w hu hp2)
  exact ⟨K, le_trans (norm_nonneg _) (hK 0), hK⟩

theorem plasmaDensity_memLp_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    MemLp (plasmaDensity (params := params) w) 2 (lebesgue params.N) := by
  have hc := plasmaDensity_continuous w hu hp2
  have hi := plasmaDensity_integrable w hu hp2
  obtain ⟨K, hK, hb⟩ := plasmaDensity_pointwise_bound w hu hp2
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  apply (hi.norm.const_mul K).mono' (hc.pow 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖plasmaDensity (params := params) w x ^ 2‖ ≤
    K * ‖plasmaDensity (params := params) w x‖
  rw [norm_pow]
  have hn := norm_nonneg (plasmaDensity (params := params) w x)
  nlinarith [hb x]

theorem plasmaDensity_integral_pos {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    0 < ∫ x, plasmaDensity (params := params) w x ∂lebesgue params.N := by
  rw [← integral_congr_ae (original_density_ae_plasmaDensity w hu hp2)]
  exact hu.isSolution.density_integral_pos hu.isAdmissible

theorem plasmaDensity_pos_at_origin {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    0 < plasmaDensity (params := params) w 0 := by
  have hpos : 0 < quadraticGroundRepresentative (params := params) w 0 :=
    ((ground_canonical_p_eq_two w hu hp2).2.2.1 0).mpr
      (by simpa only [norm_zero] using (ground_support_p_eq_two w hu hp2).1)
  exact sq_pos_of_pos hpos

theorem ground_potential_same_norm {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    potential params u x = potential params u y :=
  TfcTf000.P2Mass.original_potential_same_norm hu.isSolution hu.isAdmissible w hxy

theorem ground_potential_row_plasmaDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    Integrable (fun z => rieszKernel params.N params.alpha (x - z) *
      plasmaDensity (params := params) w z) (lebesgue params.N) := by
  apply (hu.isSolution.potential_row_integrable hu.isAdmissible x).congr
  filter_upwards [original_density_ae_plasmaDensity w hu hp2] with z hz
  rw [hz]

theorem ground_potential_eq_plasmaDensity_convolution {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p = 2) (x : Space params.N) :
    potential params u x =
      ∫ z, rieszKernel params.N params.alpha (x - z) *
        plasmaDensity (params := params) w z ∂lebesgue params.N := by
  apply integral_congr_ae
  filter_upwards [original_density_ae_plasmaDensity w hu hp2] with z hz
  rw [hz]

/-- Positivity and the true radial comparison produce a GLOBAL potential bound. -/
theorem ground_potential_bound_by_center {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (x : Space params.N) :
    ‖potential params u x‖ ≤ potential params u 0 := by
  rw [Real.norm_eq_abs, abs_of_pos (hu.isSolution.potential_pos hu.isAdmissible x)]
  by_cases hx : x = 0
  · rw [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let theta : Space params.N := ‖x‖⁻¹ • x
    have htheta : ‖theta‖ = 1 := by
      simp only [theta, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos]
      exact inv_mul_cancel₀ hxpos.ne'
    have hxray : ‖x‖ • theta = x := by
      dsimp [theta]
      rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    have hlt := (TfcTf000.P2Mass.ground_potential_strictAntiOn_general hu w htheta)
      (show (0 : ℝ) ∈ Ici 0 from (show (0 : ℝ) ≤ 0 from le_rfl))
      (show ‖x‖ ∈ Ici 0 from norm_nonneg x) hxpos
    simpa only [zero_smul, hxray] using hlt.le

end TfcTf000.P2Fractional
end
end
end
