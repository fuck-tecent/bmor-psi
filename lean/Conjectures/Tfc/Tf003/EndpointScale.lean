import Conjectures.Tfc.Tf003.EndpointPairComparison

-- Adapted from the original TFC 4.32.1 reference, published in the Goldbach Proofs
-- Apache-2.0 repository (commit 243c7a8980cd5688cb28803d8a461ec88d290945).
-- This port updates the package namespace and checker to 4.36.0.

/-!
# Original physical scale recovered after the actual pair comparison

F028, original E5a. The Gamma-Riesz prefactor and true support radius remain
literal. This is equality at the fixed original coefficient, not a quotient
by dilation. The hypotheses remain centered weak radial original ground states.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Endpoint
open RadialBoundary BoundaryScalar

theorem radial_ground_supportRadius_eq {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ pairThreshold N p q) {u1 u2 : Profile N}
    (hu1 : IsGroundState (nearNParameters N p q delta) u1)
    (hu2 : IsGroundState (nearNParameters N p q delta) u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    w1.supportRadius = w2.supportRadius := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space N) (zero_le_one : (0 : ℝ) ≤ 1)
  let v1 : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w1
  let v2 : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w2
  let alpha := (N : ℝ) - delta
  let L := jumpValue p q
  let K := bareKernelPotential N delta (absPow p v1) e
  let c := rieszConstant N alpha * L ^ p * K
  have hR1 : 0 < w1.supportRadius := w1.supportRadius_pos hu1.isAdmissible hu1.isSolution hp
  have hR2 : 0 < w2.supportRadius := w2.supportRadius_pos hu2.isAdmissible hu2.isSolution hp
  have ha : 0 < alpha := hu1.isAdmissible.alpha_pos
  have haN : alpha < (N : ℝ) := hu1.isAdmissible.alpha_lt_N
  have hL : 0 < L := jumpValue_pos hp hpq
  have hK : 0 < K := radial_ground_boundary_kernel_pos hp hu1 w1 he
  have hc : 0 < c :=
    mul_pos (mul_pos (rieszConstant_pos ha haN) (Real.rpow_pos_of_pos hL _)) hK
  have hprofiles : v1 =ᵐ[lebesgue N] v2 :=
    radial_ground_profiles_unique hN hp hpq hdelta hsmall hu1 hu2 w1 w2
  have hKeq : K = bareKernelPotential N delta (absPow p v2) e := by
    apply integral_congr_ae
    filter_upwards [hprofiles] with y hy
    change ‖e - y‖ ^ (-delta) * |v1 y| ^ p = ‖e - y‖ ^ (-delta) * |v2 y| ^ p
    rw [hy]
  have hb1 : boundaryNonlinearity p q L = c * w1.supportRadius ^ alpha := by
    have hb : boundaryNonlinearity p q L =
        rieszConstant N alpha * L ^ p * w1.supportRadius ^ alpha * K :=
      radial_ground_boundary_scale hp hu1 w1 he
    exact hb.trans (by unfold c; ring)
  have hb2 : boundaryNonlinearity p q L = c * w2.supportRadius ^ alpha := by
    have hb : boundaryNonlinearity p q L =
        rieszConstant N alpha * L ^ p * w2.supportRadius ^ alpha *
          bareKernelPotential N delta (absPow p v2) e :=
      radial_ground_boundary_scale hp hu2 w2 he
    rw [← hKeq] at hb
    exact hb.trans (by unfold c; ring)
  have hpow : w1.supportRadius ^ alpha = w2.supportRadius ^ alpha :=
    mul_left_cancel₀ hc.ne' (hb1.symm.trans hb2)
  exact Real.rpow_left_injOn ha.ne' hR1.le hR2.le hpow

/-- Same original coefficient, same physical scale, and actual AE equality. -/
theorem radial_ground_original_eq {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ pairThreshold N p q) {u1 u2 : Profile N}
    (hu1 : IsGroundState (nearNParameters N p q delta) u1)
    (hu2 : IsGroundState (nearNParameters N p q delta) u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    u1 =ᵐ[lebesgue N] u2 := by
  let v1 : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w1
  let v2 : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w2
  let L := jumpValue p q
  have hL : 0 < L := jumpValue_pos hp hpq
  have hR1 : 0 < w1.supportRadius := w1.supportRadius_pos hu1.isAdmissible hu1.isSolution hp
  have hR2 : 0 < w2.supportRadius := w2.supportRadius_pos hu2.isAdmissible hu2.isSolution hp
  have hReq := radial_ground_supportRadius_eq hN hp hpq hdelta hsmall hu1 hu2 w1 w2
  have hprofiles : v1 =ᵐ[lebesgue N] v2 :=
    radial_ground_profiles_unique hN hp hpq hdelta hsmall hu1 hu2 w1 w2
  have hscaled := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N))
    (inv_ne_zero hR1.ne')).ae hprofiles
  have hrec1 : u1 = fun y => L * dilate w1.supportRadius v1 y :=
    normalizedProfile_reconstruct u1 hR1 hL
  have hrec2 : u2 = fun y => L * dilate w2.supportRadius v2 y :=
    normalizedProfile_reconstruct u2 hR2 hL
  filter_upwards [hscaled] with y hy
  calc
    u1 y = L * v1 (w1.supportRadius⁻¹ • y) := congrArg (fun f : Profile N => f y) hrec1
    _ = L * v2 (w1.supportRadius⁻¹ • y) := congrArg (fun a : ℝ => L * a) hy
    _ = L * v2 (w2.supportRadius⁻¹ • y) := by rw [hReq]
    _ = u2 y := (congrArg (fun f : Profile N => f y) hrec2).symm

/-- The near-N neighborhood depends only on N,p,q, and every actual pair is
equal in original coordinates. No existence or symmetry theorem is added. -/
theorem nearN_centered_weak_radial_ground_unique {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) :
    ∃ delta0 > 0, ∀ delta : ℝ, 0 < delta → delta ≤ delta0 →
      ∀ u1 u2 : Profile N, IsGroundState (nearNParameters N p q delta) u1 →
        IsGroundState (nearNParameters N p q delta) u2 →
        ∀ _w1 : WeakRadialWitness u1, ∀ _w2 : WeakRadialWitness u2,
          u1 =ᵐ[lebesgue N] u2 := by
  refine ⟨pairThreshold N p q, pairThreshold_pos hN hp hpq, ?_⟩
  intro delta hdelta hsmall u1 u2 hu1 hu2 w1 w2
  exact radial_ground_original_eq hN hp hpq hdelta hsmall hu1 hu2 w1 w2

end TfcTf000.Endpoint
