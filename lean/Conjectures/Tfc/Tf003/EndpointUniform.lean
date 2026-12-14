import Conjectures.Tfc.Tf004.EndpointEquation
import Conjectures.Tfc.Tf003.EndpointKernelRows

-- Adapted from the original TFC 4.32.1 reference, published in the Goldbach Proofs
-- Apache-2.0 repository (commit 243c7a8980cd5688cb28803d8a461ec88d290945).
-- This port updates the package namespace and checker to 4.36.0.

/-!
# Uniform capture of every actual normalized radial ground state

F028, the original E3 bootstrap needed before E4. The separately authored
F034 kernel estimates are imported. Density Lp norms are bounded from E1
before a uniform profile bound is obtained. No capture or inverse estimate
is an original-state premise.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Endpoint

open RadialBoundary BoundaryScalar

def densityExponent (p q : ℝ) : ℝ := q / p
def kernelExponent (p q : ℝ) : ℝ := q / (q - p)

theorem endpoint_exponents {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p)
    (hpq : p < q) :
    1 < densityExponent p q ∧ 1 < kernelExponent p q ∧
      1 / kernelExponent p q + 1 / densityExponent p q = 1 ∧
      deltaMajorant N p q * kernelExponent p q < (N : ℝ) ∧
      p * densityExponent p q = q := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨(one_lt_div hp0).mpr hpq, (one_lt_div hqp).mpr (by linarith), ?_, ?_, ?_⟩
  · unfold densityExponent kernelExponent
    field_simp [hp0.ne', hq0.ne', hqp.ne']; ring
  · have heq : deltaMajorant N p q * kernelExponent p q = (N : ℝ) / 2 := by
      unfold deltaMajorant kernelExponent
      field_simp [hq0.ne', hqp.ne']
    rw [heq]
    linarith
  · unfold densityExponent
    field_simp [hp0.ne']

def uniformMomentBound (N : ℕ) (p q : ℝ) : ℝ :=
  ballVolume N * (1 + etaCoefficient N p q * deltaMajorant N p q) ^ (q / (q - 2))

def densityNormBound (N : ℕ) (p q : ℝ) : ℝ :=
  (uniformMomentBound N p q) ^ (1 / densityExponent p q)

def kernelErrorConstant (N : ℕ) (p q : ℝ) : ℝ :=
  EndpointKernel.deviationConstant N (deltaMajorant N p q) (kernelExponent p q) *
    densityNormBound N p q

def denominatorFloor (N : ℕ) (p q : ℝ) : ℝ :=
  (2 : ℝ) ^ (-deltaMajorant N p q) * ballVolume N

def kernelRatioConstant (N : ℕ) (p q : ℝ) : ℝ :=
  2 * kernelErrorConstant N p q / denominatorFloor N p q

theorem uniformMomentBound_pos {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 < uniformMomentBound N p q := by
  have hb : 0 < 1 + etaCoefficient N p q * deltaMajorant N p q := by
    exact add_pos zero_lt_one (mul_pos (etaCoefficient_pos hN hp hpq) (deltaMajorant_pos hN hp hpq))
  exact mul_pos (ballVolume_pos N) (Real.rpow_pos_of_pos hb _)

theorem denominatorFloor_pos (N : ℕ) (p q : ℝ) : 0 < denominatorFloor N p q :=
  mul_pos (Real.rpow_pos_of_pos two_pos _) (ballVolume_pos N)

theorem kernelErrorConstant_nonneg {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 ≤ kernelErrorConstant N p q :=
  mul_nonneg (EndpointKernel.deviationConstant_nonneg (deltaMajorant_pos hN hp hpq))
    (Real.rpow_nonneg (uniformMomentBound_pos hN hp hpq).le _)

theorem kernelRatioConstant_nonneg {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 ≤ kernelRatioConstant N p q :=
  div_nonneg (mul_nonneg two_pos.le (kernelErrorConstant_nonneg hN hp hpq))
    (denominatorFloor_pos N p q).le

theorem density_norm_moment {N : ℕ} {v : Profile N} {p q : ℝ} (hp : 0 < p) :
    (∫ y, ‖absPow p v y‖ ^ (densityExponent p q) ∂lebesgue N) = localLq q v := by
  have hexp : p * densityExponent p q = q := by
    unfold densityExponent
    field_simp [hp.ne']
  unfold localLq
  apply integral_congr_ae
  filter_upwards [] with y
  change ‖|v y| ^ p‖ ^ (densityExponent p q) = |v y| ^ q
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _), hexp]

private theorem ball_density_data {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hmajor : delta ≤ deltaMajorant N p q) {v : Profile N}
    (hpars : (nearNParameters N p q delta).IsAdmissible)
    (hv : AdmissibleFunction (nearNParameters N p q delta) v)
    (hshape : BallProfile v)
    (hratio : localLq q v / massL2 v = 1 + eta N p q delta) :
    let rho := absPow p v
    MemLp rho (ENNReal.ofReal (densityExponent p q)) (lebesgue N) ∧
      Integrable rho (lebesgue N) ∧
      (∀ᵐ y ∂lebesgue N, y ∉ unitBall N → rho y = 0) ∧
      (∀ᵐ y ∂lebesgue N, 0 ≤ rho y) ∧
      ballVolume N ≤ kernelMass rho ∧
      (∫ y, ‖rho y‖ ^ (densityExponent p q) ∂lebesgue N) ≤ uniformMomentBound N p q := by
  let rho : Profile N := absPow p v
  change MemLp rho (ENNReal.ofReal (densityExponent p q)) (lebesgue N) ∧
    Integrable rho (lebesgue N) ∧
    (∀ᵐ y ∂lebesgue N, y ∉ unitBall N → rho y = 0) ∧
    (∀ᵐ y ∂lebesgue N, 0 ≤ rho y) ∧
    ballVolume N ≤ kernelMass rho ∧
    (∫ y, ‖rho y‖ ^ (densityExponent p q) ∂lebesgue N) ≤ uniformMomentBound N p q
  have he := endpoint_exponents hN hp hpq
  have hq2 : 2 < q := hp.trans hpq
  have hLp : MemLp rho (ENNReal.ofReal (densityExponent p q)) (lebesgue N) :=
    AdmissibleFunction.density_memLp (params := nearNParameters N p q delta) (u := v)
      hv hpars (zero_lt_one.trans he.1)
      (by change 2 ≤ p * densityExponent p q; rw [he.2.2.2.2]; exact hq2.le)
      (by change p * densityExponent p q ≤ q; rw [he.2.2.2.2])
  have hL1 : Integrable rho (lebesgue N) :=
    AdmissibleFunction.absPow_integrable_between (params := nearNParameters N p q delta) (u := v)
      hv hpars hp.le hpq.le
  have hsupp : ∀ᵐ y ∂lebesgue N, y ∉ unitBall N → rho y = 0 := by
    filter_upwards [hshape] with y hy hB
    change |v y| ^ p = 0
    rw [hy.2 hB, abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]
  have hnon : ∀ᵐ y ∂lebesgue N, 0 ≤ rho y :=
    Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg (v y)) p
  have hmass : ballVolume N ≤ kernelMass rho := by
    rw [← ballIndicator_integral]
    apply integral_mono_ae (ballIndicator_integrable N) hL1
    filter_upwards [hshape] with y hy
    by_cases hB : y ∈ unitBall N
    · rw [ballIndicator, indicator_of_mem hB]
      exact Real.one_le_rpow ((hy.1 hB).trans (le_abs_self _)) (by linarith)
    · rw [ballIndicator, indicator_of_notMem hB]
      exact Real.rpow_nonneg (abs_nonneg _) _
  have hm := ball_moment_bounds hq2 hv.1 hv.2 hshape
    (eta_nonneg hN hp hpq hdelta.le hmajor) hratio
  have heta : eta N p q delta ≤ etaCoefficient N p q * deltaMajorant N p q :=
    (eta_le_linear hN hp hpq hdelta.le hmajor).trans
      (mul_le_mul_of_nonneg_left hmajor (etaCoefficient_pos hN hp hpq).le)
  have hbase : 1 + eta N p q delta ≤
      1 + etaCoefficient N p q * deltaMajorant N p q := by linarith only [heta]
  have hpow := Real.rpow_le_rpow
    (by linarith [eta_nonneg hN hp hpq hdelta.le hmajor] : 0 ≤ 1 + eta N p q delta)
    hbase (div_nonneg (by linarith : 0 ≤ q) (by linarith : 0 ≤ q - 2))
  have hmoment : localLq q v ≤ uniformMomentBound N p q :=
    hm.2.2.trans (mul_le_mul_of_nonneg_left hpow (ballVolume_pos N).le)
  exact ⟨hLp, hL1, hsupp, hnon, hmass,
    by rw [density_norm_moment (by linarith : 0 < p)]; exact hmoment⟩

set_option maxHeartbeats 800000 in
/-- Original admissibility and E1 pay every density input to the kernel bound. -/
theorem radial_ground_density_data {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hmajor : delta ≤ deltaMajorant N p q) {u : Profile N}
    (hu : IsGroundState (nearNParameters N p q delta) u) (w : WeakRadialWitness u) :
    let rho := absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)
    MemLp rho (ENNReal.ofReal (densityExponent p q)) (lebesgue N) ∧
      Integrable rho (lebesgue N) ∧
      (∀ᵐ y ∂lebesgue N, y ∉ unitBall N → rho y = 0) ∧
      (∀ᵐ y ∂lebesgue N, 0 ≤ rho y) ∧
      ballVolume N ≤ kernelMass rho ∧
      (∫ y, ‖rho y‖ ^ (densityExponent p q) ∂lebesgue N) ≤ uniformMomentBound N p q := by
  let v : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w
  have hpars : (nearNParameters N p q delta).IsAdmissible :=
    IsGroundState.isAdmissible (params := nearNParameters N p q delta) (u := u) hu
  have hsolution : IsSolution (nearNParameters N p q delta) u :=
    IsGroundState.isSolution (params := nearNParameters N p q delta) (u := u) hu
  have hv : AdmissibleFunction (nearNParameters N p q delta) v :=
    radialNormalizedProfile_admissible (params := nearNParameters N p q delta) (u := u) w hu hp
  have hshape : BallProfile v :=
    radialNormalizedProfile_ballProfile (params := nearNParameters N p q delta) (u := u) w hu hp
  have hR : 0 < w.supportRadius :=
    WeakRadialWitness.supportRadius_pos (params := nearNParameters N p q delta) (u := u)
      w hpars hsolution hp
  have hratio : localLq q v / massL2 v = 1 + eta N p q delta :=
    normalized_ground_moment_ratio (N := N) (p := p) (q := q) (delta := delta) (u := u)
      hN hp hpq hdelta hmajor hu hR
  exact ball_density_data (N := N) (p := p) (q := q) (delta := delta) (v := v)
    hN hp hpq hdelta hmajor hpars hv hshape hratio

/-- Actual row finiteness, signed O(delta) deviation and positive denominator,
uniformly at every closed-ball point and for every actual original state. -/
theorem radial_ground_kernel_bounds {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hmajor : delta ≤ deltaMajorant N p q) {u : Profile N}
    (hu : IsGroundState (nearNParameters N p q delta) u) (w : WeakRadialWitness u)
    {x : Space N} (hx : x ∈ Metric.closedBall (0 : Space N) 1) :
    let rho := absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)
    Integrable (fun y => ‖x - y‖ ^ (-delta) * rho y) (lebesgue N) ∧
      |kernelDeviation N delta rho x| ≤ kernelErrorConstant N p q * delta ∧
      denominatorFloor N p q ≤ bareKernelPotential N delta rho x := by
  let rho : Profile N := absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)
  change Integrable (fun y => ‖x - y‖ ^ (-delta) * rho y) (lebesgue N) ∧
    |kernelDeviation N delta rho x| ≤ kernelErrorConstant N p q * delta ∧
    denominatorFloor N p q ≤ bareKernelPotential N delta rho x
  have he := endpoint_exponents hN hp hpq
  obtain ⟨hLp, hL1, hsupp, hnon, hmass, hmoment⟩ :=
    radial_ground_density_data hN hp hpq hdelta hmajor hu w
  obtain ⟨hi, hb⟩ := EndpointKernel.row_integrable_and_error hN
    (deltaMajorant_pos hN hp hpq) hdelta.le hmajor he.2.1 he.1 he.2.2.1 he.2.2.2.1
    hLp hL1 hsupp hx
  have hnorm := Real.rpow_le_rpow (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _)
    hmoment (div_nonneg zero_le_one (zero_lt_one.trans he.1).le)
  have hcoeff : 0 ≤ EndpointKernel.deviationConstant N (deltaMajorant N p q) (kernelExponent p q) * delta :=
    mul_nonneg (EndpointKernel.deviationConstant_nonneg (deltaMajorant_pos hN hp hpq)) hdelta.le
  have herr : |kernelDeviation N delta rho x| ≤ kernelErrorConstant N p q * delta := by
    calc
      _ ≤ _ := hb
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hcoeff
      _ = _ := by unfold kernelErrorConstant densityNormBound; ring
  have hlo := EndpointKernel.row_lower hN hdelta.le hmajor hL1 hnon hsupp hx hi
  have hfloor : denominatorFloor N p q ≤ bareKernelPotential N delta rho x :=
    (mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg two_pos.le _)).trans hlo
  exact ⟨hi, herr, hfloor⟩

theorem radial_ground_kernel_ratio_bound {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hmajor : delta ≤ deltaMajorant N p q) {u : Profile N}
    (hu : IsGroundState (nearNParameters N p q delta) u) (w : WeakRadialWitness u)
    {e x : Space N} (he : ‖e‖ = 1) (hx : x ∈ Metric.closedBall (0 : Space N) 1) :
    let rho := absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)
    |bareKernelPotential N delta rho x / bareKernelPotential N delta rho e - 1| ≤
      kernelRatioConstant N p q * delta := by
  let rho : Profile N := absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)
  change |bareKernelPotential N delta rho x / bareKernelPotential N delta rho e - 1| ≤
    kernelRatioConstant N p q * delta
  have heB : e ∈ Metric.closedBall (0 : Space N) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, he] using (le_refl (1 : ℝ))
  obtain ⟨_, hEx, _⟩ := radial_ground_kernel_bounds hN hp hpq hdelta hmajor hu w hx
  obtain ⟨_, hEe, hDe⟩ := radial_ground_kernel_bounds hN hp hpq hdelta hmajor hu w heB
  have hD : 0 < bareKernelPotential N delta rho e :=
    (denominatorFloor_pos N p q).trans_le hDe
  have hdiff : |bareKernelPotential N delta rho x - bareKernelPotential N delta rho e| ≤
      2 * kernelErrorConstant N p q * delta := by
    have h := abs_sub_le (kernelDeviation N delta rho x) 0 (kernelDeviation N delta rho e)
    simp only [sub_zero, zero_sub, abs_neg] at h
    have heq : kernelDeviation N delta rho x - kernelDeviation N delta rho e =
        bareKernelPotential N delta rho x - bareKernelPotential N delta rho e := by
      unfold kernelDeviation
      ring
    rw [heq] at h
    have hEx' : |kernelDeviation N delta rho x| ≤ kernelErrorConstant N p q * delta := hEx
    have hEe' : |kernelDeviation N delta rho e| ≤ kernelErrorConstant N p q * delta := hEe
    exact h.trans ((add_le_add hEx' hEe').trans_eq (by ring))
  have hquot : bareKernelPotential N delta rho x / bareKernelPotential N delta rho e - 1 =
      (bareKernelPotential N delta rho x - bareKernelPotential N delta rho e) /
        bareKernelPotential N delta rho e := by field_simp [hD.ne']
  rw [hquot, abs_div, abs_of_pos hD]
  calc
    _ ≤ (2 * kernelErrorConstant N p q * delta) / bareKernelPotential N delta rho e :=
      div_le_div_of_nonneg_right hdiff hD.le
    _ ≤ (2 * kernelErrorConstant N p q * delta) / denominatorFloor N p q :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg two_pos.le (kernelErrorConstant_nonneg hN hp hpq)) hdelta.le)
        (denominatorFloor_pos N p q) hDe
    _ = kernelRatioConstant N p q * delta := by unfold kernelRatioConstant; ring

def captureThreshold (N : ℕ) (p q : ℝ) : ℝ :=
  min (deltaMajorant N p q)
    ((boundaryNonlinearity p q (2 * jumpValue p q) - boundaryNonlinearity p q (jumpValue p q)) /
      (2 * boundaryNonlinearity p q (jumpValue p q) * (kernelRatioConstant N p q + 1)))

theorem captureThreshold_pos {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p)
    (hpq : p < q) : 0 < captureThreshold N p q := by
  have hL := jumpValue_pos hp hpq
  have hgap := boundary_strictMonoOn_jump_branch hp hpq
    (show jumpValue p q ∈ Ici (jumpValue p q) by change jumpValue p q ≤ jumpValue p q; exact le_rfl)
    (show 2 * jumpValue p q ∈ Ici (jumpValue p q) by change jumpValue p q ≤ 2 * jumpValue p q; linarith)
    (by linarith)
  exact lt_min (deltaMajorant_pos hN hp hpq)
    (div_pos (sub_pos.mpr hgap) (mul_pos (mul_pos two_pos (boundaryNonlinearity_pos hL))
      (by linarith [kernelRatioConstant_nonneg hN hp hpq])))

private theorem profile_capture_of_ratio {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ captureThreshold N p q) {v : Profile N}
    (hshape : BallProfile v)
    (hratio : ∀ᵐ x ∂lebesgue N, x ∈ unitBall N →
      |boundaryNonlinearity p q (jumpValue p q * v x) /
        boundaryNonlinearity p q (jumpValue p q) - 1| ≤ kernelRatioConstant N p q * delta) :
    ∀ᵐ x ∂lebesgue N, x ∈ unitBall N →
      v x ∈ Icc (1 : ℝ) 2 := by
  let L := jumpValue p q
  let C := kernelRatioConstant N p q
  let F := boundaryNonlinearity p q L
  let G := boundaryNonlinearity p q (2 * L) - F
  have hL : 0 < L := jumpValue_pos hp hpq
  have hF : 0 < F := boundaryNonlinearity_pos hL
  have hC : 0 ≤ C := kernelRatioConstant_nonneg hN hp hpq
  have hsmall' : delta ≤ G / (2 * F * (C + 1)) := hsmall.trans (min_le_right _ _)
  have hgap : 0 < G := sub_pos.mpr (boundary_strictMonoOn_jump_branch hp hpq
    (show L ∈ Ici L by change L ≤ L; exact le_rfl)
    (show 2 * L ∈ Ici L by change L ≤ 2 * L; linarith) (by linarith))
  have hstrict : F * (1 + C * delta) < boundaryNonlinearity p q (2 * L) := by
    have hden : 0 < 2 * F * (C + 1) := by positivity
    have h := (le_div_iff₀ hden).mp hsmall'
    have hprod : 0 ≤ F * delta := mul_nonneg hF.le hdelta.le
    have hG : G = boundaryNonlinearity p q (2 * L) - F := rfl
    nlinarith [hG]
  filter_upwards [hratio, hshape] with x hx hs hxb
  have hlo : 1 ≤ v x := hs.1 hxb
  refine ⟨hlo, ?_⟩
  have hb' : |boundaryNonlinearity p q (L * v x) / F - 1| ≤ C * delta := hx hxb
  have hupper : boundaryNonlinearity p q (L * v x) / F ≤ 1 + C * delta := by
    have h := le_abs_self (boundaryNonlinearity p q (L * v x) / F - 1)
    linarith only [h, hb']
  have hup : boundaryNonlinearity p q (L * v x) < boundaryNonlinearity p q (2 * L) :=
    ((div_le_iff₀ hF).mp hupper).trans_lt (by nlinarith [hstrict])
  by_contra hnot
  have hv2 : 2 ≤ v x := le_of_lt (lt_of_not_ge hnot)
  have hsbranch : L * v x ∈ Ici L := by change L ≤ L * v x; nlinarith
  have htwo : 2 * L ∈ Ici L := by change L ≤ 2 * L; linarith
  have hmon := (boundary_strictMonoOn_jump_branch hp hpq).monotoneOn htwo hsbranch
    (by nlinarith : 2 * L ≤ L * v x)
  exact (not_le_of_gt hup) hmon

set_option maxHeartbeats 800000 in
/-- Uniform capture is a conclusion for every actual original state. -/
theorem radial_ground_profile_capture {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ captureThreshold N p q) {u : Profile N}
    (hu : IsGroundState (nearNParameters N p q delta) u) (w : WeakRadialWitness u) :
    ∀ᵐ x ∂lebesgue N, x ∈ unitBall N →
      radialNormalizedProfile (nearNParameters N p q delta) w x ∈ Icc (1 : ℝ) 2 := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space N) (zero_le_one : (0 : ℝ) ≤ 1)
  let v : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w
  have hmajor : delta ≤ deltaMajorant N p q := hsmall.trans (min_le_left _ _)
  have hshape : BallProfile v :=
    radialNormalizedProfile_ballProfile (params := nearNParameters N p q delta) (u := u) w hu hp
  have heq := radial_ground_normalized_equation (N := N) (p := p) (q := q) (delta := delta) (u := u)
    hp hu w he
  have hratio : ∀ᵐ x ∂lebesgue N, x ∈ unitBall N →
      |boundaryNonlinearity p q (jumpValue p q * v x) /
        boundaryNonlinearity p q (jumpValue p q) - 1| ≤ kernelRatioConstant N p q * delta := by
    filter_upwards [heq] with x hx hB
    have hx' : boundaryNonlinearity p q (jumpValue p q * v x) /
        boundaryNonlinearity p q (jumpValue p q) =
      bareKernelPotential N delta (absPow p v) x / bareKernelPotential N delta (absPow p v) e := hx hB
    exact (congrArg (fun a : ℝ => |a - 1|) hx').le.trans
      (radial_ground_kernel_ratio_bound (N := N) (p := p) (q := q) (delta := delta) (u := u)
        hN hp hpq hdelta hmajor hu w he
        (Metric.ball_subset_closedBall hB))
  exact profile_capture_of_ratio (N := N) (p := p) (q := q) (delta := delta) (v := v)
    hN hp hpq hdelta hsmall hshape hratio

end TfcTf000.Endpoint
