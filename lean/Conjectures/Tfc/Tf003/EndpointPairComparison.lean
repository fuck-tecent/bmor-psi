import Conjectures.Tfc.Tf003.EndpointProfileCapture

-- Adapted from the original TFC 4.32.1 reference, published in the Goldbach Proofs
-- Apache-2.0 repository (commit 243c7a8980cd5688cb28803d8a461ec88d290945).
-- This port updates the package namespace and checker to 4.36.0.

/-!
# Actual arbitrary-pair comparison near alpha=N

F028, original E4. The finite ball support and actual density Lp data are paid
by E0--E3. The signed kernel estimate is the separately proved F034 input.
Both varying denominator terms are retained. The final profile equality is
for two arbitrary actual centered weak radial original ground states.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Endpoint
open RadialBoundary BoundaryScalar

def supportedKernelConstant (N : ℕ) (p q : ℝ) : ℝ :=
  EndpointKernel.deviationConstant N (deltaMajorant N p q) (kernelExponent p q) *
    (ballVolume N) ^ (1 / densityExponent p q)

def kernelMassDifferenceConstant (N : ℕ) (p q : ℝ) : ℝ :=
  ballVolume N + supportedKernelConstant N p q * deltaMajorant N p q

def pairRatioConstant (N : ℕ) (p q : ℝ) : ℝ :=
  2 * supportedKernelConstant N p q / denominatorFloor N p q +
    2 * kernelErrorConstant N p q * kernelMassDifferenceConstant N p q /
      (denominatorFloor N p q) ^ (2 : ℕ)

def pairContractConstant (N : ℕ) (p q : ℝ) : ℝ :=
  boundaryNonlinearity p q (jumpValue p q) * pairRatioConstant N p q *
    powerLipschitzConstant p / (jumpValue p q * inverseSlope p q)

def pairThreshold (N : ℕ) (p q : ℝ) : ℝ :=
  min (captureThreshold N p q) (1 / (2 * (pairContractConstant N p q + 1)))

theorem supportedKernelConstant_nonneg {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 ≤ supportedKernelConstant N p q :=
  mul_nonneg (EndpointKernel.deviationConstant_nonneg (deltaMajorant_pos hN hp hpq))
    (Real.rpow_nonneg (ballVolume_pos N).le _)

theorem kernelMassDifferenceConstant_pos {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 < kernelMassDifferenceConstant N p q := by
  exact add_pos_of_pos_of_nonneg (ballVolume_pos N)
    (mul_nonneg (supportedKernelConstant_nonneg hN hp hpq) (deltaMajorant_pos hN hp hpq).le)

theorem pairRatioConstant_nonneg {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 ≤ pairRatioConstant N p q := by
  have hC := supportedKernelConstant_nonneg hN hp hpq
  have hE := kernelErrorConstant_nonneg hN hp hpq
  have hA := (kernelMassDifferenceConstant_pos hN hp hpq).le
  have hf := (denominatorFloor_pos N p q).le
  unfold pairRatioConstant
  exact add_nonneg (div_nonneg (mul_nonneg two_pos.le hC) hf)
    (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hE) hA) (sq_nonneg _))

theorem pairContractConstant_nonneg {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 ≤ pairContractConstant N p q :=
  div_nonneg (mul_nonneg (mul_nonneg (boundaryNonlinearity_pos (jumpValue_pos hp hpq)).le
    (pairRatioConstant_nonneg hN hp hpq)) (powerLipschitzConstant_pos hp).le)
    (mul_pos (jumpValue_pos hp hpq) (inverseSlope_pos hp hpq)).le

theorem pairThreshold_pos {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 < pairThreshold N p q :=
  lt_min (captureThreshold_pos hN hp hpq)
    (div_pos zero_lt_one (by linarith [pairContractConstant_nonneg hN hp hpq]))

/-- A finite ball support converts an actual essential bound into an Lz bound. -/
theorem supported_density_norm_bound {N : ℕ} {rho : Profile N} {z B : ℝ}
    (hz : 0 < z) (hB : 0 ≤ B)
    (hrho : MemLp rho (ENNReal.ofReal z) (lebesgue N))
    (hsupp : ∀ᵐ y ∂lebesgue N, y ∉ unitBall N → rho y = 0)
    (hbound : ∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ B) :
    (∫ y, ‖rho y‖ ^ z ∂lebesgue N) ^ (1 / z) ≤ B * (ballVolume N) ^ (1 / z) := by
  have hi : Integrable (fun y => ‖rho y‖ ^ z) (lebesgue N) := by
    simpa only [ENNReal.toReal_ofReal hz.le] using
      hrho.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hz) ENNReal.ofReal_ne_top
  have hm : (∫ y, ‖rho y‖ ^ z ∂lebesgue N) ≤ B ^ z * ballVolume N := by
    rw [← ballIndicator_integral, ← integral_const_mul]
    apply integral_mono_ae hi ((ballIndicator_integrable N).const_mul _)
    filter_upwards [hsupp, hbound] with y hy hb
    by_cases hball : y ∈ unitBall N
    · rw [ballIndicator, indicator_of_mem hball, mul_one]
      exact Real.rpow_le_rpow (norm_nonneg _) hb hz.le
    · rw [hy hball, norm_zero, Real.zero_rpow hz.ne', ballIndicator,
        indicator_of_notMem hball, mul_zero]
  have h := Real.rpow_le_rpow
    (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _) hm (by positivity : 0 ≤ 1 / z)
  have heq : (B ^ z * ballVolume N) ^ (1 / z) = B * (ballVolume N) ^ (1 / z) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hB _) (ballVolume_pos N).le,
      ← Real.rpow_mul hB, mul_one_div_cancel hz.ne', Real.rpow_one]
  exact h.trans_eq heq

theorem supported_density_mass_bound {N : ℕ} {rho : Profile N} {B : ℝ}
    (_hB : 0 ≤ B) (hrho : Integrable rho (lebesgue N))
    (hsupp : ∀ᵐ y ∂lebesgue N, y ∉ unitBall N → rho y = 0)
    (hbound : ∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ B) :
    |kernelMass rho| ≤ B * ballVolume N := by
  have hm : (∫ y, ‖rho y‖ ∂lebesgue N) ≤ B * ballVolume N := by
    rw [← ballIndicator_integral, ← integral_const_mul]
    apply integral_mono_ae hrho.norm ((ballIndicator_integrable N).const_mul _)
    filter_upwards [hsupp, hbound] with y hy hb
    by_cases hball : y ∈ unitBall N
    · simpa only [ballIndicator, indicator_of_mem hball, mul_one] using hb
    · rw [hy hball, norm_zero, ballIndicator, indicator_of_notMem hball, mul_zero]
  have hnorm : |kernelMass rho| ≤ (∫ y, ‖rho y‖ ∂lebesgue N) := by
    simpa only [kernelMass, Real.norm_eq_abs] using norm_integral_le_integral_norm rho
  exact hnorm.trans hm

theorem supported_density_deviation_bound {N : ℕ} (hN : 1 ≤ N) {p q delta B : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 ≤ delta)
    (hmajor : delta ≤ deltaMajorant N p q) (hB : 0 ≤ B) {rho : Profile N}
    (hrho : MemLp rho (ENNReal.ofReal (densityExponent p q)) (lebesgue N))
    (hL1 : Integrable rho (lebesgue N))
    (hsupp : ∀ᵐ y ∂lebesgue N, y ∉ unitBall N → rho y = 0)
    (hbound : ∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ B)
    {x : Space N} (hx : x ∈ Metric.closedBall (0 : Space N) 1) :
    |kernelDeviation N delta rho x| ≤ supportedKernelConstant N p q * delta * B := by
  have he := endpoint_exponents hN hp hpq
  have hb := (EndpointKernel.row_integrable_and_error hN
    (deltaMajorant_pos hN hp hpq) hdelta hmajor he.2.1 he.1 he.2.2.1 he.2.2.2.1
    hrho hL1 hsupp hx).2
  have hn := supported_density_norm_bound (zero_lt_one.trans he.1) hB hrho hsupp hbound
  exact hb.trans ((mul_le_mul_of_nonneg_left hn
    (mul_nonneg (EndpointKernel.deviationConstant_nonneg (deltaMajorant_pos hN hp hpq))
      hdelta)).trans_eq (by unfold supportedKernelConstant; ring))

theorem bareKernelPotential_sub {N : ℕ} {delta : ℝ} {rho sigma : Profile N} {x : Space N}
    (hrho : Integrable (fun y => ‖x - y‖ ^ (-delta) * rho y) (lebesgue N))
    (hsigma : Integrable (fun y => ‖x - y‖ ^ (-delta) * sigma y) (lebesgue N)) :
    bareKernelPotential N delta (fun y => rho y - sigma y) x =
      bareKernelPotential N delta rho x - bareKernelPotential N delta sigma x := by
  unfold bareKernelPotential
  rw [← integral_sub hrho hsigma]
  apply integral_congr_ae
  filter_upwards [] with y
  ring

theorem kernelDeviation_sub {N : ℕ} {delta : ℝ} {rho sigma : Profile N} {x : Space N}
    (hrho : Integrable rho (lebesgue N)) (hsigma : Integrable sigma (lebesgue N))
    (hKrho : Integrable (fun y => ‖x - y‖ ^ (-delta) * rho y) (lebesgue N))
    (hKsigma : Integrable (fun y => ‖x - y‖ ^ (-delta) * sigma y) (lebesgue N)) :
    kernelDeviation N delta (fun y => rho y - sigma y) x =
      kernelDeviation N delta rho x - kernelDeviation N delta sigma x := by
  unfold kernelDeviation
  rw [bareKernelPotential_sub hKrho hKsigma]
  unfold kernelMass
  rw [integral_sub hrho hsigma]
  ring

private theorem normalized_ratio_comparison {D1 D2 H1 H2 floor A B C : ℝ}
    (hf : 0 < floor) (hD1 : floor ≤ D1) (hD2 : floor ≤ D2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hH : |H1 - H2| ≤ A) (hH2 : |H2| ≤ B) (hD : |D1 - D2| ≤ C) :
    |(1 + H1 / D1) - (1 + H2 / D2)| ≤ A / floor + B * C / floor ^ (2 : ℕ) := by
  have h1 : 0 < D1 := hf.trans_le hD1
  have h2 : 0 < D2 := hf.trans_le hD2
  have hid : (1 + H1 / D1) - (1 + H2 / D2) =
      (H1 - H2) / D1 + H2 * (D2 - D1) / (D1 * D2) := by
    field_simp [h1.ne', h2.ne']; ring
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_of_pos h1, abs_div, abs_of_pos (mul_pos h1 h2), abs_mul,
    abs_sub_comm D2 D1]
  apply add_le_add
  · exact (div_le_div_of_nonneg_right hH h1.le).trans
      (div_le_div_of_nonneg_left hA hf hD1)
  · have hn : |H2| * |D1 - D2| ≤ B * C :=
      mul_le_mul hH2 hD (abs_nonneg _) hB
    have hden : floor ^ (2 : ℕ) ≤ D1 * D2 := by
      simpa only [pow_two] using mul_le_mul hD1 hD2 hf.le h1.le
    exact (div_le_div_of_nonneg_right hn (mul_pos h1 h2).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hB hC) (pow_pos hf 2) hden)

/-- Actual arbitrary profiles pay the signed density difference inputs. -/
theorem radial_ground_pair_density_data {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ captureThreshold N p q) {u1 u2 : Profile N}
    (hu1 : IsGroundState (nearNParameters N p q delta) u1)
    (hu2 : IsGroundState (nearNParameters N p q delta) u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    let v1 := radialNormalizedProfile (nearNParameters N p q delta) w1
    let v2 := radialNormalizedProfile (nearNParameters N p q delta) w2
    let rho := fun y => absPow p v1 y - absPow p v2 y
    let M := lpNorm (fun y => v1 y - v2 y) ∞ (lebesgue N)
    MemLp (fun y => v1 y - v2 y) ∞ (lebesgue N) ∧
      MemLp rho (ENNReal.ofReal (densityExponent p q)) (lebesgue N) ∧
      Integrable rho (lebesgue N) ∧
      (∀ᵐ y ∂lebesgue N, y ∉ unitBall N → rho y = 0) ∧
      (∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ powerLipschitzConstant p * M) := by
  let v1 : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w1
  let v2 : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w2
  let rho : Profile N := fun y => absPow p v1 y - absPow p v2 y
  let M := lpNorm (fun y => v1 y - v2 y) ∞ (lebesgue N)
  change MemLp (fun y => v1 y - v2 y) ∞ (lebesgue N) ∧
    MemLp rho (ENNReal.ofReal (densityExponent p q)) (lebesgue N) ∧
    Integrable rho (lebesgue N) ∧
    (∀ᵐ y ∂lebesgue N, y ∉ unitBall N → rho y = 0) ∧
    (∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ powerLipschitzConstant p * M)
  have hmajor : delta ≤ deltaMajorant N p q := hsmall.trans (min_le_left _ _)
  have hdata1 := radial_ground_density_data hN hp hpq hdelta hmajor hu1 w1
  have hdata2 := radial_ground_density_data hN hp hpq hdelta hmajor hu2 w2
  have htop1 : MemLp v1 ∞ (lebesgue N) :=
    (radial_ground_profile_top_data hN hp hpq hdelta hsmall hu1 w1).1
  have htop2 : MemLp v2 ∞ (lebesgue N) :=
    (radial_ground_profile_top_data hN hp hpq hdelta hsmall hu2 w2).1
  have hdiff : MemLp (fun y => v1 y - v2 y) ∞ (lebesgue N) := by
    simpa only [Pi.sub_def] using htop1.sub htop2
  have hLp : MemLp rho (ENNReal.ofReal (densityExponent p q)) (lebesgue N) := by
    have hLp1 : MemLp (absPow p v1) (ENNReal.ofReal (densityExponent p q)) (lebesgue N) := hdata1.1
    have hLp2 : MemLp (absPow p v2) (ENNReal.ofReal (densityExponent p q)) (lebesgue N) := hdata2.1
    simpa only [Pi.sub_def] using hLp1.sub hLp2
  have hL1 : Integrable rho (lebesgue N) := by
    have hL11 : Integrable (absPow p v1) (lebesgue N) := hdata1.2.1
    have hL12 : Integrable (absPow p v2) (lebesgue N) := hdata2.2.1
    simpa only [Pi.sub_def] using hL11.sub hL12
  have hsupp : ∀ᵐ y ∂lebesgue N, y ∉ unitBall N → rho y = 0 := by
    filter_upwards [hdata1.2.2.1, hdata2.2.2.1] with y hy1 hy2 hy
    change absPow p v1 y - absPow p v2 y = 0
    have hy1' : absPow p v1 y = 0 := hy1 hy
    have hy2' : absPow p v2 y = 0 := hy2 hy
    rw [hy1', hy2', sub_self]
  have hcap1 := radial_ground_profile_capture hN hp hpq hdelta hsmall hu1 w1
  have hcap2 := radial_ground_profile_capture hN hp hpq hdelta hsmall hu2 w2
  have hbound : ∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ powerLipschitzConstant p * M := by
    filter_upwards [hcap1, hcap2, hsupp, ae_le_lpNorm_exponent_top hdiff] with y hc1 hc2 hs hm
    by_cases hy : y ∈ unitBall N
    · have hi1 : v1 y ∈ Icc (1 : ℝ) 2 := hc1 hy
      have hi2 : v2 y ∈ Icc (1 : ℝ) 2 := hc2 hy
      change ‖|v1 y| ^ p - |v2 y| ^ p‖ ≤ powerLipschitzConstant p * M
      rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hi1.1),
        abs_of_nonneg (zero_le_one.trans hi2.1)]
      exact (captured_power_lipschitz hp hi1 hi2).trans
        (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hm)
          (powerLipschitzConstant_pos hp).le)
    · rw [hs hy, norm_zero]
      exact mul_nonneg (powerLipschitzConstant_pos hp).le lpNorm_nonneg
  exact ⟨hdiff, hLp, hL1, hsupp, hbound⟩

theorem radial_ground_pair_kernel_ratio_bound {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ captureThreshold N p q) {u1 u2 : Profile N}
    (hu1 : IsGroundState (nearNParameters N p q delta) u1)
    (hu2 : IsGroundState (nearNParameters N p q delta) u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2)
    {e x : Space N} (he : ‖e‖ = 1) (hx : x ∈ Metric.closedBall (0 : Space N) 1) :
    let v1 := radialNormalizedProfile (nearNParameters N p q delta) w1
    let v2 := radialNormalizedProfile (nearNParameters N p q delta) w2
    |bareKernelPotential N delta (absPow p v1) x / bareKernelPotential N delta (absPow p v1) e -
        bareKernelPotential N delta (absPow p v2) x / bareKernelPotential N delta (absPow p v2) e| ≤
      pairRatioConstant N p q * powerLipschitzConstant p * delta *
        lpNorm (fun y => v1 y - v2 y) ∞ (lebesgue N) := by
  let v1 : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w1
  let v2 : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w2
  let rho1 : Profile N := absPow p v1
  let rho2 : Profile N := absPow p v2
  let rho : Profile N := fun y => rho1 y - rho2 y
  let M := lpNorm (fun y => v1 y - v2 y) ∞ (lebesgue N)
  let B := powerLipschitzConstant p * M
  let C := supportedKernelConstant N p q
  let E := kernelErrorConstant N p q
  let A := kernelMassDifferenceConstant N p q
  let floor := denominatorFloor N p q
  let D1 := bareKernelPotential N delta rho1 e
  let D2 := bareKernelPotential N delta rho2 e
  let H1 := bareKernelPotential N delta rho1 x - D1
  let H2 := bareKernelPotential N delta rho2 x - D2
  change |bareKernelPotential N delta rho1 x / D1 - bareKernelPotential N delta rho2 x / D2| ≤
    pairRatioConstant N p q * powerLipschitzConstant p * delta * M
  have hmajor : delta ≤ deltaMajorant N p q := hsmall.trans (min_le_left _ _)
  have hC : 0 ≤ C := supportedKernelConstant_nonneg hN hp hpq
  have hE : 0 ≤ E := kernelErrorConstant_nonneg hN hp hpq
  have hA : 0 ≤ A := (kernelMassDifferenceConstant_pos hN hp hpq).le
  have hB : 0 ≤ B := mul_nonneg (powerLipschitzConstant_pos hp).le lpNorm_nonneg
  have hfloor : 0 < floor := denominatorFloor_pos N p q
  have heB : e ∈ Metric.closedBall (0 : Space N) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, he] using (le_refl (1 : ℝ))
  obtain ⟨_, hLp, hL1, hsupp, hbound⟩ :=
    radial_ground_pair_density_data hN hp hpq hdelta hsmall hu1 hu2 w1 w2
  have hdata1 := radial_ground_density_data hN hp hpq hdelta hmajor hu1 w1
  have hdata2 := radial_ground_density_data hN hp hpq hdelta hmajor hu2 w2
  obtain ⟨hK1x, hE1x, _⟩ := radial_ground_kernel_bounds hN hp hpq hdelta hmajor hu1 w1 hx
  obtain ⟨hK2x, hE2x, _⟩ := radial_ground_kernel_bounds hN hp hpq hdelta hmajor hu2 w2 hx
  obtain ⟨hK1e, hE1e, hD1⟩ := radial_ground_kernel_bounds hN hp hpq hdelta hmajor hu1 w1 heB
  obtain ⟨hK2e, hE2e, hD2⟩ := radial_ground_kernel_bounds hN hp hpq hdelta hmajor hu2 w2 heB
  have hEdx : |kernelDeviation N delta rho x| ≤ C * delta * B :=
    supported_density_deviation_bound hN hp hpq hdelta.le hmajor hB hLp hL1 hsupp hbound hx
  have hEde : |kernelDeviation N delta rho e| ≤ C * delta * B :=
    supported_density_deviation_bound hN hp hpq hdelta.le hmajor hB hLp hL1 hsupp hbound heB
  have hlinx : kernelDeviation N delta rho x =
      kernelDeviation N delta rho1 x - kernelDeviation N delta rho2 x :=
    kernelDeviation_sub hdata1.2.1 hdata2.2.1 hK1x hK2x
  have hline : kernelDeviation N delta rho e =
      kernelDeviation N delta rho1 e - kernelDeviation N delta rho2 e :=
    kernelDeviation_sub hdata1.2.1 hdata2.2.1 hK1e hK2e
  have hH : |H1 - H2| ≤ 2 * C * delta * B := by
    have hid : H1 - H2 = kernelDeviation N delta rho x - kernelDeviation N delta rho e := by
      rw [hlinx, hline]
      unfold H1 H2 D1 D2 kernelDeviation
      ring
    rw [hid]
    have ht := abs_sub_le (kernelDeviation N delta rho x) 0 (kernelDeviation N delta rho e)
    simp only [sub_zero, zero_sub, abs_neg] at ht
    exact ht.trans ((add_le_add hEdx hEde).trans_eq (by ring))
  have hH2 : |H2| ≤ 2 * E * delta := by
    have hid : H2 = kernelDeviation N delta rho2 x - kernelDeviation N delta rho2 e := by
      unfold H2 D2 kernelDeviation
      ring
    rw [hid]
    have ht := abs_sub_le (kernelDeviation N delta rho2 x) 0 (kernelDeviation N delta rho2 e)
    simp only [sub_zero, zero_sub, abs_neg] at ht
    have hx' : |kernelDeviation N delta rho2 x| ≤ E * delta := hE2x
    have he' : |kernelDeviation N delta rho2 e| ≤ E * delta := hE2e
    exact ht.trans ((add_le_add hx' he').trans_eq (by ring))
  have hD : |D1 - D2| ≤ A * B := by
    have hm := supported_density_mass_bound hB hL1 hsupp hbound
    have hid : D1 - D2 = kernelMass rho + kernelDeviation N delta rho e := by
      have hlin : bareKernelPotential N delta rho e = D1 - D2 :=
        bareKernelPotential_sub hK1e hK2e
      unfold kernelDeviation
      rw [hlin]
      ring
    rw [hid]
    calc
      _ ≤ |kernelMass rho| + |kernelDeviation N delta rho e| := abs_add_le _ _
      _ ≤ B * ballVolume N + C * delta * B := add_le_add hm hEde
      _ ≤ B * ballVolume N + C * deltaMajorant N p q * B := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmajor hC) hB)
      _ = A * B := by unfold A kernelMassDifferenceConstant C; ring
  have hcomp := normalized_ratio_comparison hfloor hD1 hD2
    (by positivity : 0 ≤ 2 * C * delta * B) (by positivity : 0 ≤ 2 * E * delta)
    (mul_nonneg hA hB) hH hH2 hD
  have hD1pos : 0 < D1 := hfloor.trans_le hD1
  have hD2pos : 0 < D2 := hfloor.trans_le hD2
  have hratio1 : bareKernelPotential N delta rho1 x / D1 = 1 + H1 / D1 := by
    unfold H1
    field_simp [hD1pos.ne']; ring
  have hratio2 : bareKernelPotential N delta rho2 x / D2 = 1 + H2 / D2 := by
    unfold H2
    field_simp [hD2pos.ne']; ring
  rw [hratio1, hratio2]
  exact hcomp.trans_eq (by unfold pairRatioConstant B C E A floor; ring)

set_option maxHeartbeats 800000 in
/-- Actual E4 contraction, with no selected-branch capture assumption. -/
theorem radial_ground_profiles_unique {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ pairThreshold N p q) {u1 u2 : Profile N}
    (hu1 : IsGroundState (nearNParameters N p q delta) u1)
    (hu2 : IsGroundState (nearNParameters N p q delta) u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    radialNormalizedProfile (nearNParameters N p q delta) w1 =ᵐ[lebesgue N]
      radialNormalizedProfile (nearNParameters N p q delta) w2 := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space N) (zero_le_one : (0 : ℝ) ≤ 1)
  let v1 : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w1
  let v2 : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w2
  let M := lpNorm (fun y => v1 y - v2 y) ∞ (lebesgue N)
  let L := jumpValue p q
  let F := boundaryNonlinearity p q L
  let c := inverseSlope p q
  let C := pairContractConstant N p q
  have hM : 0 ≤ M := lpNorm_nonneg
  have hL : 0 < L := jumpValue_pos hp hpq
  have hF : 0 < F := boundaryNonlinearity_pos hL
  have hc : 0 < c := inverseSlope_pos hp hpq
  have hC : 0 ≤ C := pairContractConstant_nonneg hN hp hpq
  have hcap : delta ≤ captureThreshold N p q := hsmall.trans (min_le_left _ _)
  have hsmall' : delta ≤ 1 / (2 * (C + 1)) := hsmall.trans (min_le_right _ _)
  have hfactor : C * delta ≤ 1 / 2 := by
    have hs := (le_div_iff₀ (by linarith : 0 < 2 * (C + 1))).mp hsmall'
    nlinarith
  have hdata := radial_ground_pair_density_data (N := N) (p := p) (q := q) (delta := delta)
    (u1 := u1) (u2 := u2) hN hp hpq hdelta hcap hu1 hu2 w1 w2
  have hdiff : MemLp (fun y => v1 y - v2 y) ∞ (lebesgue N) := hdata.1
  have hcap1 := radial_ground_profile_capture (N := N) (p := p) (q := q) (delta := delta) (u := u1)
    hN hp hpq hdelta hcap hu1 w1
  have hcap2 := radial_ground_profile_capture (N := N) (p := p) (q := q) (delta := delta) (u := u2)
    hN hp hpq hdelta hcap hu2 w2
  have hshape1 : BallProfile v1 :=
    radialNormalizedProfile_ballProfile (params := nearNParameters N p q delta) (u := u1) w1 hu1 hp
  have hshape2 : BallProfile v2 :=
    radialNormalizedProfile_ballProfile (params := nearNParameters N p q delta) (u := u2) w2 hu2 hp
  have heq1 := radial_ground_normalized_equation (N := N) (p := p) (q := q) (delta := delta) (u := u1)
    hp hu1 w1 he
  have heq2 := radial_ground_normalized_equation (N := N) (p := p) (q := q) (delta := delta) (u := u2)
    hp hu2 w2 he
  have hb : ∀ᵐ x ∂lebesgue N, ‖v1 x - v2 x‖ ≤ C * delta * M := by
    filter_upwards [hcap1, hcap2, hshape1, hshape2, heq1, heq2] with x hc1 hc2 hs1 hs2 he1 he2
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ unitBall N
    · have hi1 : L * v1 x ∈ Icc L (2 * L) := by
        have hi : v1 x ∈ Icc (1 : ℝ) 2 := hc1 hx
        constructor
        · exact (show L = L * 1 by ring).le.trans (mul_le_mul_of_nonneg_left hi.1 hL.le)
        · exact (mul_le_mul_of_nonneg_left hi.2 hL.le).trans_eq (by ring)
      have hi2 : L * v2 x ∈ Icc L (2 * L) := by
        have hi : v2 x ∈ Icc (1 : ℝ) 2 := hc2 hx
        constructor
        · exact (show L = L * 1 by ring).le.trans (mul_le_mul_of_nonneg_left hi.1 hL.le)
        · exact (mul_le_mul_of_nonneg_left hi.2 hL.le).trans_eq (by ring)
      have hinv := inverseSlope_mul_abs_sub_le hp hpq hi1 hi2
      have hpair := radial_ground_pair_kernel_ratio_bound (N := N) (p := p) (q := q) (delta := delta)
        (u1 := u1) (u2 := u2) hN hp hpq hdelta hcap hu1 hu2 w1 w2 he
        (Metric.ball_subset_closedBall hx)
      have he1' : boundaryNonlinearity p q (L * v1 x) / F =
          bareKernelPotential N delta (absPow p v1) x / bareKernelPotential N delta (absPow p v1) e := he1 hx
      have he2' : boundaryNonlinearity p q (L * v2 x) / F =
          bareKernelPotential N delta (absPow p v2) x / bareKernelPotential N delta (absPow p v2) e := he2 hx
      have hpair' : |boundaryNonlinearity p q (L * v1 x) / F -
          boundaryNonlinearity p q (L * v2 x) / F| ≤
          pairRatioConstant N p q * powerLipschitzConstant p * delta * M := by
        exact (congrArg (fun a : ℝ => |a - boundaryNonlinearity p q (L * v2 x) / F|) he1').le.trans
          ((congrArg (fun a : ℝ => |bareKernelPotential N delta (absPow p v1) x /
            bareKernelPotential N delta (absPow p v1) e - a|) he2').le.trans hpair)
      rw [← sub_div, abs_div, abs_of_pos hF] at hpair'
      have hscaled := (div_le_iff₀ hF).mp hpair'
      have hid : |L * v1 x - L * v2 x| = L * |v1 x - v2 x| := by
        rw [← mul_sub, abs_mul, abs_of_pos hL]
      rw [hid] at hinv
      have hfinal : |v1 x - v2 x| ≤
          F * (pairRatioConstant N p q * powerLipschitzConstant p * delta * M) / (L * c) :=
        (le_div_iff₀ (mul_pos hL hc)).mpr (by nlinarith only [hinv, hscaled])
      exact hfinal.trans_eq (by unfold C pairContractConstant F L c; ring)
    · rw [hs1.2 hx, hs2.2 hx, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hC hdelta.le) hM
  have hen : eLpNorm (fun x => v1 x - v2 x) ∞ (lebesgue N) ≤ ENNReal.ofReal (C * delta * M) := by
    rw [eLpNorm_exponent_top hdiff.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hen
  rw [toReal_eLpNorm,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC hdelta.le) hM)] at hreal
  have hzero : M = 0 := by
    have hm := mul_le_mul_of_nonneg_right hfactor hM
    nlinarith
  have hae := (lpNorm_eq_zero hdiff (by simp)).mp hzero
  change v1 =ᵐ[lebesgue N] v2
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

end TfcTf000.Endpoint
