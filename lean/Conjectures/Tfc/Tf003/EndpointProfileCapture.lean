import Conjectures.Tfc.Tf003.EndpointUniform

-- Adapted from the original TFC 4.32.1 reference, published in the Goldbach Proofs
-- Apache-2.0 repository (commit 243c7a8980cd5688cb28803d8a461ec88d290945).
-- This port updates the package namespace and checker to 4.36.0.

/-!
# Actual uniform O(delta) profile error before pair comparison

F028, existing E3e and scalar input to E4. Every profile is an actual original
weak centered radial ground state. The uniform capture and inverse derivative
bound are already derived consumers; neither is postulated here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Endpoint
open RadialBoundary BoundaryScalar

def profileErrorConstant (N : ℕ) (p q : ℝ) : ℝ :=
  boundaryNonlinearity p q (jumpValue p q) * kernelRatioConstant N p q /
    (jumpValue p q * inverseSlope p q)

def powerLipschitzConstant (p : ℝ) : ℝ := p * (2 : ℝ) ^ (p - 1)

theorem profileErrorConstant_nonneg {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 ≤ profileErrorConstant N p q :=
  div_nonneg (mul_nonneg (boundaryNonlinearity_pos (jumpValue_pos hp hpq)).le
    (kernelRatioConstant_nonneg hN hp hpq))
    (mul_pos (jumpValue_pos hp hpq) (inverseSlope_pos hp hpq)).le

theorem powerLipschitzConstant_pos {p : ℝ} (hp : 2 < p) :
    0 < powerLipschitzConstant p :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _)

theorem captured_power_lipschitz {p s t : ℝ} (hp : 2 < p)
    (hs : s ∈ Icc (1 : ℝ) 2) (ht : t ∈ Icc (1 : ℝ) 2) :
    |s ^ p - t ^ p| ≤ powerLipschitzConstant p * |s - t| := by
  have hp0 : 0 < p := by linarith
  have hd (a : ℝ) (ha : a ∈ Icc (1 : ℝ) 2) :
      HasDerivAt (fun a : ℝ => a ^ p) (p * a ^ (p - 1)) a :=
    Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le ha.1).ne')
  have hb (a : ℝ) (ha : a ∈ Icc (1 : ℝ) 2) :
      ‖deriv (fun a : ℝ => a ^ p) a‖ ≤ powerLipschitzConstant p := by
    rw [(hd a ha).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (zero_le_one.trans ha.1) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans ha.1) ha.2 (by linarith)) hp0.le
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun a ha => (hd a ha).differentiableAt) hb (convex_Icc (1 : ℝ) 2) ht hs
  simpa only [Real.norm_eq_abs] using h

theorem captured_profile_memLp_top {N : ℕ} {v : Profile N}
    (hv : MemLp v 2 (lebesgue N)) (hs : BallProfile v)
    (hc : ∀ᵐ x ∂lebesgue N, x ∈ unitBall N → v x ∈ Icc (1 : ℝ) 2) :
    MemLp v ∞ (lebesgue N) := by
  apply memLp_top_of_bound hv.aestronglyMeasurable 2
  filter_upwards [hs, hc] with x hx hcap
  rw [Real.norm_eq_abs]
  by_cases hB : x ∈ unitBall N
  · rw [abs_of_nonneg (zero_le_one.trans (hcap hB).1)]
    exact (hcap hB).2
  · rw [hx.2 hB, abs_zero]
    norm_num

set_option maxHeartbeats 800000 in
/-- The source's global essential O(delta) error is a proved AE conclusion. -/
theorem radial_ground_profile_uniform_error {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ captureThreshold N p q) {u : Profile N}
    (hu : IsGroundState (nearNParameters N p q delta) u) (w : WeakRadialWitness u) :
    ∀ᵐ x ∂lebesgue N,
      |radialNormalizedProfile (nearNParameters N p q delta) w x - ballIndicator N x| ≤
        profileErrorConstant N p q * delta := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space N) (zero_le_one : (0 : ℝ) ≤ 1)
  let L := jumpValue p q
  let v : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w
  let F := boundaryNonlinearity p q L
  have hL : 0 < L := jumpValue_pos hp hpq
  have hF : 0 < F := boundaryNonlinearity_pos hL
  have hc : 0 < inverseSlope p q := inverseSlope_pos hp hpq
  have hmajor : delta ≤ deltaMajorant N p q := hsmall.trans (min_le_left _ _)
  have hcap := radial_ground_profile_capture (N := N) (p := p) (q := q) (delta := delta) (u := u)
    hN hp hpq hdelta hsmall hu w
  have hshape : BallProfile v :=
    radialNormalizedProfile_ballProfile (params := nearNParameters N p q delta) (u := u) w hu hp
  have heq := radial_ground_normalized_equation (N := N) (p := p) (q := q) (delta := delta) (u := u)
    hp hu w he
  change ∀ᵐ x ∂lebesgue N,
    |v x - ballIndicator N x| ≤ profileErrorConstant N p q * delta
  filter_upwards [hcap, hshape, heq] with x hx hs heqx
  by_cases hB : x ∈ unitBall N
  · have hinterval : L * v x ∈ Icc L (2 * L) := by
      have hi : v x ∈ Icc (1 : ℝ) 2 := hx hB
      constructor
      · exact (show L = L * 1 by ring).le.trans (mul_le_mul_of_nonneg_left hi.1 hL.le)
      · exact (mul_le_mul_of_nonneg_left hi.2 hL.le).trans_eq (by ring)
    have hiL : L ∈ Icc L (2 * L) := ⟨le_rfl, by linarith⟩
    have hinv := inverseSlope_mul_abs_sub_le hp hpq hinterval hiL
    have hratio := radial_ground_kernel_ratio_bound (N := N) (p := p) (q := q) (delta := delta) (u := u)
      hN hp hpq hdelta hmajor hu w he
      (Metric.ball_subset_closedBall hB)
    have heqx' : boundaryNonlinearity p q (L * v x) / F =
        bareKernelPotential N delta (absPow p v) x /
          bareKernelPotential N delta (absPow p v) e := heqx hB
    have hratio' : |boundaryNonlinearity p q (L * v x) / F - 1| ≤
        kernelRatioConstant N p q * delta :=
      (congrArg (fun a : ℝ => |a - 1|) heqx').le.trans hratio
    have hid : boundaryNonlinearity p q (L * v x) / F - 1 =
        (boundaryNonlinearity p q (L * v x) - F) / F := by field_simp [hF.ne']
    rw [hid, abs_div, abs_of_pos hF] at hratio'
    have hscaled := (div_le_iff₀ hF).mp hratio'
    have harg : |L * v x - L| = L * |v x - 1| := by
      rw [show L * v x - L = L * (v x - 1) by ring, abs_mul, abs_of_pos hL]
    rw [harg] at hinv
    rw [ballIndicator, indicator_of_mem hB]
    have hfinal : (L * inverseSlope p q) * |v x - 1| ≤
        F * kernelRatioConstant N p q * delta := by nlinarith [hinv, hscaled]
    have hbound : |v x - 1| ≤
        (F * kernelRatioConstant N p q * delta) / (L * inverseSlope p q) :=
      (le_div_iff₀ (mul_pos hL hc)).mpr (by nlinarith only [hfinal])
    exact hbound.trans_eq (by unfold profileErrorConstant; ring)
  · rw [ballIndicator, indicator_of_notMem hB, hs.2 hB, sub_zero, abs_zero]
    exact mul_nonneg (profileErrorConstant_nonneg hN hp hpq) hdelta.le

set_option maxHeartbeats 800000 in
theorem radial_ground_profile_top_data {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ captureThreshold N p q) {u : Profile N}
    (hu : IsGroundState (nearNParameters N p q delta) u) (w : WeakRadialWitness u) :
    MemLp (radialNormalizedProfile (nearNParameters N p q delta) w) ∞ (lebesgue N) ∧
      MemLp (fun x => radialNormalizedProfile (nearNParameters N p q delta) w x - ballIndicator N x)
        ∞ (lebesgue N) ∧
      lpNorm (fun x => radialNormalizedProfile (nearNParameters N p q delta) w x - ballIndicator N x)
        ∞ (lebesgue N) ≤ profileErrorConstant N p q * delta := by
  let v : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w
  change MemLp v ∞ (lebesgue N) ∧
    MemLp (fun x => v x - ballIndicator N x) ∞ (lebesgue N) ∧
    lpNorm (fun x => v x - ballIndicator N x) ∞ (lebesgue N) ≤
      profileErrorConstant N p q * delta
  have hv : AdmissibleFunction (nearNParameters N p q delta) v :=
    radialNormalizedProfile_admissible (params := nearNParameters N p q delta) (u := u) w hu hp
  have hcap := radial_ground_profile_capture (N := N) (p := p) (q := q) (delta := delta) (u := u)
    hN hp hpq hdelta hsmall hu w
  have hshape : BallProfile v :=
    radialNormalizedProfile_ballProfile (params := nearNParameters N p q delta) (u := u) w hu hp
  have htop : MemLp v ∞ (lebesgue N) := captured_profile_memLp_top hv.1 hshape hcap
  have hdiff : MemLp (fun x => v x - ballIndicator N x) ∞ (lebesgue N) := by
    simpa only [Pi.sub_def] using htop.sub (ballIndicator_memLp N ∞)
  have hbound : ∀ᵐ x ∂lebesgue N, |v x - ballIndicator N x| ≤
      profileErrorConstant N p q * delta :=
    radial_ground_profile_uniform_error (N := N) (p := p) (q := q) (delta := delta) (u := u)
      hN hp hpq hdelta hsmall hu w
  have hen : eLpNorm (fun x => v x - ballIndicator N x) ∞ (lebesgue N) ≤
      ENNReal.ofReal (profileErrorConstant N p q * delta) := by
    rw [eLpNorm_exponent_top hdiff.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    simpa only [Real.norm_eq_abs] using hbound
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hen
  rw [toReal_eLpNorm,
    ENNReal.toReal_ofReal (mul_nonneg (profileErrorConstant_nonneg hN hp hpq) hdelta.le)] at hreal
  exact ⟨htop, hdiff, hreal⟩

/-- Every actual family, rather than a selected branch, converges in L-infinity.
The smaller source neighborhood is derived from delta -> 0. -/
theorem all_radial_ground_profile_top_tendsto_zero {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p) (hpq : p < q)
    (delta : ι → ℝ) (u : ι → Profile N) (w : ∀ i, WeakRadialWitness (u i))
    (hdelta : Tendsto delta l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < delta i)
    (hu : ∀ᶠ i in l, IsGroundState (nearNParameters N p q (delta i)) (u i)) :
    Tendsto (fun i => lpNorm (fun x =>
      radialNormalizedProfile (nearNParameters N p q (delta i)) (w i) x - ballIndicator N x)
      ∞ (lebesgue N)) l (𝓝 0) := by
  have hsmall : ∀ᶠ i in l, delta i ≤ captureThreshold N p q :=
    (hdelta.eventually (eventually_lt_nhds (captureThreshold_pos hN hp hpq))).mono fun _ h => h.le
  have hb : ∀ᶠ i in l, lpNorm (fun x =>
      radialNormalizedProfile (nearNParameters N p q (delta i)) (w i) x - ballIndicator N x)
      ∞ (lebesgue N) ≤ profileErrorConstant N p q * delta i := by
    filter_upwards [hpos, hsmall, hu] with i hi hsi hui
    exact (radial_ground_profile_top_data hN hp hpq hi hsi hui (w i)).2.2
  exact squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) hb
    (by simpa only [mul_zero] using hdelta.const_mul (profileErrorConstant N p q))

end TfcTf000.Endpoint
