import Conjectures.Tfc.Tf003.EndpointPairComparison
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

-- Adapted from the original TFC 4.32.1 reference, published in the Goldbach Proofs
-- Apache-2.0 repository (commit 243c7a8980cd5688cb28803d8a461ec88d290945).
-- This port updates the package namespace and checker to 4.36.0.

/-!
# Original Gamma coefficient and actual whole-family radius limits

F028, source E5b. Kernel mass convergence follows from the proved uniform
profile error. The literal Gamma normalization is kept throughout. The last
limit is for every actual centered weak radial family, with no selected
branch, assumed profile convergence or assumed radius asymptotic.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Endpoint
open RadialBoundary BoundaryScalar

def boundaryMassErrorConstant (N : ℕ) (p q : ℝ) : ℝ :=
  kernelErrorConstant N p q + powerLipschitzConstant p * profileErrorConstant N p q * ballVolume N

def rieszResidue (N : ℕ) : ℝ :=
  2 / (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ (N : ℝ) * Real.Gamma ((N : ℝ) / 2))

theorem boundaryMassErrorConstant_nonneg {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 ≤ boundaryMassErrorConstant N p q := by
  exact add_nonneg (kernelErrorConstant_nonneg hN hp hpq)
    (mul_nonneg (mul_nonneg (powerLipschitzConstant_pos hp).le
      (profileErrorConstant_nonneg hN hp hpq)) (ballVolume_pos N).le)

theorem rieszResidue_pos {N : ℕ} (hN : 1 ≤ N) : 0 < rieszResidue N := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos two_pos (mul_pos
    (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos two_pos _))
    (Real.Gamma_pos_of_pos (div_pos hNr two_pos)))

/-- Literal Gamma recurrence before its limit, valid without an asymptotic oracle. -/
theorem delta_mul_rieszConstant {N : ℕ} {delta : ℝ} (hdelta : delta ≠ 0) :
    delta * rieszConstant N ((N : ℝ) - delta) =
      2 * Real.Gamma (delta / 2 + 1) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ ((N : ℝ) - delta) *
          Real.Gamma (((N : ℝ) - delta) / 2)) := by
  unfold rieszConstant
  rw [show ((N : ℝ) - ((N : ℝ) - delta)) / 2 = delta / 2 by ring,
    Real.Gamma_add_one (div_ne_zero hdelta two_ne_zero)]
  ring

private theorem gamma_continuousAt_of_pos {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma fun m => by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    intro heq
    linarith).continuousAt

/-- The actual source normalization A_(N-delta) has residue c_N>0. -/
theorem delta_mul_rieszConstant_tendsto {ι : Type*} {l : Filter ι} {N : ℕ}
    (hN : 1 ≤ N) {delta : ι → ℝ} (hdelta : Tendsto delta l (𝓝 0))
    (hne : ∀ᶠ i in l, delta i ≠ 0) :
    Tendsto (fun i => delta i * rieszConstant N ((N : ℝ) - delta i)) l (𝓝 (rieszResidue N)) := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg : Tendsto (fun i => delta i / 2 + 1) l (𝓝 1) := by
    simpa only [zero_div, zero_add] using (hdelta.div_const 2).add_const 1
  have hgamma : Tendsto (fun i => Real.Gamma (delta i / 2 + 1)) l (𝓝 1) := by
    simpa only [Real.Gamma_one, Function.comp_def] using
      (gamma_continuousAt_of_pos zero_lt_one).tendsto.comp harg
  have halpha : Tendsto (fun i => (N : ℝ) - delta i) l (𝓝 (N : ℝ)) := by
    simpa only [sub_zero] using hdelta.const_sub (N : ℝ)
  have hpow : Tendsto (fun i => (2 : ℝ) ^ ((N : ℝ) - delta i)) l (𝓝 ((2 : ℝ) ^ (N : ℝ))) :=
    tendsto_const_nhds.rpow halpha (Or.inl two_ne_zero)
  have hgammaN : Tendsto (fun i => Real.Gamma (((N : ℝ) - delta i) / 2)) l
      (𝓝 (Real.Gamma ((N : ℝ) / 2))) :=
    (gamma_continuousAt_of_pos (div_pos hNr two_pos)).tendsto.comp (halpha.div_const 2)
  have hden := (hpow.const_mul (Real.pi ^ ((N : ℝ) / 2))).mul hgammaN
  have hdenpos : 0 < Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ (N : ℝ) *
      Real.Gamma ((N : ℝ) / 2) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos two_pos _))
      (Real.Gamma_pos_of_pos (div_pos hNr two_pos))
  have hlim := (hgamma.const_mul 2).div hden hdenpos.ne'
  have hlim' : Tendsto (fun i => 2 * Real.Gamma (delta i / 2 + 1) /
      (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ ((N : ℝ) - delta i) *
        Real.Gamma (((N : ℝ) - delta i) / 2))) l (𝓝 (rieszResidue N)) := by
    simpa only [Pi.div_def, mul_one, rieszResidue] using hlim
  exact hlim'.congr' (hne.mono fun i hi => (delta_mul_rieszConstant hi).symm)

theorem rieszConstant_inv_tendsto_zero {ι : Type*} {l : Filter ι} {N : ℕ}
    (hN : 1 ≤ N) {delta : ι → ℝ} (hdelta : Tendsto delta l (𝓝 0))
    (hne : ∀ᶠ i in l, delta i ≠ 0) :
    Tendsto (fun i => (rieszConstant N ((N : ℝ) - delta i))⁻¹) l (𝓝 0) := by
  have h := hdelta.div (delta_mul_rieszConstant_tendsto hN hdelta hne) (rieszResidue_pos hN).ne'
  have h' : Tendsto (fun i => delta i / (delta i * rieszConstant N ((N : ℝ) - delta i))) l (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using h
  exact h'.congr' (hne.mono fun i hi => by
    calc
      delta i / (delta i * rieszConstant N ((N : ℝ) - delta i)) =
          delta i * ((delta i)⁻¹ * (rieszConstant N ((N : ℝ) - delta i))⁻¹) := by
        rw [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hi, one_mul])

set_option maxHeartbeats 800000 in
theorem radial_ground_density_indicator_bound {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ captureThreshold N p q) {u : Profile N}
    (hu : IsGroundState (nearNParameters N p q delta) u) (w : WeakRadialWitness u) :
    let v := radialNormalizedProfile (nearNParameters N p q delta) w
    ∀ᵐ y ∂lebesgue N, ‖absPow p v y - ballIndicator N y‖ ≤
      powerLipschitzConstant p * profileErrorConstant N p q * delta := by
  let v : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w
  change ∀ᵐ y ∂lebesgue N, ‖absPow p v y - ballIndicator N y‖ ≤
    powerLipschitzConstant p * profileErrorConstant N p q * delta
  have hshape : BallProfile v :=
    radialNormalizedProfile_ballProfile (params := nearNParameters N p q delta) (u := u) w hu hp
  have hcap : ∀ᵐ y ∂lebesgue N, y ∈ unitBall N → v y ∈ Icc (1 : ℝ) 2 :=
    radial_ground_profile_capture (N := N) (p := p) (q := q) (delta := delta) (u := u)
      hN hp hpq hdelta hsmall hu w
  have herr : ∀ᵐ y ∂lebesgue N, |v y - ballIndicator N y| ≤
      profileErrorConstant N p q * delta :=
    radial_ground_profile_uniform_error (N := N) (p := p) (q := q) (delta := delta) (u := u)
      hN hp hpq hdelta hsmall hu w
  filter_upwards [hshape, hcap, herr] with y hs hc he
  by_cases hy : y ∈ unitBall N
  · have hi : v y ∈ Icc (1 : ℝ) 2 := hc hy
    have herror : |v y - 1| ≤ profileErrorConstant N p q * delta := by
      simpa only [ballIndicator, indicator_of_mem hy] using he
    change ‖|v y| ^ p - ballIndicator N y‖ ≤ _
    rw [ballIndicator, indicator_of_mem hy, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans hi.1), ← Real.one_rpow p]
    exact (captured_power_lipschitz hp hi ⟨le_rfl, by norm_num⟩).trans
      ((mul_le_mul_of_nonneg_left herror (powerLipschitzConstant_pos hp).le).trans_eq (by ring))
  · change ‖|v y| ^ p - ballIndicator N y‖ ≤ _
    rw [hs.2 hy, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), ballIndicator,
      indicator_of_notMem hy, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (powerLipschitzConstant_pos hp).le
      (profileErrorConstant_nonneg hN hp hpq)) hdelta.le

theorem radial_ground_kernel_mass_error {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ captureThreshold N p q) {u : Profile N}
    (hu : IsGroundState (nearNParameters N p q delta) u) (w : WeakRadialWitness u)
    {x : Space N} (hx : x ∈ Metric.closedBall (0 : Space N) 1) :
    |bareKernelPotential N delta
        (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) x - ballVolume N| ≤
      boundaryMassErrorConstant N p q * delta := by
  let v : Profile N := radialNormalizedProfile (nearNParameters N p q delta) w
  let rho : Profile N := absPow p v
  let rhoDiff : Profile N := fun y => rho y - ballIndicator N y
  have hmajor : delta ≤ deltaMajorant N p q := hsmall.trans (min_le_left _ _)
  have hdata := radial_ground_density_data (N := N) (p := p) (q := q) (delta := delta) (u := u)
    hN hp hpq hdelta hmajor hu w
  have hrhoL1 : Integrable rho (lebesgue N) := hdata.2.1
  have hL1 : Integrable rhoDiff (lebesgue N) := by
    simpa only [Pi.sub_def] using hrhoL1.sub (ballIndicator_integrable N)
  have hsupp : ∀ᵐ y ∂lebesgue N, y ∉ unitBall N → rhoDiff y = 0 := by
    filter_upwards [hdata.2.2.1] with y hy hB
    change rho y - ballIndicator N y = 0
    have hy' : rho y = 0 := hy hB
    rw [hy', ballIndicator, indicator_of_notMem hB, sub_self]
  have hbound : ∀ᵐ y ∂lebesgue N, ‖rhoDiff y‖ ≤
      powerLipschitzConstant p * profileErrorConstant N p q * delta :=
    radial_ground_density_indicator_bound (N := N) (p := p) (q := q) (delta := delta) (u := u)
      hN hp hpq hdelta hsmall hu w
  have hm := supported_density_mass_bound
    (mul_nonneg (mul_nonneg (powerLipschitzConstant_pos hp).le
      (profileErrorConstant_nonneg hN hp hpq)) hdelta.le) hL1 hsupp hbound
  have hmass : kernelMass rhoDiff = kernelMass rho - ballVolume N := by
    change (∫ y, rho y - ballIndicator N y ∂lebesgue N) =
      (∫ y, rho y ∂lebesgue N) - ballVolume N
    rw [integral_sub hrhoL1 (ballIndicator_integrable N), ballIndicator_integral]
  rw [hmass] at hm
  have hK : |kernelDeviation N delta rho x| ≤ kernelErrorConstant N p q * delta :=
    (radial_ground_kernel_bounds hN hp hpq hdelta hmajor hu w hx).2.1
  have hid : bareKernelPotential N delta rho x - ballVolume N =
      kernelDeviation N delta rho x + (kernelMass rho - ballVolume N) := by
    unfold kernelDeviation
    ring
  change |bareKernelPotential N delta rho x - ballVolume N| ≤ _
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add hK hm).trans_eq
    (by unfold boundaryMassErrorConstant; ring))

/-- Every actual ground-state family has the literal boundary kernel limit. -/
theorem all_radial_ground_boundary_kernel_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p) (hpq : p < q)
    (delta : ι → ℝ) (u : ι → Profile N) (w : ∀ i, WeakRadialWitness (u i))
    (hdelta : Tendsto delta l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < delta i)
    (hu : ∀ᶠ i in l, IsGroundState (nearNParameters N p q (delta i)) (u i))
    {e : Space N} (he : ‖e‖ = 1) :
    Tendsto (fun i => bareKernelPotential N (delta i)
      (absPow p (radialNormalizedProfile (nearNParameters N p q (delta i)) (w i))) e)
      l (𝓝 (ballVolume N)) := by
  have hsmall : ∀ᶠ i in l, delta i ≤ captureThreshold N p q :=
    (hdelta.eventually (eventually_lt_nhds (captureThreshold_pos hN hp hpq))).mono fun _ h => h.le
  have heB : e ∈ Metric.closedBall (0 : Space N) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, he] using (le_refl (1 : ℝ))
  have hb : ∀ᶠ i in l, ‖bareKernelPotential N (delta i)
      (absPow p (radialNormalizedProfile (nearNParameters N p q (delta i)) (w i))) e - ballVolume N‖ ≤
        boundaryMassErrorConstant N p q * delta i := by
    filter_upwards [hpos, hsmall, hu] with i hi hs hui
    simpa only [Real.norm_eq_abs] using radial_ground_kernel_mass_error hN hp hpq hi hs hui (w i) heB
  have hzero := squeeze_zero_norm' hb
    (by simpa only [mul_zero] using hdelta.const_mul (boundaryMassErrorConstant N p q))
  have hsum := hzero.add_const (ballVolume N)
  simpa only [sub_add_cancel, zero_add] using hsum

theorem radial_ground_riesz_radius_power {N : ℕ} {p q delta : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (nearNParameters N p q delta) u)
    (w : WeakRadialWitness u) {e : Space N} (he : ‖e‖ = 1) :
    rieszConstant N ((N : ℝ) - delta) * w.supportRadius ^ ((N : ℝ) - delta) =
      boundaryNonlinearity p q (jumpValue p q) /
        ((jumpValue p q) ^ p * bareKernelPotential N delta
          (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) e) := by
  have hL := jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hK := radial_ground_boundary_kernel_pos hp hu w he
  apply (eq_div_iff (mul_pos (Real.rpow_pos_of_pos hL p) hK).ne').mpr
  have hb := radial_ground_boundary_scale hp hu w he
  calc
    rieszConstant N ((N : ℝ) - delta) * w.supportRadius ^ ((N : ℝ) - delta) *
        ((jumpValue p q) ^ p * bareKernelPotential N delta
          (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) e) =
      rieszConstant N ((N : ℝ) - delta) * (jumpValue p q) ^ p *
        w.supportRadius ^ ((N : ℝ) - delta) * bareKernelPotential N delta
          (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) e := by ring
    _ = _ := hb.symm

theorem all_radial_ground_riesz_radius_power_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p) (hpq : p < q)
    (delta : ι → ℝ) (u : ι → Profile N) (w : ∀ i, WeakRadialWitness (u i))
    (hdelta : Tendsto delta l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < delta i)
    (hu : ∀ᶠ i in l, IsGroundState (nearNParameters N p q (delta i)) (u i)) :
    Tendsto (fun i => rieszConstant N ((N : ℝ) - delta i) *
      (w i).supportRadius ^ ((N : ℝ) - delta i)) l
      (𝓝 (boundaryNonlinearity p q (jumpValue p q) / ((jumpValue p q) ^ p * ballVolume N))) := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space N) (zero_le_one : (0 : ℝ) ≤ 1)
  have hK := all_radial_ground_boundary_kernel_tendsto hN hp hpq delta u w hdelta hpos hu he
  have hden : (jumpValue p q) ^ p * ballVolume N ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos (jumpValue_pos hp hpq) p) (ballVolume_pos N)).ne'
  have hlim : Tendsto (fun i => boundaryNonlinearity p q (jumpValue p q) /
      ((jumpValue p q) ^ p * bareKernelPotential N (delta i)
        (absPow p (radialNormalizedProfile (nearNParameters N p q (delta i)) (w i))) e)) l
      (𝓝 (boundaryNonlinearity p q (jumpValue p q) / ((jumpValue p q) ^ p * ballVolume N))) :=
    tendsto_const_nhds.div (hK.const_mul ((jumpValue p q) ^ p)) hden
  exact hlim.congr' (hu.mono fun i hui => (radial_ground_riesz_radius_power hp hui (w i) he).symm)

theorem all_radial_ground_supportRadius_tendsto_zero {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p) (hpq : p < q)
    (delta : ι → ℝ) (u : ι → Profile N) (w : ∀ i, WeakRadialWitness (u i))
    (hdelta : Tendsto delta l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < delta i)
    (hu : ∀ᶠ i in l, IsGroundState (nearNParameters N p q (delta i)) (u i)) :
    Tendsto (fun i => (w i).supportRadius) l (𝓝 0) := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA := rieszConstant_inv_tendsto_zero hN hdelta (hpos.mono fun _ hi => hi.ne')
  have hAR := all_radial_ground_riesz_radius_power_tendsto hN hp hpq delta u w hdelta hpos hu
  have hpowers : Tendsto (fun i => (w i).supportRadius ^ ((N : ℝ) - delta i)) l (𝓝 0) := by
    have hprod := hA.mul hAR
    have hprod' : Tendsto (fun i => (rieszConstant N ((N : ℝ) - delta i))⁻¹ *
        (rieszConstant N ((N : ℝ) - delta i) * (w i).supportRadius ^ ((N : ℝ) - delta i))) l (𝓝 0) := by
      simpa only [zero_mul] using hprod
    exact hprod'.congr' (hu.mono fun i hui => by
      have hcoeff : 0 < rieszConstant N ((N : ℝ) - delta i) :=
        rieszConstant_pos hui.isAdmissible.alpha_pos hui.isAdmissible.alpha_lt_N
      rw [inv_mul_cancel_left₀ hcoeff.ne'])
  have halpha : Tendsto (fun i => (N : ℝ) - delta i) l (𝓝 (N : ℝ)) := by
    simpa only [sub_zero] using hdelta.const_sub (N : ℝ)
  have hinv := halpha.inv₀ hNr.ne'
  have hroot := hpowers.rpow hinv (Or.inr (inv_pos.mpr hNr))
  have hroot' : Tendsto (fun i => ((w i).supportRadius ^ ((N : ℝ) - delta i)) ^
      (((N : ℝ) - delta i)⁻¹)) l (𝓝 0) := by
    simpa only [Real.zero_rpow (inv_pos.mpr hNr).ne'] using hroot
  exact hroot'.congr' (hu.mono fun i hui => by
    have hR : 0 < (w i).supportRadius :=
      (w i).supportRadius_pos (params := nearNParameters N p q (delta i))
        hui.isAdmissible hui.isSolution hp
    have ha : (N : ℝ) - delta i ≠ 0 := hui.isAdmissible.alpha_pos.ne'
    calc
      ((w i).supportRadius ^ ((N : ℝ) - delta i)) ^ (((N : ℝ) - delta i)⁻¹) =
          (w i).supportRadius ^ (((N : ℝ) - delta i) * (((N : ℝ) - delta i)⁻¹)) :=
        (Real.rpow_mul (x := (w i).supportRadius) hR.le
          ((N : ℝ) - delta i) (((N : ℝ) - delta i)⁻¹)).symm
      _ = (w i).supportRadius := by rw [mul_inv_cancel₀ ha, Real.rpow_one])

end TfcTf000.Endpoint
