import Conjectures.Tfc.Tf004.EndpointProfile
import Mathlib.Analysis.Calculus.Deriv.MeanValue

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual alpha-to-N normalized equation and scalar inverse branch

F028, existing source E2. Every physical consumer uses the original ground
state, its actual weak radial support radius, and the jump value proved by
J-STRICT. The literal original Gamma-Riesz coefficient is retained.
The separate endpoint kernel modules own uniform kernel error estimates.
No uniform profile bound, pair contraction, symmetry or uniqueness is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Endpoint

open RadialBoundary BoundaryScalar

def bareKernelPotential (N : ℕ) (delta : ℝ) (rho : Profile N) (x : Space N) : ℝ :=
  ∫ y, ‖x - y‖ ^ (-delta) * rho y ∂lebesgue N

def kernelMass {N : ℕ} (rho : Profile N) : ℝ := ∫ y, rho y ∂lebesgue N

def kernelDeviation (N : ℕ) (delta : ℝ) (rho : Profile N) (x : Space N) : ℝ :=
  bareKernelPotential N delta rho x - kernelMass rho

theorem normalizedProfile_reconstruct {N : ℕ} (u : Profile N) {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L) :
    u = fun y => L * dilate R (normalizedProfile R L u) y := by
  funext y
  simp only [dilate, normalizedProfile, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  field_simp [hL.ne']

theorem potential_const_mul (params : Parameters) (u : Profile params.N)
    {L : ℝ} (hL : 0 < L) (x : Space params.N) :
    potential params (fun y => L * u y) x = L ^ params.p * potential params u x := by
  unfold potential
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [absPow, abs_mul, abs_of_pos hL, Real.mul_rpow hL.le (abs_nonneg (u y))]
  ring

/-- Physical pointwise scaling, with the actual original exponent alpha. -/
theorem potential_normalizedProfile_smul (params : Parameters) (u : Profile params.N)
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (x : Space params.N) :
    potential params u (R • x) = L ^ params.p * R ^ params.alpha *
      potential params (normalizedProfile R L u) x := by
  calc
    potential params u (R • x) =
        potential params (fun y => L * dilate R (normalizedProfile R L u) y) (R • x) := by
      conv_lhs => rw [normalizedProfile_reconstruct u hR hL]
    _ = L ^ params.p * potential params (dilate R (normalizedProfile R L u)) (R • x) :=
      potential_const_mul params _ hL _
    _ = L ^ params.p * R ^ params.alpha * potential params (normalizedProfile R L u) x := by
      rw [potential_dilate_smul params _ hR]
      ring

/-- Only the actual null singular point is removed in this Gamma factorization. -/
theorem potential_eq_Gamma_bareKernel {N : ℕ} (hN : 1 ≤ N) (p q delta : ℝ)
    (v : Profile N) (x : Space N) :
    potential (nearNParameters N p q delta) v x =
      rieszConstant N ((N : ℝ) - delta) * bareKernelPotential N delta (absPow p v) x := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne x
  change (∫ y : Space N, rieszKernel N ((N : ℝ) - delta) (x - y) * absPow p v y
    ∂lebesgue N) = rieszConstant N ((N : ℝ) - delta) *
      ∫ y : Space N, ‖x - y‖ ^ (-delta) * absPow p v y ∂lebesgue N
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hne] with y hy
  have hxy : x - y ≠ 0 := fun h => hy (sub_eq_zero.mp h).symm
  change rieszKernel N ((N : ℝ) - delta) (x - y) * absPow p v y = _
  rw [rieszKernel_eq_of_ne_zero N ((N : ℝ) - delta) hxy]
  rw [show (N : ℝ) - delta - (N : ℝ) = -delta by ring]
  ring

theorem boundaryNonlinearity_pos {p q s : ℝ} (hs : 0 < s) :
    0 < boundaryNonlinearity p q s := by
  exact add_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hs _)

/-- E2a with the exact true support normalization. -/
theorem radial_ground_potential_scale {N : ℕ} {p q delta : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (nearNParameters N p q delta) u)
    (w : WeakRadialWitness u) (x : Space N) :
    potential (nearNParameters N p q delta) u (w.supportRadius • x) =
      rieszConstant N ((N : ℝ) - delta) * (jumpValue p q) ^ p *
        w.supportRadius ^ ((N : ℝ) - delta) *
        bareKernelPotential N delta
          (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) x := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL : 0 < jumpValue p q := jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hN : 1 ≤ N := hu.isAdmissible.1
  have hscale := potential_normalizedProfile_smul (nearNParameters N p q delta) u hR hL x
  change potential (nearNParameters N p q delta) u (w.supportRadius • x) =
    (jumpValue p q) ^ p * w.supportRadius ^ ((N : ℝ) - delta) *
      potential (nearNParameters N p q delta)
        (normalizedProfile w.supportRadius (jumpValue p q) u) x at hscale
  have hbare := potential_eq_Gamma_bareKernel hN p q delta
    (normalizedProfile w.supportRadius (jumpValue p q) u) x
  have hsub := congrArg (fun V : ℝ => (jumpValue p q) ^ p *
    w.supportRadius ^ ((N : ℝ) - delta) * V) hbare
  have hfull := hscale.trans hsub
  change _ = (jumpValue p q) ^ p * w.supportRadius ^ ((N : ℝ) - delta) *
    (rieszConstant N ((N : ℝ) - delta) * bareKernelPotential N delta
      (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) x) at hfull
  dsimp only [nearNParameters] at hfull ⊢
  calc
    _ = _ := hfull
    _ = _ := by ring

/-- E2/E5a uses the INNER trace, not the exterior representative at R*e. -/
theorem radial_ground_boundary_scale {N : ℕ} {p q delta : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (nearNParameters N p q delta) u)
    (w : WeakRadialWitness u) {e : Space N} (he : ‖e‖ = 1) :
    boundaryNonlinearity p q (jumpValue p q) =
      rieszConstant N ((N : ℝ) - delta) * (jumpValue p q) ^ p *
        w.supportRadius ^ ((N : ℝ) - delta) *
        bareKernelPotential N delta
          (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) e := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hnorm : ‖w.supportRadius • e‖ = w.supportRadius := by
    rw [norm_smul, Real.norm_eq_abs, he, mul_one]
    exact abs_of_pos hR
  have ht := w.potential_eq_on_support_sphere hu.isAdmissible hu.isSolution hp
    (w.supportRadius • e) hnorm
  rw [(w.jump_law_of_groundState hu hp).2.1] at ht
  exact ht.symm.trans (radial_ground_potential_scale hp hu w e)

theorem radial_ground_boundary_kernel_pos {N : ℕ} {p q delta : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (nearNParameters N p q delta) u)
    (w : WeakRadialWitness u) {e : Space N} (he : ‖e‖ = 1) :
    0 < bareKernelPotential N delta
      (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) e := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL := jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hcoeff : 0 < rieszConstant N ((N : ℝ) - delta) * (jumpValue p q) ^ p *
      w.supportRadius ^ ((N : ℝ) - delta) :=
    mul_pos (mul_pos (rieszConstant_pos hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N)
      (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hR _)
  have hb := radial_ground_boundary_scale hp hu w he
  by_contra h
  have hnon := mul_nonpos_of_nonneg_of_nonpos hcoeff.le (le_of_not_gt h)
  rw [← hb] at hnon
  exact (not_le_of_gt (boundaryNonlinearity_pos hL)) hnon

/-- Finiteness of the actual boundary row follows from its proved positive
integral; no finiteness oracle is supplied. -/
theorem radial_ground_boundary_kernel_integrable {N : ℕ} {p q delta : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (nearNParameters N p q delta) u)
    (w : WeakRadialWitness u) {e : Space N} (he : ‖e‖ = 1) :
    Integrable (fun y => ‖e - y‖ ^ (-delta) *
      absPow p (radialNormalizedProfile (nearNParameters N p q delta) w) y) (lebesgue N) :=
  Integrable.of_integral_ne_zero (radial_ground_boundary_kernel_pos hp hu w he).ne'

/-- E2b is derived from the literal original equation and the actual boundary
relation. Only centered weak radial ground-state hypotheses are supplied. -/
theorem radial_ground_normalized_equation {N : ℕ} {p q delta : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (nearNParameters N p q delta) u)
    (w : WeakRadialWitness u) {e : Space N} (he : ‖e‖ = 1) :
    ∀ᵐ x ∂lebesgue N, x ∈ unitBall N →
      boundaryNonlinearity p q
          (jumpValue p q * radialNormalizedProfile (nearNParameters N p q delta) w x) /
          boundaryNonlinearity p q (jumpValue p q) =
        bareKernelPotential N delta
            (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) x /
          bareKernelPotential N delta
            (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) e := by
  let L := jumpValue p q
  let R := w.supportRadius
  let v := radialNormalizedProfile (nearNParameters N p q delta) w
  let c := rieszConstant N ((N : ℝ) - delta) * L ^ p * R ^ ((N : ℝ) - delta)
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL : 0 < L := jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hc : 0 < c :=
    mul_pos (mul_pos (rieszConstant_pos hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N)
      (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hR _)
  have hD : 0 < bareKernelPotential N delta (absPow p v) e :=
    radial_ground_boundary_kernel_pos hp hu w he
  have hb : boundaryNonlinearity p q L = c * bareKernelPotential N delta (absPow p v) e :=
    radial_ground_boundary_scale hp hu w he
  have heq := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Space N)) hR.ne').ae hu.isSolution.2.2.2
  have hs := radialNormalizedProfile_ballProfile w hu hp
  filter_upwards [heq, hs] with x hx hxs hxb
  have hxv : 1 ≤ v x := hxs.1 hxb
  have hv : L * v x = u (R • x) := by
    change L * (u (R • x) / L) = u (R • x)
    field_simp [hL.ne']
  have hux : 0 < u (R • x) := by
    rw [← hv]
    exact mul_pos hL (zero_lt_one.trans_le hxv)
  have hxscalar : potential (nearNParameters N p q delta) u (R • x) =
      boundaryNonlinearity p q (L * v x) := by
    rw [hv]
    exact boundaryNonlinearity_of_equation hux hx
  have hxscale : boundaryNonlinearity p q (L * v x) =
      c * bareKernelPotential N delta (absPow p v) x :=
    hxscalar.symm.trans (radial_ground_potential_scale hp hu w x)
  change boundaryNonlinearity p q (L * v x) / boundaryNonlinearity p q L =
    bareKernelPotential N delta (absPow p v) x / bareKernelPotential N delta (absPow p v) e
  rw [hxscale, hb]
  field_simp [hc.ne', hD.ne'] <;> ring

private theorem jump_bracket {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    -(p - 2) + (q - p) * (jumpValue p q) ^ (q - 2) = (p - 2) * (q - 2) / 2 := by
  rw [jumpValue_power hp hpq]
  field_simp [(sub_pos.mpr hpq).ne'] <;> ring

private theorem jump_bracket_le {p q s : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : jumpValue p q ≤ s) :
    (p - 2) * (q - 2) / 2 ≤ -(p - 2) + (q - p) * s ^ (q - 2) := by
  have hpow := Real.rpow_le_rpow (jumpValue_pos hp hpq).le hs (by linarith : 0 ≤ q - 2)
  have h := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hpq.le)
  rw [← jump_bracket hp hpq]
  linarith

theorem boundary_derivative_pos_on_jump_branch {p q s : ℝ} (hp : 2 < p)
    (hpq : p < q) (hs : jumpValue p q ≤ s) :
    0 < deriv (boundaryNonlinearity p q) s := by
  have hs0 : 0 < s := (jumpValue_pos hp hpq).trans_le hs
  rw [(hasDerivAt_boundaryNonlinearity hs0).deriv]
  apply mul_pos (Real.rpow_pos_of_pos hs0 _)
  exact (div_pos (mul_pos (sub_pos.mpr hp) (by linarith : 0 < q - 2)) two_pos).trans_le
    (jump_bracket_le hp hpq hs)

theorem boundary_strictMonoOn_jump_branch {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    StrictMonoOn (boundaryNonlinearity p q) (Ici (jumpValue p q)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro s hs
    exact (hasDerivAt_boundaryNonlinearity ((jumpValue_pos hp hpq).trans_le hs)).continuousAt.continuousWithinAt
  · intro s hs
    exact boundary_derivative_pos_on_jump_branch hp hpq (interior_subset hs)

/-- A parameter-only positive lower derivative bound on the captured branch. -/
def inverseSlope (p q : ℝ) : ℝ :=
  (2 * jumpValue p q) ^ (1 - p) * (p - 2) * (q - 2) / 2

theorem inverseSlope_pos {p q : ℝ} (hp : 2 < p) (hpq : p < q) : 0 < inverseSlope p q :=
  div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos (jumpValue_pos hp hpq)) _)
    (sub_pos.mpr hp)) (by linarith)) two_pos

theorem inverseSlope_le_deriv {p q s : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : s ∈ Icc (jumpValue p q) (2 * jumpValue p q)) :
    inverseSlope p q ≤ deriv (boundaryNonlinearity p q) s := by
  have hs0 : 0 < s := (jumpValue_pos hp hpq).trans_le hs.1
  have hpow := Real.rpow_le_rpow_of_nonpos hs0 hs.2 (by linarith : 1 - p ≤ 0)
  have hb := jump_bracket_le hp hpq hs.1
  rw [(hasDerivAt_boundaryNonlinearity hs0).deriv]
  calc
    inverseSlope p q = (2 * jumpValue p q) ^ (1 - p) * ((p - 2) * (q - 2) / 2) := by
      unfold inverseSlope
      ring
    _ ≤ s ^ (1 - p) * (-(p - 2) + (q - p) * s ^ (q - 2)) :=
      mul_le_mul hpow hb
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hp.le) (by linarith)) two_pos.le)
        (Real.rpow_nonneg hs0.le _)

/-- The actual lower derivative, rather than an assumed inverse-Lipschitz
estimate, controls every two points of the captured scalar interval. -/
theorem inverseSlope_mul_abs_sub_le {p q s t : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : s ∈ Icc (jumpValue p q) (2 * jumpValue p q))
    (ht : t ∈ Icc (jumpValue p q) (2 * jumpValue p q)) :
    inverseSlope p q * |s - t| ≤
      |boundaryNonlinearity p q s - boundaryNonlinearity p q t| := by
  have hcont : ContinuousOn (boundaryNonlinearity p q)
      (Icc (jumpValue p q) (2 * jumpValue p q)) := by
    intro a ha
    exact (hasDerivAt_boundaryNonlinearity ((jumpValue_pos hp hpq).trans_le ha.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (boundaryNonlinearity p q)
      (interior (Icc (jumpValue p q) (2 * jumpValue p q))) := by
    intro a ha
    exact (hasDerivAt_boundaryNonlinearity
      ((jumpValue_pos hp hpq).trans_le (interior_subset ha).1)).differentiableAt.differentiableWithinAt
  have hgrow := (convex_Icc (jumpValue p q) (2 * jumpValue p q)).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun a ha => inverseSlope_le_deriv hp hpq (interior_subset ha))
  by_cases hst : s ≤ t
  · have h := hgrow s hs t ht hst
    have hf : 0 ≤ boundaryNonlinearity p q t - boundaryNonlinearity p q s :=
      (mul_nonneg (inverseSlope_pos hp hpq).le (sub_nonneg.mpr hst)).trans h
    rw [abs_sub_comm s t, abs_sub_comm (boundaryNonlinearity p q s) (boundaryNonlinearity p q t),
      abs_of_nonneg (sub_nonneg.mpr hst), abs_of_nonneg hf]
    exact h
  · have hts : t ≤ s := le_of_lt (lt_of_not_ge hst)
    have h := hgrow t ht s hs hts
    have hf : 0 ≤ boundaryNonlinearity p q s - boundaryNonlinearity p q t :=
      (mul_nonneg (inverseSlope_pos hp hpq).le (sub_nonneg.mpr hts)).trans h
    rw [abs_of_nonneg (sub_nonneg.mpr hts), abs_of_nonneg hf]
    exact h

end TfcTf000.Endpoint
