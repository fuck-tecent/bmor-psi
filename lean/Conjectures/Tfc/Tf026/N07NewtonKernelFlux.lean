import Conjectures.Tfc.Tf026.N07NewtonKernelCoefficient
import Conjectures.Tfc.Tf026.N07NewtonKernelSpaces
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Signed physical Jacobi flux from the regular origin

F041 / D1. The flux is obtained by differentiating the actual physical
Jacobi equation and integrating from the regular origin. No signed mass,
representation, derivative limit or asymptotic coefficient is an input.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelFlux

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelCoefficient

def physicalFlux (N : ℕ) (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  -r ^ (N - 1) * deriv z r

/-- Direct signed flux differentiation of the physical Jacobi equation. -/
theorem jacobi_flux_hasDerivAt {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation (N : ℝ) a z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (physicalFlux N z) (r ^ (N - 1) * (a r * z r)) r := by
  have hn : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hp : r ^ (N - 1) = r ^ (N - 1 - 1) * r := by
    have hnat : (N - 1 - 1) + 1 = N - 1 := by omega
    exact (congrArg (fun n : ℕ => r ^ n) hnat).symm.trans (pow_succ r (N - 1 - 1))
  have hEq : r * deriv (deriv z) r + ((N : ℝ) - 1) * deriv z r +
      r * (a r * z r) = 0 := by
    calc
      _ = r * (deriv (deriv z) r + ((N : ℝ) - 1) * deriv z r / r + a r * z r) := by
        field_simp [hr.ne'] <;> ring
      _ = 0 := by rw [hODE r hr, mul_zero]
  have h := (((hasDerivAt_id r).pow (N - 1)).neg.mul
    (hz.differentiable_deriv_two r).hasDerivAt)
  change HasDerivAt (physicalFlux N z) _ r at h
  apply h.congr_deriv
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq, mul_one, hn]
  rw [hp]
  linear_combination -(r ^ (N - 1 - 1)) * hEq

/-- The exact regular-origin integral of the signed Jacobi density. -/
theorem jacobi_flux_eq_mass {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation (N : ℝ) a z)
    (ha : ContinuousOn a (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    physicalFlux N z r = radialMass N (fun s => a s * z s) r := by
  have hpow : Continuous (fun s : ℝ => s ^ (N - 1)) := by fun_prop
  have hcont : Continuous (physicalFlux N z) :=
    hpow.neg.mul (hz.continuous_deriv (by norm_num))
  have hsource : ContinuousOn (fun s : ℝ => s ^ (N - 1) * (a s * z s))
      (Icc (0 : ℝ) r) :=
    (hpow.continuousOn.mul (ha.mul hz.continuous.continuousOn)).mono
      (fun _ hs => mem_Ici.mpr hs.1)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hcont.continuousOn
    (fun s hs => jacobi_flux_hasDerivAt hN hz hODE hs.1)
    (hsource.intervalIntegrable_of_Icc hr)
  have hzero : physicalFlux N z 0 = 0 := by
    simp only [physicalFlux, zero_pow (by omega : N - 1 ≠ 0), neg_zero, zero_mul]
  have hn : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [radialMass, ← hn]
  simp_rw [Real.rpow_natCast]
  simpa only [hzero, sub_zero] using hFTC.symm

/-- The literal Newton slope is derived from the actual equation and regular
origin, before any integrability or representation assertion. -/
theorem jacobi_deriv_eq_radialSlope {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation (N : ℝ) a z)
    (ha : ContinuousOn a (Ici (0 : ℝ))) {r : ℝ} (hr : 0 < r) :
    deriv z r = radialSlope N (fun s => a s * z s) r := by
  have hn : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [radialSlope_eq_quotient hr, ← jacobi_flux_eq_mass hN hz hODE ha hr.le,
    physicalFlux, ← hn, Real.rpow_natCast]
  field_simp [(pow_pos hr (N - 1)).ne'] <;> ring

/-- D1's exact physical flux for an original ground and a member of the
actual weighted variation class. No flux or moment premise is inserted. -/
theorem ground_jacobi_flux_eq_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (hp2 : params.p < 2) (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {r : ℝ} (hr : 0 ≤ r) :
    -r ^ (params.N - 1) * deriv z r =
      radialMass params.N (fun s => radialJacobiCoefficient params u theta s * z s) r :=
  jacobi_flux_eq_mass hN hz.regular hODE
    (radialJacobiCoefficient_continuous hu hp2 theta).continuousOn hr

end TfcTf000.NewtonKernelFlux
