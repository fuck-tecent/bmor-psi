import Conjectures.Tfc.Tf026.N07NewtonKernelFlux
import Conjectures.Tfc.Tf026.N07NewtonKernelIVP
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual singular-center Jacobi normalization

F041 / D0. The derived regular-origin flux gives a small-ball contraction
for zero center value. Physical interior Cauchy uniqueness then gives zero
at all radii. Thus a nonzero original variation has nonzero center and can
be normalized to one inside the exact variation class. No local or global
family of nonlinear solutions is presumed.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelCenter

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelFlux TfcTf000.NewtonKernelIVP

/-- The singular radial origin is handled by its actual integrated flux.
The coefficient is merely continuous; no parameter-dependent IVP is used. -/
theorem jacobi_eqOn_zero_near_center_of_center_zero {N : ℕ} (hN : 3 ≤ N)
    {a z : ℝ → ℝ} (ha : Continuous a) (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z) (hcenter : z 0 = 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Icc (0 : ℝ) R, z r = 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hden : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsucc
  obtain ⟨L0, hL0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ha.continuousOn : ContinuousOn a (Icc (0 : ℝ) 1))
  let L : ℝ := |L0| + 1
  have hL : 0 ≤ L := by dsimp only [L]; linarith [abs_nonneg L0]
  have hLp : 0 < L + 1 := by linarith
  let R : ℝ := min 1 (1 / (L + 1))
  have hR : 0 < R := lt_min zero_lt_one (one_div_pos.mpr hLp)
  have hR1 : R ≤ 1 := min_le_left _ _
  have hLR : L * R ≤ 1 := by
    have h := (le_div_iff₀ hLp).mp (min_le_right 1 (1 / (L + 1)))
    change R * (L + 1) ≤ 1 at h
    nlinarith
  have hsq : R ^ 2 ≤ R := by nlinarith
  have hsmall : L * R ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsq hL).trans hLR
  have hcon : L * R ^ 2 / (2 * (N : ℝ)) < 1 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)).mpr
    have hn3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hcoef : ∀ r ∈ Icc (0 : ℝ) R, ‖a r‖ ≤ L := by
    intro r hr
    exact (hL0 r ⟨hr.1, hr.2.trans hR1⟩).trans
      (by dsimp only [L]; linarith [le_abs_self L0])
  have hpow (r : ℝ) : (∫ s in (0 : ℝ)..r, s ^ (N - 1)) = r ^ N / (N : ℝ) := by
    simpa only [hsucc, hden, zero_pow (by omega : N ≠ 0), sub_zero] using
      (integral_pow (a := (0 : ℝ)) (b := r) (N - 1))
  obtain ⟨rMax, hrMax, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hR.le) hz.continuous.continuousOn.norm
  let M : ℝ := ‖z rMax‖
  have hM : 0 ≤ M := norm_nonneg _
  have hbound : ∀ r ∈ Icc (0 : ℝ) R, ‖z r‖ ≤ M := fun _ hr => hMax hr
  have hncast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hdbound : ∀ r ∈ Ioc (0 : ℝ) R, ‖deriv z r‖ ≤ L * M * r / (N : ℝ) := by
    intro r hr
    have hw : 0 < r ^ (N - 1) := pow_pos hr.1 _
    have hflux : deriv z r =
        -(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (a s * z s)) / r ^ (N - 1) := by
      rw [jacobi_deriv_eq_radialSlope hN hz hODE ha.continuousOn hr.1,
        radialSlope_eq_quotient hr.1, radialMass, ← hncast]
      simp_rw [Real.rpow_natCast]
    have hJ : ‖(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (a s * z s))‖ ≤
        L * M * (r ^ N / (N : ℝ)) := by
      have hb : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc (0 : ℝ) r →
          ‖s ^ (N - 1) * (a s * z s)‖ ≤ L * M * s ^ (N - 1) := by
        apply Eventually.of_forall
        intro s hs
        have hsR : s ∈ Icc (0 : ℝ) R := ⟨hs.1.le, hs.2.trans hr.2⟩
        have hsrc : ‖a s * z s‖ ≤ L * M := by
          rw [norm_mul]
          exact mul_le_mul (hcoef s hsR) (hbound s hsR) (norm_nonneg _) hL
        calc
          _ = s ^ (N - 1) * ‖a s * z s‖ := by
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le _)]
          _ ≤ s ^ (N - 1) * (L * M) := mul_le_mul_of_nonneg_left hsrc (pow_nonneg hs.1.le _)
          _ = _ := by ring
      have hib : IntervalIntegrable (fun s : ℝ => L * M * s ^ (N - 1)) volume 0 r := by
        apply Continuous.intervalIntegrable
        fun_prop
      have h := intervalIntegral.norm_integral_le_of_norm_le hr.1.le hb hib
      rwa [intervalIntegral.integral_const_mul, hpow r] at h
    have hp : r ^ N = r ^ (N - 1) * r :=
      (congrArg (fun n : ℕ => r ^ n) hsucc).symm.trans (pow_succ r (N - 1))
    calc
      _ = ‖(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (a s * z s))‖ / r ^ (N - 1) := by
        simp only [hflux, norm_div, norm_neg, Real.norm_eq_abs, abs_of_pos hw]
      _ ≤ (L * M * (r ^ N / (N : ℝ))) / r ^ (N - 1) :=
        div_le_div_of_nonneg_right hJ hw.le
      _ = _ := by rw [hp]; field_simp [hw.ne', hn.ne'] <;> ring
  have hvbound : ∀ r ∈ Icc (0 : ℝ) R, ‖z r‖ ≤ L * M * r ^ 2 / (2 * (N : ℝ)) := by
    intro r hr
    by_cases hrz : r = 0
    · subst r
      simp only [hcenter, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
        zero_div, le_refl]
    · have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hrz)
      have hFTC : (∫ s in (0 : ℝ)..r, deriv z s) = z r := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
          hz.continuous.continuousOn
          (fun s hs => (hz.differentiable (by norm_num) s).hasDerivAt)
          ((hz.continuous_deriv (by norm_num)).intervalIntegrable 0 r)
        simpa only [hcenter, sub_zero] using h
      have hb : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc (0 : ℝ) r →
          ‖deriv z s‖ ≤ (L * M / (N : ℝ)) * s :=
        Eventually.of_forall (fun s hs => by
          have h := hdbound s ⟨hs.1, hs.2.trans hr.2⟩
          convert h using 1 <;> ring)
      have hib : IntervalIntegrable (fun s : ℝ => (L * M / (N : ℝ)) * s) volume 0 r :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 r
      calc
        _ = ‖(∫ s in (0 : ℝ)..r, deriv z s)‖ := congrArg norm hFTC.symm
        _ ≤ ∫ s in (0 : ℝ)..r, (L * M / (N : ℝ)) * s :=
          intervalIntegral.norm_integral_le_of_norm_le hr.1 hb hib
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
          field_simp [hn.ne'] <;> ring
  have hsquare : rMax ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hrMax.1 hR.le).mpr hrMax.2
  have hMc : M ≤ (L * R ^ 2 / (2 * (N : ℝ))) * M := by
    calc
      _ ≤ L * M * rMax ^ 2 / (2 * (N : ℝ)) := hvbound rMax hrMax
      _ ≤ L * M * R ^ 2 / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare (mul_nonneg hL hM))
          (by positivity)
      _ = _ := by ring
  have hMz : M = 0 := by nlinarith
  refine ⟨R, hR, ?_⟩
  intro r hr
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [hMz] using hbound r hr) (norm_nonneg _)

/-- Zero center value is impossible for a nonzero regular Jacobi variation. -/
theorem jacobi_eq_zero_of_center_zero {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (ha : Continuous a) (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z) (hcenter : z 0 = 0) : ∀ r ≥ 0, z r = 0 := by
  obtain ⟨R, hR, hzero⟩ := jacobi_eqOn_zero_near_center_of_center_zero hN ha hz hODE hcenter
  have hevent : z =ᶠ[𝓝 (R / 2)] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds (half_pos hR) (by linarith : R / 2 < R)] with r hr
    exact hzero r ⟨hr.1.le, hr.2.le⟩
  have hd : deriv z (R / 2) = 0 := by simpa only [deriv_const] using hevent.deriv_eq
  exact jacobi_eq_zero_of_cauchy_zero hN ha hz hODE (half_pos hR)
    (hzero (R / 2) ⟨(half_pos hR).le, by linarith⟩) hd

/-- D0's genuine center nonvanishing, from actual original Jacobi inputs. -/
theorem ground_jacobi_center_ne_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hnonzero : ∃ r ≥ 0, z r ≠ 0) : z 0 ≠ 0 := by
  intro hcenter
  obtain ⟨r, hr, hzr⟩ := hnonzero
  exact hzr (jacobi_eq_zero_of_center_zero hN (radialJacobiCoefficient_continuous hu hp2 theta)
    hz.regular hODE hcenter r hr)

/-- Normalization preserves the actual variation weights and operator equation. -/
theorem ground_jacobi_exists_normalized {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hnonzero : ∃ r ≥ 0, z r ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ WeightedC2Variation ((params.N : ℝ) - 2) (fun r => c * z r) ∧
      JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) (fun r => c * z r) ∧
      c * z 0 = 1 := by
  have hc := ground_jacobi_center_ne_zero hu hN hp2 theta hz hODE hnonzero
  refine ⟨(z 0)⁻¹, inv_ne_zero hc, hz.const_mul _, hODE.const_mul _, ?_⟩
  exact inv_mul_cancel₀ hc

end TfcTf000.NewtonKernelCenter
