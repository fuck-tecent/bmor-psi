import Conjectures.Tfc.Tf006.P2FractionalExtensionKernel
import Conjectures.Tfc.Tf006.P2FractionalDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual boundary trace of the Riesz fundamental extension

F044 / TF006, CS Section 2.1 and Cabre--Sire Proposition 3.9.
The origin is excluded only on the proved null singleton. The original
finite Riesz row dominates every positive-height row, paying a true DCT
trace. The final consumer uses the actual unnormalized ground density.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem extendedRieszKernel_nonneg {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) (y : ℝ) :
    0 ≤ extendedRieszKernel N alpha x y := by
  unfold extendedRieszKernel
  exact mul_nonneg (rieszConstant_pos ha haN).le
    (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)

theorem extendedRieszKernel_le_trace {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {x : Space N}
    (hx : x ≠ 0) (y : ℝ) :
    extendedRieszKernel N alpha x y ≤ rieszKernel N alpha x := by
  rw [← extendedRieszKernel_trace haN x]
  unfold extendedRieszKernel
  simp only [zero_pow two_ne_zero, add_zero]
  apply mul_le_mul_of_nonneg_left _ (rieszConstant_pos ha haN).le
  apply Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (norm_pos_iff.mpr hx))
    (le_add_of_nonneg_right (sq_nonneg y))
  linarith

theorem extendedRieszKernel_continuous_height_away (N : ℕ) (alpha : ℝ)
    {x : Space N} (hx : x ≠ 0) :
    Continuous (fun y : ℝ => extendedRieszKernel N alpha x y) := by
  have hb : Continuous (fun y : ℝ => ‖x‖ ^ 2 + y ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hc := hb.rpow_const (p := (alpha - (N : ℝ)) / 2) (fun y =>
    Or.inl (show ‖x‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x‖ ^ 2 + y ^ 2 :=
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg y))
      exact this.ne'))
  exact hc.const_mul (rieszConstant N alpha)

theorem ae_sub_ne_zero (N : ℕ) (hN : 1 ≤ N) (x : Space N) :
    ∀ᵐ z ∂lebesgue N, x - z ≠ 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  apply ae_iff.2
  have he : {z : Space N | ¬x - z ≠ 0} = {x} := by
    ext z
    simp only [not_ne_iff, mem_setOf_eq, mem_singleton_iff, sub_eq_zero, eq_comm]
  rw [he]
  change volume {x} = 0
  exact measure_singleton x

/-- True right trace, with actual L1 rows rather than totalized-integral inference. -/
theorem rieszExtension_tendsto_trace {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N)
    (hrow : Integrable (fun z => rieszKernel N alpha (x - z) * rho z) (lebesgue N)) :
    Tendsto (fun y : ℝ => rieszExtension alpha rho x y) (𝓝[>] 0)
      (𝓝 (∫ z, rieszKernel N alpha (x - z) * rho z ∂lebesgue N)) := by
  have hneq := ae_sub_ne_zero N hN x
  have hmeas : ∀ᶠ y : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (fun z => extendedRieszKernel N alpha (x - z) y * rho z)
        (lebesgue N) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (rieszExtension_row_integrable ha haN hrho x (mem_Ioi.mp hy)).aestronglyMeasurable
  have hbound : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ z ∂lebesgue N,
      ‖extendedRieszKernel N alpha (x - z) y * rho z‖ ≤
        ‖rieszKernel N alpha (x - z) * rho z‖ := by
    apply Eventually.of_forall
    intro y
    filter_upwards [hneq] with z hz
    rw [norm_mul, norm_mul,
      Real.norm_of_nonneg (extendedRieszKernel_nonneg ha haN (x - z) y),
      Real.norm_of_nonneg (rieszKernel_nonneg ha haN (x - z))]
    exact mul_le_mul_of_nonneg_right (extendedRieszKernel_le_trace ha haN hz y)
      (norm_nonneg (rho z))
  have hpoint : ∀ᵐ z ∂lebesgue N,
      Tendsto (fun y : ℝ => extendedRieszKernel N alpha (x - z) y * rho z)
        (𝓝[>] 0) (𝓝 (rieszKernel N alpha (x - z) * rho z)) := by
    filter_upwards [hneq] with z hz
    have hc : Continuous (fun y : ℝ => extendedRieszKernel N alpha (x - z) y * rho z) :=
      (extendedRieszKernel_continuous_height_away N alpha hz).mul continuous_const
    have ht : Tendsto (fun y : ℝ => extendedRieszKernel N alpha (x - z) y * rho z)
        (𝓝[>] 0) (𝓝 (extendedRieszKernel N alpha (x - z) 0 * rho z)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [extendedRieszKernel_trace haN] using ht
  exact tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖rieszKernel N alpha (x - z) * rho z‖) hmeas hbound hrow.norm hpoint

/-- The actual original ground has the asserted boundary trace at EVERY point. -/
theorem ground_rieszExtension_tendsto_potential {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p = 2) (x : Space params.N) :
    Tendsto (fun y : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x y)
      (𝓝[>] 0) (𝓝 (potential params u x)) := by
  rw [ground_potential_eq_plasmaDensity_convolution w hu hp2 x]
  exact rieszExtension_tendsto_trace (Nat.succ_le_iff.mpr hu.isAdmissible.N_pos)
    hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp2) x (ground_potential_row_plasmaDensity w hu hp2 x)

end TfcTf000.P2Fractional
