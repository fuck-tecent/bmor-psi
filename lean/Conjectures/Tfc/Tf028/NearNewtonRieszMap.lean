import Conjectures.Tfc.Tf000.Definitions
import Conjectures.Tfc.Tf001.PotentialRegularity
import Conjectures.Tfc.Tf028.AlphaZeroPolar
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.ContinuousMap.Bounded.Normed

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Uniform original Riesz decay for integrable power envelopes

F043 / TF008, weighted-map Section 2, equation (2.1). The unmodified
Gamma kernel acts on every signed measurable density with the literal
(1+|y|)^(-d) envelope, d>N. The proof derives its L1 input and the sharp
potential exponent. A two-region split at |x|/2 consolidates the original
four regions using the proved whole-density L1 envelope. The same constant
is uniform on each compact alpha interval inside (0,N). No desired decay,
operator compactness, inverse or original-ground bound is a premise.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.NearNewtonRieszDecay

open TfcTf000.SmallSetInteraction

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
local instance (N : ℕ) : (lebesgue N).IsAddLeftInvariant := by unfold lebesgue; infer_instance
local instance (N : ℕ) : (lebesgue N).IsNegInvariant := by unfold lebesgue; infer_instance
local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance

/-- The literal source density envelope. -/
def decay {N : ℕ} (d : ℝ) (x : Space N) : ℝ := (1 + ‖x‖) ^ (-d)

theorem decay_pos {N : ℕ} (d : ℝ) (x : Space N) : 0 < decay d x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem decay_continuous {N : ℕ} (d : ℝ) : Continuous (decay (N := N) d) :=
  (continuous_const.add continuous_norm).rpow_const (fun x =>
    Or.inl (show (1 : ℝ) + ‖x‖ ≠ 0 from (by positivity)))

theorem decay_le_one {N : ℕ} {d : ℝ} (hd : 0 ≤ d) (x : Space N) : decay d x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr hd)

/-- The whole-space L1 envelope is proved by the actual polar change of
variables and the pinned improper-power integral, including every N>=1. -/
theorem decay_integrable {N : ℕ} (hN : 1 ≤ N) {d : ℝ} (hd : (N : ℝ) < d) :
    Integrable (decay (N := N) d) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hd0 : 0 < d := (show (0 : ℝ) ≤ N by positivity).trans_lt hd
  let f : ℝ → ℝ := (Ici 1).indicator (fun r => r ^ (-d))
  have hexp : (N : ℝ) - 1 - d < -1 := by linarith
  have htail : IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) - 1 - d)) (Ici 1) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one)
  have hscalar := htail.integrable_indicator measurableSet_Ici
  have hweighted : IntegrableOn (fun r : ℝ => r ^ (N - 1) * f r) (Ioi 0) volume := by
    apply hscalar.integrableOn.congr_fun _ measurableSet_Ioi
    intro r hr
    by_cases hr1 : r ∈ Ici (1 : ℝ)
    · simp only [f, indicator_of_mem hr1]
      rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one,
        ← Real.rpow_add (mem_Ioi.mp hr)]
      congr 1
    · simp only [f, indicator_of_notMem hr1, mul_zero]
  have hfar : Integrable (fun x : Space N => f ‖x‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).mpr
      (by simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using hweighted)
  have hsmall : Integrable ((Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)))
      (lebesgue N) := by
    have hc : IntegrableOn (fun _ : Space N => (1 : ℝ)) (Metric.closedBall 0 1) (lebesgue N) :=
      (continuous_const : Continuous (fun _ : Space N => (1 : ℝ))).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Space N) 1)
    exact (hc.mono_set Metric.ball_subset_closedBall).integrable_indicator measurableSet_ball
  apply (hsmall.add hfar).mono' (decay_continuous d).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_of_nonneg (decay_pos d x).le]
    change decay d x ≤ (Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)) x + f ‖x‖
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · have hx1 : ‖x‖ ∉ Ici (1 : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right, mem_Ici, not_le] using hx
      simpa only [indicator_of_mem hx, f, indicator_of_notMem hx1, add_zero] using decay_le_one hd0.le x
    · have hx1 : 1 ≤ ‖x‖ := by
        have h : ¬ ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
        exact le_of_not_gt h
      simp only [indicator_of_notMem hx, f,
        indicator_of_mem (s := Ici (1 : ℝ)) hx1, zero_add]
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx1)
        (by linarith : ‖x‖ ≤ 1 + ‖x‖) (neg_nonpos.mpr hd0.le))

def decayMass (N : ℕ) (d : ℝ) : ℝ := ∫ y, decay d y ∂lebesgue N

theorem decayMass_nonneg (N : ℕ) (d : ℝ) : 0 ≤ decayMass N d :=
  integral_nonneg (fun y => (decay_pos d y).le)

/-- The derived finite L1 bound applies to signed densities too. -/
theorem density_integrable {N : ℕ} (hN : 1 ≤ N) {d M : ℝ} (hd : (N : ℝ) < d)
    {rho : Profile N} (hrho : AEStronglyMeasurable rho (lebesgue N))
    (hb : ∀ y, ‖rho y‖ ≤ M * decay d y) : Integrable rho (lebesgue N) :=
  ((decay_integrable hN hd).const_mul M).mono' hrho (Eventually.of_forall hb)

private theorem far_kernel_bound {N : ℕ} {alpha r : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hr : 0 < r) {z : Space N} (hz : r ≤ ‖z‖) :
    ‖rieszKernel N alpha z‖ ≤ rieszConstant N alpha * r ^ (alpha - (N : ℝ)) := by
  rw [norm_rieszKernel ha haN]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr hz (sub_nonpos.mpr haN.le)) (rieszConstant_pos ha haN).le

private theorem row_split {N : ℕ} (hN : 1 ≤ N) {alpha d M K r : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hr : 0 < r) {rho : Profile N}
    (hrho : AEStronglyMeasurable rho (lebesgue N)) (x : Space N)
    (hb : ∀ y, ‖rho y‖ ≤ M * decay d y)
    (hnear : ∀ y, ‖x - y‖ < r → ‖rho y‖ ≤ K) :
    Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) ∧
      ‖densityPotential N alpha rho x‖ ≤ K * r ^ alpha * kernelMassOne N alpha +
        M * rieszConstant N alpha * r ^ (alpha - (N : ℝ)) * decayMass N d := by
  let near : Profile N := fun y => K * kernelCutoff N alpha r (x - y)
  let far : Profile N := fun y => (M * rieszConstant N alpha * r ^ (alpha - (N : ℝ))) * decay d y
  have hn : Integrable near (lebesgue N) := ((kernelCutoff_integrable hN ha haN r).comp_sub_left x).const_mul K
  have hf : Integrable far (lebesgue N) := (decay_integrable hN hd).const_mul _
  have hmajor : ∀ᵐ y ∂lebesgue N,
      ‖rieszKernel N alpha (x - y) * rho y‖ ≤ near y + far y := by
    apply Eventually.of_forall
    intro y
    rw [norm_mul]
    have hfar0 : 0 ≤ far y := by
      dsimp only [far]
      exact mul_nonneg (mul_nonneg (mul_nonneg hM (rieszConstant_pos ha haN).le)
        (Real.rpow_nonneg hr.le _)) (decay_pos d y).le
    by_cases hy : x - y ∈ Metric.ball (0 : Space N) r
    · have hy' : ‖x - y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
      have hkn : ‖rieszKernel N alpha (x - y)‖ = rieszKernel N alpha (x - y) :=
        Real.norm_of_nonneg (rieszKernel_nonneg ha haN _)
      have hh : ‖rieszKernel N alpha (x - y)‖ * ‖rho y‖ ≤ near y := by
        simpa only [near, kernelCutoff, indicator_of_mem hy, hkn, mul_comm] using
          mul_le_mul_of_nonneg_left (hnear y hy') (rieszKernel_nonneg ha haN (x - y))
      exact hh.trans (le_add_of_nonneg_right hfar0)
    · have hy' : r ≤ ‖x - y‖ := by
        have h : ¬ ‖x - y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
        exact le_of_not_gt h
      have hh := mul_le_mul (far_kernel_bound ha haN hr hy') (hb y) (norm_nonneg _)
        (mul_nonneg (rieszConstant_pos ha haN).le (Real.rpow_nonneg hr.le _))
      simpa only [near, kernelCutoff, indicator_of_notMem hy, mul_zero, zero_add, far,
        mul_assoc, mul_left_comm, mul_comm] using hh
  have hmeas : AEStronglyMeasurable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) :=
    ((rieszKernel_measurable N alpha).comp
      ((measurable_const : Measurable (fun _ : Space N => x)).sub measurable_id)).aestronglyMeasurable.mul hrho
  have hi : Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) :=
    (hn.add hf).mono' hmeas hmajor
  refine ⟨hi, ?_⟩
  have hbound := norm_integral_le_of_norm_le (hn.add hf) hmajor
  have hni : (∫ y, near y ∂lebesgue N) = K * r ^ alpha * kernelMassOne N alpha := by
    rw [show near = fun y => K * kernelCutoff N alpha r (x - y) from rfl, integral_const_mul,
      integral_sub_left_eq_self (kernelCutoff N alpha r) (lebesgue N) x,
      kernelCutoff, integral_indicator measurableSet_ball, kernel_ball_integral_scale hr]
    ring
  have hfi : (∫ y, far y ∂lebesgue N) =
      M * rieszConstant N alpha * r ^ (alpha - (N : ℝ)) * decayMass N d := by
    rw [show far = fun y => (M * rieszConstant N alpha * r ^ (alpha - (N : ℝ))) * decay d y from rfl,
      integral_const_mul]
    rfl
  change ‖densityPotential N alpha rho x‖ ≤ ∫ y, near y + far y ∂lebesgue N at hbound
  rw [integral_add hn hf, hni, hfi] at hbound
  exact hbound

def decayConstant (N : ℕ) (alpha d : ℝ) : ℝ :=
  (3 : ℝ) ^ (N : ℝ) * (kernelMassOne N alpha + rieszConstant N alpha * decayMass N d)

theorem decayConstant_nonneg {N : ℕ} {alpha d : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) : 0 ≤ decayConstant N alpha d :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg (kernelMassOne_nonneg ha haN)
    (mul_nonneg (rieszConstant_pos ha haN).le (decayMass_nonneg N d)))

private theorem scaled_power_bound {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) {x : Space N} (hx : 2 ≤ ‖x‖) :
    (‖x‖ / 2) ^ (alpha - (N : ℝ)) ≤ (3 : ℝ) ^ (N : ℝ) *
      (1 + ‖x‖) ^ (alpha - (N : ℝ)) := by
  have hs : 0 < (1 + ‖x‖) / 3 := by positivity
  have hsR : (1 + ‖x‖) / 3 ≤ ‖x‖ / 2 := by linarith
  calc
    _ ≤ ((1 + ‖x‖) / 3) ^ (alpha - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs hsR (sub_nonpos.mpr haN.le)
    _ = (1 + ‖x‖) ^ (alpha - (N : ℝ)) * (3 : ℝ) ^ ((N : ℝ) - alpha) := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    _ ≤ _ := by
      rw [mul_comm ((3 : ℝ) ^ (N : ℝ))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (Real.rpow_nonneg (by positivity) _)

/-- Exact original potential decay, with row integrability also paid.
No positivity, radiality, compact support or differentiability of rho is added. -/
theorem densityPotential_decay {N : ℕ} (hN : 1 ≤ N) {alpha d M : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d) (hM : 0 ≤ M)
    {rho : Profile N} (hrho : AEStronglyMeasurable rho (lebesgue N))
    (hb : ∀ y, ‖rho y‖ ≤ M * decay d y) (x : Space N) :
    Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) ∧
      ‖densityPotential N alpha rho x‖ ≤ M * decayConstant N alpha d *
        (1 + ‖x‖) ^ (alpha - (N : ℝ)) := by
  have hd0 : 0 < d := (show (0 : ℝ) ≤ N by positivity).trans_lt hd
  let B : ℝ := kernelMassOne N alpha + rieszConstant N alpha * decayMass N d
  have hB : 0 ≤ B := add_nonneg (kernelMassOne_nonneg ha haN)
    (mul_nonneg (rieszConstant_pos ha haN).le (decayMass_nonneg N d))
  by_cases hx : 2 ≤ ‖x‖
  · let r : ℝ := ‖x‖ / 2
    have hr1 : 1 ≤ r := by dsimp only [r]; linarith
    have hr : 0 < r := zero_lt_one.trans_le hr1
    have hn : ∀ y, ‖x - y‖ < r → ‖rho y‖ ≤ M * r ^ (-d) := by
      intro y hy
      have hnorm : r ≤ 1 + ‖y‖ := by
        have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          calc
            ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
            _ ≤ _ := norm_add_le _ _
        dsimp only [r] at hy ⊢
        linarith
      exact (hb y).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr hnorm (neg_nonpos.mpr hd0.le)) hM)
    obtain ⟨hi, hbound⟩ := row_split hN ha haN hd hM
      (mul_nonneg hM (Real.rpow_nonneg hr.le _)) hr hrho x hb hn
    refine ⟨hi, ?_⟩
    have hp : r ^ (-d) * r ^ alpha ≤ r ^ (alpha - (N : ℝ)) := by
      rw [← Real.rpow_add hr]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have hb1 : M * r ^ (-d) * r ^ alpha * kernelMassOne N alpha +
        M * rieszConstant N alpha * r ^ (alpha - (N : ℝ)) * decayMass N d ≤
        M * B * r ^ (alpha - (N : ℝ)) := by
      calc
        _ = M * (r ^ (-d) * r ^ alpha) * kernelMassOne N alpha +
          M * rieszConstant N alpha * r ^ (alpha - (N : ℝ)) * decayMass N d := by ring
        _ ≤ M * r ^ (alpha - (N : ℝ)) * kernelMassOne N alpha +
          M * rieszConstant N alpha * r ^ (alpha - (N : ℝ)) * decayMass N d := by
          exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hM)
            (kernelMassOne_nonneg ha haN)) le_rfl
        _ = _ := by dsimp only [B]; ring
    calc
      _ ≤ M * B * r ^ (alpha - (N : ℝ)) := hbound.trans hb1
      _ ≤ M * B * ((3 : ℝ) ^ (N : ℝ) * (1 + ‖x‖) ^ (alpha - (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (scaled_power_bound ha haN hx) (mul_nonneg hM hB)
      _ = _ := by dsimp only [decayConstant, B]; ring
  · have hn : ∀ y, ‖x - y‖ < 1 → ‖rho y‖ ≤ M := by
      intro y hy
      exact (hb y).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (decay_le_one hd0.le y) hM)
    obtain ⟨hi, hbound⟩ := row_split hN ha haN hd hM hM zero_lt_one hrho x hb hn
    refine ⟨hi, ?_⟩
    have hscale : 1 ≤ (3 : ℝ) ^ (N : ℝ) * (1 + ‖x‖) ^ (alpha - (N : ℝ)) := by
      have hp : (3 : ℝ) ^ (alpha - (N : ℝ)) ≤ (1 + ‖x‖) ^ (alpha - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [not_le.mp hx])
          (sub_nonpos.mpr haN.le)
      calc
        1 ≤ (3 : ℝ) ^ alpha := Real.one_le_rpow (by norm_num) ha.le
        _ = (3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ (alpha - (N : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (by norm_num) _)
    calc
      _ ≤ M * kernelMassOne N alpha +
          M * rieszConstant N alpha * decayMass N d := by
        simpa only [Real.one_rpow, mul_one] using hbound
      _ = M * B := by dsimp only [B]; ring
      _ ≤ M * B * ((3 : ℝ) ^ (N : ℝ) * (1 + ‖x‖) ^ (alpha - (N : ℝ))) :=
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (mul_nonneg hM hB))
      _ = _ := by dsimp only [decayConstant, B]; ring

private theorem gamma_differentiableAt_pos {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ Real.Gamma s := by
  apply Real.differentiableAt_Gamma
  intro n
  exact ne_of_gt ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hs)

theorem rieszConstant_differentiableAt {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) : DifferentiableAt ℝ (rieszConstant N) alpha := by
  have hnum : DifferentiableAt ℝ (fun a : ℝ => Real.Gamma (((N : ℝ) - a) / 2)) alpha := by
    simpa only [Function.comp_def] using
      DifferentiableAt.comp (𝕜 := ℝ) (g := Real.Gamma)
        (f := fun a : ℝ => ((N : ℝ) - a) / 2) alpha
        (gamma_differentiableAt_pos (by linarith : 0 < ((N : ℝ) - alpha) / 2))
        (by fun_prop : DifferentiableAt ℝ (fun a : ℝ => ((N : ℝ) - a) / 2) alpha)
  have hgam : DifferentiableAt ℝ (fun a : ℝ => Real.Gamma (a / 2)) alpha := by
    simpa only [Function.comp_def] using
      DifferentiableAt.comp (𝕜 := ℝ) (g := Real.Gamma) (f := fun a : ℝ => a / 2) alpha
        (gamma_differentiableAt_pos (half_pos ha))
        (by fun_prop : DifferentiableAt ℝ (fun a : ℝ => a / 2) alpha)
  have hpow : DifferentiableAt ℝ (fun a : ℝ => (2 : ℝ) ^ a) alpha :=
    (Real.hasStrictDerivAt_const_rpow two_pos alpha).hasDerivAt.differentiableAt
  have hden := (hpow.const_mul (Real.pi ^ ((N : ℝ) / 2))).mul hgam
  exact hnum.div hden (mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    (Real.rpow_pos_of_pos two_pos alpha).ne') (Real.Gamma_pos_of_pos (half_pos ha)).ne')

private theorem kernelMassOne_eq {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    kernelMassOne N alpha = rieszConstant N alpha * TfcTf000.AlphaZero.sphereCoefficient N / alpha := by
  calc
    _ = ∫ z, rieszNearKernel N alpha z ∂lebesgue N := by
      rw [rieszNearKernel, integral_indicator measurableSet_ball]
      rfl
    _ = TfcTf000.AlphaZero.kernelMassFactor N alpha := TfcTf000.AlphaZero.rieszNear_integral hN ha haN
    _ = _ := TfcTf000.AlphaZero.kernelMassFactor_eq_rieszConstant hN ha

private theorem decayConstant_continuousOn {N : ℕ} (hN : 1 ≤ N) (d : ℝ) :
    ContinuousOn (fun a => decayConstant N a d) (Ioo (0 : ℝ) (N : ℝ)) := by
  have hc : ContinuousOn (fun a : ℝ => (3 : ℝ) ^ (N : ℝ) *
      (rieszConstant N a * TfcTf000.AlphaZero.sphereCoefficient N / a +
        rieszConstant N a * decayMass N d)) (Ioo (0 : ℝ) (N : ℝ)) := by
    intro a ha
    have hca := (rieszConstant_differentiableAt ha.1 ha.2).continuousAt
    exact (((hca.mul_const _).div continuousAt_id ha.1.ne').add
      (hca.mul_const _)).const_mul _ |>.continuousWithinAt
  apply hc.congr
  intro a ha
  simp only [decayConstant, kernelMassOne_eq hN ha.1 ha.2]

/-- One actual constant for every alpha in a fixed compact original interval.
Its quantification is before rho, its amplitude bound and the evaluation point. -/
theorem densityPotential_uniform_decay {N : ℕ} (hN : 1 ≤ N) {a b d : ℝ}
    (ha : 0 < a) (hbN : b < (N : ℝ)) (hd : (N : ℝ) < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ alpha ∈ Icc a b, ∀ M : ℝ, 0 ≤ M →
      ∀ rho : Profile N, AEStronglyMeasurable rho (lebesgue N) →
        (∀ y, ‖rho y‖ ≤ M * decay d y) → ∀ x : Space N,
          Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) ∧
            ‖densityPotential N alpha rho x‖ ≤ M * C * (1 + ‖x‖) ^ (alpha - (N : ℝ)) := by
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) (N : ℝ) := fun alpha h =>
    ⟨ha.trans_le h.1, h.2.trans_lt hbN⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((decayConstant_continuousOn hN d).mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun alpha halpha M hM rho hrho hbound x => ?_⟩
  obtain ⟨hi, hdecay⟩ := densityPotential_decay hN (hsub halpha).1 (hsub halpha).2 hd hM hrho hbound x
  refine ⟨hi, hdecay.trans ?_⟩
  have hc1 : |decayConstant N alpha d| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC alpha halpha
  have hc : decayConstant N alpha d ≤ max C 0 :=
    (le_abs_self _).trans (hc1.trans (le_max_left _ _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hM) (Real.rpow_nonneg (by positivity) _)

end TfcTf000.NearNewtonRieszDecay
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The literal real weighted radial Banach space

F043 / TF008, weighted-map Section 1. Elements are stored in weighted
coordinates in the closed radial subspace of bounded continuous functions.
`physical sigma V` is the original unweighted physical function. The proved
exhaustive correspondence and weighted supremum identity make this an actual
realization of X_sigma, rather than a new function class or a completeness
premise. No Riesz-map estimate or compactness is asserted here.
-/

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.NearNewtonSpace

/-- Radiality means equality at every pair with equal Euclidean norms. -/
def radialSubmodule (N : ℕ) : Submodule ℝ (Space N →ᵇ ℝ) :=
  Submodule.ofLinearComb {V | ∀ x y : Space N, ‖x‖ = ‖y‖ → V x = V y}
    ⟨0, by intro x y hxy; rfl⟩ (by
      intro V hV W hW a b x y hxy
      change a * V x + b * W x = a * V y + b * W y
      rw [hV x y hxy, hW x y hxy])

/-- Each radial equality is a closed condition in the uniform norm. -/
theorem radialSubmodule_isClosed (N : ℕ) :
    IsClosed (radialSubmodule N : Set (Space N →ᵇ ℝ)) := by
  have heq : (radialSubmodule N : Set (Space N →ᵇ ℝ)) =
      ⋂ x : Space N, ⋂ y : Space N, ⋂ (_h : ‖x‖ = ‖y‖), {V | V x = V y} := by
    ext V
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rfl
  rw [heq]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (continuous_eval_const x) (continuous_eval_const y)

/-- Closedness is proved, so the inherited real normed space is complete. -/
def radialClosedSubmodule (N : ℕ) : ClosedSubmodule ℝ (Space N →ᵇ ℝ) where
  toSubmodule := radialSubmodule N
  isClosed' := radialSubmodule_isClosed N

/-- Weighted-coordinate realization of X_sigma. The physical interpretation
below carries sigma; the coordinate space is the same closed radial space. -/
abbrev WeightedRadial (N : ℕ) (_sigma : ℝ) : Type := radialClosedSubmodule N

instance weightedRadial_normedAddCommGroup (N : ℕ) (sigma : ℝ) :
    NormedAddCommGroup (WeightedRadial N sigma) :=
  Submodule.normedAddCommGroup (radialClosedSubmodule N).toSubmodule

instance weightedRadial_normedSpace (N : ℕ) (sigma : ℝ) :
    NormedSpace ℝ (WeightedRadial N sigma) :=
  Submodule.normedSpace (radialClosedSubmodule N).toSubmodule

instance weightedRadial_complete (N : ℕ) (sigma : ℝ) :
    CompleteSpace (WeightedRadial N sigma) := by
  unfold WeightedRadial
  infer_instance

/-- The exact positive source weight. No restriction on sigma is needed for
this representation; the original strict sigma interval is paid later. -/
def weight {N : ℕ} (sigma : ℝ) (x : Space N) : ℝ := (1 + ‖x‖) ^ sigma

theorem weight_pos {N : ℕ} (sigma : ℝ) (x : Space N) : 0 < weight sigma x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem weight_continuous {N : ℕ} (sigma : ℝ) :
    Continuous (weight (N := N) sigma) := by
  exact (continuous_const.add continuous_norm).rpow_const (fun x =>
    Or.inl (show (1 : ℝ) + ‖x‖ ≠ 0 from (by positivity)))

/-- Decode the actual original physical function from weighted coordinates. -/
def physical {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma) : Profile N :=
  fun x => (V : Space N →ᵇ ℝ) x / weight sigma x

theorem physical_continuous {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma) :
    Continuous (physical sigma V) :=
  (V : Space N →ᵇ ℝ).continuous.div (weight_continuous sigma)
    (fun x => (weight_pos sigma x).ne')

theorem physical_radial {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    {x y : Space N} (hxy : ‖x‖ = ‖y‖) : physical sigma V x = physical sigma V y := by
  have hV : (V : Space N →ᵇ ℝ) x = (V : Space N →ᵇ ℝ) y := V.property x y hxy
  simp only [physical, weight, hxy, hV]

theorem weight_mul_physical {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : weight sigma x * physical sigma V x = (V : Space N →ᵇ ℝ) x := by
  dsimp only [physical]
  rw [mul_comm (weight sigma x), div_mul_cancel₀ _ (weight_pos sigma x).ne']

theorem weight_mul_abs_physical {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : weight sigma x * |physical sigma V x| = |(V : Space N →ᵇ ℝ) x| := by
  simpa only [abs_mul, abs_of_pos (weight_pos sigma x)] using
    congrArg abs (weight_mul_physical sigma V x)

theorem physical_injective {N : ℕ} (sigma : ℝ) :
    Function.Injective (physical (N := N) sigma) := by
  intro V W hVW
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  rw [← weight_mul_physical sigma V x, ← weight_mul_physical sigma W x, congrFun hVW x]

/-- The inherited coordinate norm is exactly the original weighted supremum. -/
theorem norm_eq_weighted_iSup {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma) :
    ‖V‖ = ⨆ x : Space N, weight sigma x * |physical sigma V x| := by
  change ‖(V : Space N →ᵇ ℝ)‖ = _
  rw [BoundedContinuousFunction.norm_eq_iSup_norm]
  congr 1
  funext x
  rw [Real.norm_eq_abs, weight_mul_abs_physical]

theorem weighted_abs_le_norm {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : weight sigma x * |physical sigma V x| ≤ ‖V‖ := by
  rw [weight_mul_abs_physical]
  exact (V : Space N →ᵇ ℝ).norm_coe_le_norm x

theorem norm_le_iff_weighted {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    {C : ℝ} (hC : 0 ≤ C) :
    ‖V‖ ≤ C ↔ ∀ x : Space N, weight sigma x * |physical sigma V x| ≤ C := by
  change ‖(V : Space N →ᵇ ℝ)‖ ≤ C ↔ _
  rw [BoundedContinuousFunction.norm_le hC]
  simp only [Real.norm_eq_abs, weight_mul_abs_physical]

/-- The literal continuous radial finite-weight input class. -/
def PhysicalClass {N : ℕ} (sigma : ℝ) (f : Profile N) : Prop :=
  Continuous f ∧ (∀ x y : Space N, ‖x‖ = ‖y‖ → f x = f y) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space N, weight sigma x * |f x| ≤ C

/-- Every source physical function is represented; no closure/approximability
or differentiability requirement is added to it. -/
def ofPhysical {N : ℕ} (sigma : ℝ) (f : Profile N)
    (hf : Continuous f) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → f x = f y)
    (C : ℝ) (hC : ∀ x : Space N, weight sigma x * |f x| ≤ C) : WeightedRadial N sigma :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => weight sigma x * f x)
    ((weight_continuous sigma).mul hf) C (fun x => by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos sigma x)] using hC x),
    by
      intro x y hxy
      change weight sigma x * f x = weight sigma y * f y
      simp only [weight, hxy, hr x y hxy]⟩

theorem physical_ofPhysical {N : ℕ} (sigma : ℝ) (f : Profile N)
    (hf : Continuous f) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → f x = f y)
    (C : ℝ) (hC : ∀ x : Space N, weight sigma x * |f x| ≤ C) :
    physical sigma (ofPhysical sigma f hf hr C hC) = f := by
  funext x
  change weight sigma x * f x / weight sigma x = f x
  rw [mul_div_cancel_left₀ _ (weight_pos sigma x).ne']

theorem exists_physical_iff {N : ℕ} (sigma : ℝ) (f : Profile N) :
    (∃ V : WeightedRadial N sigma, physical sigma V = f) ↔ PhysicalClass sigma f := by
  constructor
  · rintro ⟨V, rfl⟩
    exact ⟨physical_continuous sigma V, fun x y hxy => physical_radial sigma V hxy,
      ‖V‖, norm_nonneg V, weighted_abs_le_norm sigma V⟩
  · rintro ⟨hf, hr, C, hC0, hC⟩
    exact ⟨ofPhysical sigma f hf hr C hC, physical_ofPhysical sigma f hf hr C hC⟩

/-- The usual source decay bound follows from the actual Banach norm. -/
theorem physical_abs_le_rpow {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : |physical sigma V x| ≤ ‖V‖ * (1 + ‖x‖) ^ (-sigma) := by
  have hx := div_le_div_of_nonneg_right ((V : Space N →ᵇ ℝ).norm_coe_le_norm x)
    (weight_pos sigma x).le
  change |(V : Space N →ᵇ ℝ) x / weight sigma x| ≤
    ‖(V : Space N →ᵇ ℝ)‖ * (1 + ‖x‖) ^ (-sigma)
  calc
    _ = |(V : Space N →ᵇ ℝ) x| / weight sigma x := by
      rw [abs_div, abs_of_pos (weight_pos sigma x)]
    _ ≤ ‖(V : Space N →ᵇ ℝ)‖ / weight sigma x := by
      simpa only [Real.norm_eq_abs] using hx
    _ = _ := by
      rw [weight, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), div_eq_mul_inv]

@[simp] theorem physical_zero {N : ℕ} (sigma : ℝ) :
    physical (N := N) sigma (0 : WeightedRadial N sigma) = 0 := by
  funext x
  change 0 / weight sigma x = 0
  exact zero_div _

@[simp] theorem physical_add {N : ℕ} (sigma : ℝ) (V W : WeightedRadial N sigma) :
    physical sigma (V + W) = physical sigma V + physical sigma W := by
  funext x
  change ((V : Space N →ᵇ ℝ) x + (W : Space N →ᵇ ℝ) x) / weight sigma x = _
  exact add_div _ _ _

@[simp] theorem physical_smul {N : ℕ} (sigma : ℝ) (c : ℝ) (V : WeightedRadial N sigma) :
    physical sigma (c • V) = c • physical sigma V := by
  funext x
  change (c * (V : Space N →ᵇ ℝ) x) / weight sigma x = c * _
  exact mul_div_assoc _ _ _

end TfcTf000.NearNewtonSpace
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The literal bounded weighted radial Riesz operator

F043 / TF008, weighted-map Section 2, the fixed-alpha part of (2.3).
The operator is the original signed Gamma convolution, not a proposed
bounded operator supplied as input. Its physical continuity, radiality,
finite weighted norm, linearity and operator bound are proved. Input d>N
and sigma+alpha<=N are the fixed source weight conditions. No parameter
continuity, compactness, inverse or ground-state capture is asserted here.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction Pointwise

namespace TfcTf000.NearNewtonRieszMap

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonRieszDecay TfcTf000.SmallSetInteraction

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- Orthogonal invariance includes the unchanged zero-origin representative. -/
theorem kernel_isometry {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (e : Space N ≃ₗᵢ[ℝ] Space N) (x : Space N) :
    rieszKernel N alpha (e x) = rieszKernel N alpha x := by
  rw [rieszKernel_eq_norm_rpow haN]
  simp only [e.norm_map]

/-- Radiality follows from the actual orthogonal change of Lebesgue variables. -/
theorem densityPotential_isometry {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (rho : Profile N) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → rho x = rho y)
    (e : Space N ≃ₗᵢ[ℝ] Space N) (x : Space N) :
    densityPotential N alpha rho (e x) = densityPotential N alpha rho x := by
  have he : MeasurePreserving e (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact e.measurePreserving
  unfold densityPotential
  rw [← he.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun y => rieszKernel N alpha (e x - y) * rho y)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change rieszKernel N alpha (e x - e y) * rho (e y) =
      rieszKernel N alpha (x - y) * rho y
    rw [← e.map_sub, kernel_isometry haN e, hr (e y) y (e.norm_map y)])

theorem densityPotential_radial {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (rho : Profile N) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → rho x = rho y)
    {x y : Space N} (hxy : ‖x‖ = ‖y‖) :
    densityPotential N alpha rho x = densityPotential N alpha rho y := by
  let e : Space N ≃ₗᵢ[ℝ] Space N := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have he : e x = y := Submodule.reflection_sub hxy
  calc
    _ = densityPotential N alpha rho (e x) := (densityPotential_isometry haN rho hr e x).symm
    _ = _ := by rw [he]

private theorem physical_envelope {N : ℕ} {d : ℝ} (H : WeightedRadial N d) :
    ∀ y, ‖physical d H y‖ ≤ ‖H‖ * decay d y := by
  intro y
  simpa only [Real.norm_eq_abs, decay] using physical_abs_le_rpow d H y

/-- All rows are integrable for every actual weighted input. -/
theorem row_integrable {N : ℕ} (hN : 1 ≤ N) {alpha d : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (H : WeightedRadial N d) (x : Space N) :
    Integrable (fun y => rieszKernel N alpha (x - y) * physical d H y) (lebesgue N) :=
  (densityPotential_decay hN ha haN hd (norm_nonneg H)
    (physical_continuous d H).aestronglyMeasurable (physical_envelope H) x).1

/-- The existing local-bound continuity theorem applies with a bound derived
from the actual weighted norm, not a separate density regularity premise. -/
theorem potential_continuous {N : ℕ} (hN : 1 ≤ N) {alpha d : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (H : WeightedRadial N d) : Continuous (densityPotential N alpha (physical d H)) := by
  have hd0 : 0 < d := (show (0 : ℝ) ≤ N by positivity).trans_lt hd
  have hL : Integrable (physical d H) (lebesgue N) :=
    density_integrable hN hd (physical_continuous d H).aestronglyMeasurable (physical_envelope H)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply TfcTf000.PotentialRegularity.densityPotential_continuousAt hN ha haN hL
  refine ⟨1, zero_lt_one, ‖H‖, norm_nonneg H, Eventually.of_forall (fun y _ => ?_)⟩
  exact (physical_envelope H y).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (decay_le_one hd0.le y) (norm_nonneg H))

/-- The sharp source decay pays the finite sigma-weight norm directly. -/
theorem potential_weighted_bound {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) (x : Space N) :
    weight sigma x * |densityPotential N alpha (physical d H) x| ≤
      decayConstant N alpha d * ‖H‖ := by
  have hdecay := (densityPotential_decay hN ha haN hd (norm_nonneg H)
    (physical_continuous d H).aestronglyMeasurable (physical_envelope H) x).2
  rw [Real.norm_eq_abs] at hdecay
  have hscale : weight sigma x * (1 + ‖x‖) ^ (alpha - (N : ℝ)) ≤ 1 := by
    unfold weight
    rw [← Real.rpow_add (by positivity : 0 < (1 : ℝ) + ‖x‖)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
  calc
    _ ≤ weight sigma x * (‖H‖ * decayConstant N alpha d *
        (1 + ‖x‖) ^ (alpha - (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hdecay (weight_pos sigma x).le
    _ = (decayConstant N alpha d * ‖H‖) *
        (weight sigma x * (1 + ‖x‖) ^ (alpha - (N : ℝ))) := by ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (decayConstant_nonneg ha haN) (norm_nonneg H))

/-- Encode the original Gamma convolution after paying all source-class inputs. -/
def rieszOutput {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) : WeightedRadial N sigma :=
  ofPhysical sigma (densityPotential N alpha (physical d H))
    (potential_continuous hN ha haN hd H)
    (fun x y hxy => densityPotential_radial haN (physical d H)
      (fun x y h => physical_radial d H h) hxy)
    (decayConstant N alpha d * ‖H‖) (potential_weighted_bound hN ha haN hd hσ H)

theorem physical_rieszOutput {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) :
    physical sigma (rieszOutput hN ha haN hd hσ H) = densityPotential N alpha (physical d H) :=
  physical_ofPhysical _ _ _ _ _ _

theorem rieszOutput_norm_le {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) :
    ‖rieszOutput hN ha haN hd hσ H‖ ≤ decayConstant N alpha d * ‖H‖ := by
  apply (norm_le_iff_weighted sigma _
    (mul_nonneg (decayConstant_nonneg ha haN) (norm_nonneg H))).mpr
  intro x
  rw [physical_rieszOutput]
  exact potential_weighted_bound hN ha haN hd hσ H x

private def rieszLinearMap {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) : WeightedRadial N d →ₗ[ℝ] WeightedRadial N sigma where
  toFun := rieszOutput hN ha haN hd hσ
  map_add' H J := by
    apply physical_injective sigma
    rw [physical_add sigma (rieszOutput hN ha haN hd hσ H) (rieszOutput hN ha haN hd hσ J),
      physical_rieszOutput hN ha haN hd hσ (H + J),
      physical_rieszOutput hN ha haN hd hσ H, physical_rieszOutput hN ha haN hd hσ J]
    funext x
    change densityPotential N alpha (physical d (H + J)) x =
      densityPotential N alpha (physical d H) x + densityPotential N alpha (physical d J) x
    unfold densityPotential
    rw [show (fun y => rieszKernel N alpha (x - y) * physical d (H + J) y) =
        (fun y => rieszKernel N alpha (x - y) * physical d H y) +
          (fun y => rieszKernel N alpha (x - y) * physical d J y) from by
      funext y
      simp only [physical_add, Pi.add_apply, mul_add]]
    exact integral_add (row_integrable hN ha haN hd H x) (row_integrable hN ha haN hd J x)
  map_smul' c H := by
    apply physical_injective sigma
    simp only [RingHom.id_apply]
    rw [physical_smul sigma c (rieszOutput hN ha haN hd hσ H),
      physical_rieszOutput hN ha haN hd hσ (c • H), physical_rieszOutput hN ha haN hd hσ H]
    funext x
    change (∫ y, rieszKernel N alpha (x - y) * physical d (c • H) y ∂lebesgue N) =
      c * (∫ y, rieszKernel N alpha (x - y) * physical d H y ∂lebesgue N)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      simp only [physical_smul, Pi.smul_apply, smul_eq_mul]
      ring)

/-- The actual bounded real linear source operator X_d -> X_sigma. -/
def rieszMap {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) : WeightedRadial N d →L[ℝ] WeightedRadial N sigma :=
  (rieszLinearMap hN ha haN hd hσ).mkContinuous (decayConstant N alpha d)
    (rieszOutput_norm_le hN ha haN hd hσ)

theorem physical_rieszMap {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) :
    physical sigma (rieszMap hN ha haN hd hσ H) = densityPotential N alpha (physical d H) :=
  physical_rieszOutput hN ha haN hd hσ H

theorem rieszMap_norm_le {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) : ‖rieszMap hN ha haN hd hσ‖ ≤ decayConstant N alpha d :=
  (rieszLinearMap hN ha haN hd hσ).mkContinuous_norm_le
    (decayConstant_nonneg ha haN) (rieszOutput_norm_le hN ha haN hd hσ)

end TfcTf000.NearNewtonRieszMap
end
end
