import Conjectures.Tfc.Tf001.PotentialRegularity
import Conjectures.Tfc.Tf010.AlphaZeroPolar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
