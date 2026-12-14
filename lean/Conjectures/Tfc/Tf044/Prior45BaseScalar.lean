import Conjectures.Tfc.Tf000.Covariance
import Conjectures.Tfc.Tf000.UniversalIntegrability
import Conjectures.Tfc.Tf001.PotentialRegularity
import Conjectures.Tfc.Tf004.OriginalInverse
import Conjectures.Tfc.Tf039.AlphaZeroPolar
import Mathlib

-- Adapted from Goldbach Proofs Tf045.BaseScalar (Apache-2.0).
section Prior45BaseScalar
section PartChartRiesz
/- Extracted from Goldbach Proofs Tf008.Pack01 §4, Pack05 §3,
   Pack07 §4 and Pack09 §4 (Apache-2.0), ported from the TFC reference
   243c7a8980cd5688cb28803d8a461ec88d290945. The unrelated AlphaZero,
   P2Mass and Newton-specific declarations have been omitted. -/
noncomputable section
section S04
/-!
# The literal real weighted radial Banach space

F043 / TF008, weighted-map Section 1. Elements are stored in weighted
coordinates in the closed radial subspace of bounded continuous functions.
`physical sigma V` is the original unweighted physical function. The proved
exhaustive correspondence and weighted supremum identity make this an actual
realization of X_sigma, rather than a new function class or a completeness
premise. No Riesz-map estimate or compactness is asserted here.
-/


open Set Filter
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.Sub45NearNewtonSpace

/-- Radiality means equality at every pair with equal Euclidean norms. -/
def radialSubmodule (N : ℕ) : Submodule ℝ (Space N →ᵇ ℝ) :=
  { carrier := {V | ∀ x y : Space N, ‖x‖ = ‖y‖ → V x = V y},
    zero_mem' := by intro x y hxy; rfl, add_mem' := by
      intro V W hV hW x y hxy
      change V x + W x = V y + W y
      rw [hV x y hxy, hW x y hxy],
    smul_mem' := by
      intro c V hV x y hxy
      change c * V x = c * V y
      rw [hV x y hxy] }

/-- Each radial equality is a closed condition in the uniform norm. -/
theorem radialSubmodule_isClosed (N : ℕ) :
    IsClosed (radialSubmodule N : Set (Space N →ᵇ ℝ)) := by
  have heq : (radialSubmodule N : Set (Space N →ᵇ ℝ)) =
      ⋂ x : Space N, ⋂ y : Space N, ⋂ (_h : ‖x‖ = ‖y‖), {V | V x = V y} := by
    ext V
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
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

theorem physical_zero {N : ℕ} (sigma : ℝ) :
    physical (N := N) sigma (0 : WeightedRadial N sigma) = 0 := by
  funext x
  change 0 / weight sigma x = 0
  exact zero_div _

theorem physical_add {N : ℕ} (sigma : ℝ) (V W : WeightedRadial N sigma) :
    physical sigma (V + W) = physical sigma V + physical sigma W := by
  funext x
  change ((V : Space N →ᵇ ℝ) x + (W : Space N →ᵇ ℝ) x) / weight sigma x = _
  exact add_div _ _ _

theorem physical_smul {N : ℕ} (sigma : ℝ) (c : ℝ) (V : WeightedRadial N sigma) :
    physical sigma (c • V) = c • physical sigma V := by
  funext x
  change (c * (V : Space N →ᵇ ℝ) x) / weight sigma x = c * _
  exact mul_div_assoc _ _ _

end TfcTf000.Sub45NearNewtonSpace
end S04
section S03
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


open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.Sub45NearNewtonRieszDecay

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
  let : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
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
    (hM : 0 ≤ M) (_hK : 0 ≤ K) (hr : 0 < r) {rho : Profile N}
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
          M * rieszConstant N alpha * r ^ (alpha - (N : ℝ)) * decayMass N d := add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hM)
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

end TfcTf000.Sub45NearNewtonRieszDecay
end S03
section S04
/-!
# The literal bounded weighted radial Riesz operator

F043 / TF008, weighted-map Section 2, the fixed-alpha part of (2.3).
The operator is the original signed Gamma convolution, not a proposed
bounded operator supplied as input. Its physical continuity, radiality,
finite weighted norm, linearity and operator bound are proved. Input d>N
and sigma+alpha<=N are the fixed source weight conditions. No parameter
continuity, compactness, inverse or ground-state capture is asserted here.
-/


open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction Pointwise

namespace TfcTf000.Sub45NearNewtonRieszMap

open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonRieszDecay TfcTf000.SmallSetInteraction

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
    (fun _ _ hxy => densityPotential_radial haN (physical d H)
      (fun _ _ h => physical_radial d H h) hxy)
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

end TfcTf000.Sub45NearNewtonRieszMap
end S04
section S04
/-!
# Compactness of the original weighted radial Gamma convolution

F043 / TF008, weighted-map Section 4. The source smoothing proof applies
to any common density envelope d>N and strict output weight sigma+alpha<N.
The signed Nemytskii derivative already supplies such an input exponent.
All local equicontinuity and uniform weighted tails are derived from the
actual kernel. A finite Ascoli discretization yields total boundedness in
the literal weighted supremum norm. No compactness premise is inserted.
-/


open MeasureTheory Set Filter Metric
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.Sub45NearNewtonRieszCompact

open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonRieszDecay TfcTf000.Sub45NearNewtonRieszMap
open TfcTf000.PotentialRegularity TfcTf000.SmallSetInteraction

private theorem unit_envelope {N : ℕ} {d : ℝ} (H : WeightedRadial N d) (hH : ‖H‖ ≤ 1) :
    ∀ y, ‖physical d H y‖ ≤ decay d y := by
  intro y
  have hb := physical_abs_le_rpow d H y
  rw [← Real.norm_eq_abs, ← decay] at hb
  exact hb.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hH (decay_pos d y).le)

private theorem clipped_difference_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha d delta : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hd : (N : ℝ) < d) (hdelta : 0 < delta) (x x0 : Space N) :
    Integrable (fun y => ‖clippedKernel N alpha delta (x - y) -
      clippedKernel N alpha delta (x0 - y)‖ * decay d y) (lebesgue N) := by
  have hL := decay_integrable hN hd
  apply ((clippedPotential_row_integrable ha haN hdelta hL x).sub
    (clippedPotential_row_integrable ha haN hdelta hL x0)).norm.congr
  exact Eventually.of_forall (fun y => by
    change ‖clippedKernel N alpha delta (x - y) * decay d y -
      clippedKernel N alpha delta (x0 - y) * decay d y‖ = _
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (decay_pos d y).le])

/-- The fixed envelope gives a common clipped-kernel difference modulus,
without a continuity modulus or regularity assumption on varying inputs. -/
private theorem clipped_difference_continuous {N : ℕ} (hN : 1 ≤ N)
    {alpha d delta : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hd : (N : ℝ) < d) (hdelta : 0 < delta) (x0 : Space N) :
    Continuous (fun x : Space N => ∫ y, ‖clippedKernel N alpha delta (x - y) -
      clippedKernel N alpha delta (x0 - y)‖ * decay d y ∂lebesgue N) := by
  have hK := clippedKernel_continuous (N := N) (alpha := alpha) hdelta
  apply continuous_of_dominated
  · intro x
    exact (((hK.comp (continuous_const.sub continuous_id)).sub
      (hK.comp (continuous_const.sub continuous_id))).norm.mul
      (decay_continuous d)).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall (fun y => by
      rw [norm_mul, norm_norm, Real.norm_of_nonneg (decay_pos d y).le]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
        (clippedKernel_norm_le ha haN hdelta (x - y))
        (clippedKernel_norm_le ha haN hdelta (x0 - y)))) (decay_pos d y).le)
  · exact (decay_integrable hN hd).const_mul
      (rieszConstant N alpha * delta ^ (alpha - (N : ℝ)) +
        rieszConstant N alpha * delta ^ (alpha - (N : ℝ)))
  · exact Eventually.of_forall (fun y =>
      ((hK.comp (continuous_id.sub continuous_const)).sub continuous_const).norm.mul_const
        (decay d y))

private theorem potential_unit_equicontinuity {N : ℕ} (hN : 1 ≤ N)
    {alpha d : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (x0 : Space N) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ x : Space N, dist x x0 < eta →
      ∀ H : WeightedRadial N d, ‖H‖ ≤ 1 →
        dist (densityPotential N alpha (physical d H) x)
          (densityPotential N alpha (physical d H) x0) < epsilon := by
  have hecont : ContinuousAt (fun delta : ℝ => delta ^ alpha * kernelMassOne N alpha) 0 :=
    ((Real.continuous_rpow_const ha.le).mul_const (kernelMassOne N alpha)).continuousAt
  obtain ⟨t, ht, hsmall⟩ := Metric.continuousAt_iff.mp hecont
    (epsilon / 3) (by linarith)
  let delta : ℝ := min (1 / 4) (t / 2)
  have hdelta : 0 < delta := lt_min (by norm_num) (half_pos ht)
  have hdelta1 : delta ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have herr : delta ^ alpha * kernelMassOne N alpha < epsilon / 3 := by
    have hdt : dist delta (0 : ℝ) < t := by
      rw [dist_zero_right, Real.norm_of_nonneg hdelta.le]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hnonneg := mul_nonneg (Real.rpow_nonneg hdelta.le alpha) (kernelMassOne_nonneg ha haN)
    simpa only [Real.zero_rpow ha.ne', zero_mul, dist_zero_right,
      Real.norm_of_nonneg hnonneg] using hsmall hdt
  let D : Profile N := fun x => ∫ y, ‖clippedKernel N alpha delta (x - y) -
    clippedKernel N alpha delta (x0 - y)‖ * decay d y ∂lebesgue N
  have hD : Continuous D := clipped_difference_continuous hN ha haN hd hdelta x0
  have hD0 : D x0 = 0 := by simp only [D, sub_self, norm_zero, zero_mul, integral_zero]
  have hDnonneg : ∀ x, 0 ≤ D x := fun x =>
    integral_nonneg (fun y => mul_nonneg (norm_nonneg _) (decay_pos d y).le)
  obtain ⟨eta, heta, hmod⟩ := Metric.continuousAt_iff.mp (hD.continuousAt (x := x0))
    (epsilon / 3) (by linarith)
  refine ⟨eta, heta, fun x hx H hH => ?_⟩
  have henv := unit_envelope H hH
  have hL : Integrable (physical d H) (lebesgue N) :=
    density_integrable (M := 1) hN hd (physical_continuous d H).aestronglyMeasurable
      (by simpa only [one_mul] using henv)
  have hd0 : 0 < d := (show (0 : ℝ) ≤ N by positivity).trans_lt hd
  have hglobal : ∀ y, ‖physical d H y‖ ≤ 1 := fun y =>
    (henv y).trans (decay_le_one hd0.le y)
  have hclip : ∀ z : Space N,
      dist (densityPotential N alpha (physical d H) z)
        (clippedPotential N alpha delta (physical d H) z) ≤ delta ^ alpha * kernelMassOne N alpha := by
    intro z
    have hb : ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball z 1 → ‖physical d H y‖ ≤ (1 : ℝ) :=
      Eventually.of_forall (fun y _ => hglobal y)
    simpa only [dist_eq_norm, one_mul] using
      (densityPotential_clipped_error hN ha haN hL zero_lt_one zero_le_one hb
        hdelta hdelta1 (x := z) (by simp)).2
  have hmid : dist (clippedPotential N alpha delta (physical d H) x)
      (clippedPotential N alpha delta (physical d H) x0) ≤ D x := by
    rw [dist_eq_norm]
    have hid : clippedPotential N alpha delta (physical d H) x -
        clippedPotential N alpha delta (physical d H) x0 =
      ∫ y, (clippedKernel N alpha delta (x - y) - clippedKernel N alpha delta (x0 - y)) *
        physical d H y ∂lebesgue N := by
      simp only [clippedPotential]
      rw [← integral_sub (clippedPotential_row_integrable ha haN hdelta hL x)
        (clippedPotential_row_integrable ha haN hdelta hL x0)]
      apply integral_congr_ae
      exact Eventually.of_forall (fun _ => (sub_mul _ _ _).symm)
    rw [hid]
    exact norm_integral_le_of_norm_le (clipped_difference_integrable hN ha haN hd hdelta x x0)
      (Eventually.of_forall (fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (henv y) (norm_nonneg _)))
  have hDx : D x < epsilon / 3 := by
    simpa only [hD0, dist_zero_right, Real.norm_of_nonneg (hDnonneg x)] using hmod hx
  calc
    _ ≤ dist (densityPotential N alpha (physical d H) x)
        (clippedPotential N alpha delta (physical d H) x) +
      dist (clippedPotential N alpha delta (physical d H) x)
        (densityPotential N alpha (physical d H) x0) := dist_triangle _ _ _
    _ ≤ dist (densityPotential N alpha (physical d H) x)
        (clippedPotential N alpha delta (physical d H) x) +
      (dist (clippedPotential N alpha delta (physical d H) x)
        (clippedPotential N alpha delta (physical d H) x0) +
      dist (clippedPotential N alpha delta (physical d H) x0)
        (densityPotential N alpha (physical d H) x0)) := add_le_add le_rfl (dist_triangle _ _ _)
    _ < epsilon / 3 + (epsilon / 3 + epsilon / 3) := add_lt_add
      ((hclip x).trans_lt herr) (add_lt_add (hmid.trans_lt hDx)
        (by simpa only [dist_comm] using (hclip x0).trans_lt herr))
    _ = epsilon := by ring

private theorem potential_unit_bound {N : ℕ} (hN : 1 ≤ N) {alpha d : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (H : WeightedRadial N d) (hH : ‖H‖ ≤ 1) (x : Space N) :
    |densityPotential N alpha (physical d H) x| ≤ decayConstant N alpha d := by
  have hb := (densityPotential_decay hN ha haN hd zero_le_one
    (physical_continuous d H).aestronglyMeasurable
    (by simpa only [one_mul] using unit_envelope H hH) x).2
  rw [one_mul, Real.norm_eq_abs] at hb
  have hpow : (1 + ‖x‖) ^ (alpha - (N : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x])
      (sub_nonpos.mpr haN.le)
  have hm := mul_le_mul_of_nonneg_left hpow (decayConstant_nonneg (d := d) ha haN)
  exact hb.trans (by simpa only [mul_one] using hm)

private theorem coordinate_unit_equicontinuity {N : ℕ} (hN : 1 ≤ N)
    {alpha d sigma : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (x0 : Space N) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ H : WeightedRadial N d, ‖H‖ ≤ 1 → ∀ x : Space N,
      dist x x0 < eta → dist ((rieszMap hN ha haN hd hσ H : Space N →ᵇ ℝ) x)
        ((rieszMap hN ha haN hd hσ H : Space N →ᵇ ℝ) x0) < epsilon := by
  let C : ℝ := decayConstant N alpha d
  let w : ℝ := weight sigma x0
  have hC : 0 ≤ C := decayConstant_nonneg ha haN
  have hw : 0 ≤ w := (weight_pos sigma x0).le
  obtain ⟨eta1, heta1, hpot⟩ := potential_unit_equicontinuity hN ha haN hd x0
    (epsilon := (epsilon / 2) / (w + 1)) (by positivity)
  obtain ⟨eta2, heta2, hweight⟩ := Metric.continuousAt_iff.mp
    ((weight_continuous sigma).continuousAt (x := x0))
    ((epsilon / 2) / (C + 1)) (by positivity)
  refine ⟨min eta1 eta2, lt_min heta1 heta2, fun H hH x hx => ?_⟩
  have hp := hpot x (hx.trans_le (min_le_left _ _)) H hH
  have hwx := hweight (hx.trans_le (min_le_right _ _))
  rw [dist_eq_norm, Real.norm_eq_abs] at hp hwx
  have hpc : |densityPotential N alpha (physical d H) x| ≤ C := potential_unit_bound hN ha haN hd H hH x
  have hwprod : |weight sigma x - w| * C < epsilon / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hwx
    nlinarith [abs_nonneg (weight sigma x - w)]
  have hpprod : w * |densityPotential N alpha (physical d H) x -
      densityPotential N alpha (physical d H) x0| < epsilon / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < w + 1)).mp hp
    nlinarith [abs_nonneg (densityPotential N alpha (physical d H) x -
      densityPotential N alpha (physical d H) x0)]
  change dist ((rieszMap hN ha haN hd hσ H : Space N →ᵇ ℝ) x)
    ((rieszMap hN ha haN hd hσ H : Space N →ᵇ ℝ) x0) < epsilon
  rw [dist_eq_norm, Real.norm_eq_abs, ← weight_mul_physical sigma _ x,
    ← weight_mul_physical sigma _ x0, physical_rieszMap]
  calc
    _ ≤ |weight sigma x - w| * |densityPotential N alpha (physical d H) x| +
        w * |densityPotential N alpha (physical d H) x - densityPotential N alpha (physical d H) x0| := by
      have h := abs_add_le ((weight sigma x - w) * densityPotential N alpha (physical d H) x)
        (w * (densityPotential N alpha (physical d H) x - densityPotential N alpha (physical d H) x0))
      rw [show (weight sigma x - w) * densityPotential N alpha (physical d H) x +
        w * (densityPotential N alpha (physical d H) x - densityPotential N alpha (physical d H) x0) =
        weight sigma x * densityPotential N alpha (physical d H) x -
          w * densityPotential N alpha (physical d H) x0 by ring] at h
      simpa only [abs_mul, abs_of_nonneg hw] using h
    _ ≤ |weight sigma x - w| * C +
        w * |densityPotential N alpha (physical d H) x - densityPotential N alpha (physical d H) x0| := add_le_add (mul_le_mul_of_nonneg_left hpc (abs_nonneg _)) le_rfl
    _ < epsilon / 2 + epsilon / 2 := add_lt_add hwprod hpprod
    _ = epsilon := add_halves epsilon

/-- Finite Ascoli discretization plus the common tail, in the exact global
uniform norm. This private topology step does not replace the analytic inputs. -/
private theorem totallyBounded_of_local_and_tail {N : ℕ} {A : Set (Space N →ᵇ ℝ)}
    {M : ℝ} (_hM : 0 ≤ M) (hb : ∀ f ∈ A, ‖f‖ ≤ M)
    (hequi : ∀ x0 : Space N, ∀ epsilon > 0, ∃ eta > 0,
      ∀ f ∈ A, ∀ x : Space N, dist x x0 < eta → dist (f x) (f x0) < epsilon)
    (htail : ∀ epsilon > 0, ∃ R > 0, ∀ f ∈ A, ∀ x : Space N,
      R < ‖x‖ → |f x| ≤ epsilon) : TotallyBounded A := by
  classical
  apply Metric.totallyBounded_of_finite_discretization
  intro epsilon hepsilon
  let small : ℝ := epsilon / 8
  have hsmall : 0 < small := by dsimp only [small]; positivity
  obtain ⟨R, hR, htailR⟩ := htail small hsmall
  let K : Set (Space N) := Metric.closedBall 0 R
  choose eta heta hosc using (fun x0 : Space N => hequi x0 small hsmall)
  let U : Space N → Set (Space N) := fun x => Metric.ball x (eta x)
  obtain ⟨points, hpK, hpfin, hpcover⟩ := (isCompact_closedBall (0 : Space N) R).elim_finite_subcover_image
    (b := K) (c := U) (fun _ _ => isOpen_ball)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (heta x)⟩)
  obtain ⟨grid, hgrid, hgfin, hgcover⟩ := finite_cover_balls_of_compact
    (isCompact_Icc : IsCompact (Icc (-M) M)) hsmall
  rcases hpfin.nonempty_fintype with ⟨_⟩
  rcases hgfin.nonempty_fintype with ⟨_⟩
  choose Q hQ using (fun y : Icc (-M) M => show ∃ z ∈ grid, dist (y : ℝ) z < small by
    simpa only [mem_iUnion, mem_ball, exists_prop] using hgcover y.property)
  have hrange : ∀ f : A, ∀ x : Space N, (f : Space N →ᵇ ℝ) x ∈ Icc (-M) M := by
    intro f x
    apply abs_le.mp
    have hf : |(f : Space N →ᵇ ℝ) x| ≤ ‖(f : Space N →ᵇ ℝ)‖ := by
      simpa only [Real.norm_eq_abs] using (f : Space N →ᵇ ℝ).norm_coe_le_norm x
    exact hf.trans (hb f f.property)
  let F : A → points → grid := fun f x =>
    ⟨Q ⟨(f : Space N →ᵇ ℝ) x, hrange f x⟩, (hQ ⟨(f : Space N →ᵇ ℝ) x, hrange f x⟩).1⟩
  have hF : ∀ f : A, ∀ x : points, dist ((f : Space N →ᵇ ℝ) x) (F f x : ℝ) < small :=
    fun f x => (hQ ⟨(f : Space N →ᵇ ℝ) x, hrange f x⟩).2
  refine ⟨points → grid, by infer_instance, F, fun f g hfg => ?_⟩
  apply lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hepsilon).le).mpr ?_)
    (by linarith : epsilon / 2 < epsilon)
  intro x
  by_cases hx : x ∈ K
  · obtain ⟨x', hxp, hxx'⟩ := mem_iUnion₂.mp (hpcover hx)
    let xp : points := ⟨x', hxp⟩
    have heq : (F f xp : ℝ) = (F g xp : ℝ) := congrArg (fun v : points → grid => (v xp : ℝ)) hfg
    have hpoint : dist ((f : Space N →ᵇ ℝ) x') ((g : Space N →ᵇ ℝ) x') < small + small := by
      calc
        _ ≤ dist ((f : Space N →ᵇ ℝ) x') (F f xp : ℝ) +
          dist ((g : Space N →ᵇ ℝ) x') (F f xp : ℝ) := dist_triangle_right _ _ _
        _ = dist ((f : Space N →ᵇ ℝ) x') (F f xp : ℝ) +
          dist ((g : Space N →ᵇ ℝ) x') (F g xp : ℝ) := by rw [heq]
        _ < _ := add_lt_add (hF f xp) (hF g xp)
    have hnear : dist ((f : Space N →ᵇ ℝ) x) ((g : Space N →ᵇ ℝ) x) <
        small + small + (small + small) := by
      exact (dist_triangle4_right _ _ _ _).trans_lt (add_lt_add
        (add_lt_add (hosc x' f f.property x (Metric.mem_ball.mp hxx'))
          (hosc x' g g.property x (Metric.mem_ball.mp hxx'))) hpoint)
    have heqsmall : small + small + (small + small) = epsilon / 2 := by dsimp only [small]; ring
    rw [heqsmall] at hnear
    exact hnear.le
  · have hxR : R < ‖x‖ := by
      have h : ¬ ‖x‖ ≤ R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
      exact lt_of_not_ge h
    calc
      _ ≤ ‖(f : Space N →ᵇ ℝ) x‖ + ‖(g : Space N →ᵇ ℝ) x‖ := by
        rw [dist_eq_norm]
        exact norm_sub_le _ _
      _ ≤ small + small := by
        simpa only [Real.norm_eq_abs] using add_le_add
          (htailR f f.property x hxR) (htailR g g.property x hxR)
      _ ≤ epsilon / 2 := by dsimp only [small]; linarith

/-- The actual Gamma convolution is compact between the literal weighted
radial Banach spaces whenever the original output weight has strict slack. -/
theorem rieszMap_isCompactOperator {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha < (N : ℝ)) :
    IsCompactOperator (rieszMap hN ha haN hd hσ.le) := by
  let Rmap : WeightedRadial N d →L[ℝ] WeightedRadial N sigma :=
    rieszMap hN ha haN hd hσ.le
  let S : Set (WeightedRadial N d) := Metric.closedBall 0 1
  let emb : WeightedRadial N sigma → Space N →ᵇ ℝ := fun V => (V : Space N →ᵇ ℝ)
  let A : Set (Space N →ᵇ ℝ) := (emb ∘ Rmap) '' S
  let C : ℝ := decayConstant N alpha d
  have hC : 0 ≤ C := decayConstant_nonneg ha haN
  have hSnorm : ∀ H ∈ S, ‖H‖ ≤ 1 := by
    intro H hH
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hH
  have hbounded : ∀ f ∈ A, ‖f‖ ≤ C := by
    rintro f ⟨H, hH, rfl⟩
    change ‖Rmap H‖ ≤ C
    calc
      _ ≤ ‖Rmap‖ * ‖H‖ := Rmap.le_opNorm H
      _ ≤ C * ‖H‖ := mul_le_mul_of_nonneg_right (rieszMap_norm_le hN ha haN hd hσ.le) (norm_nonneg H)
      _ ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hSnorm H hH) hC
  have hlocal : ∀ x0 : Space N, ∀ epsilon > 0, ∃ eta > 0,
      ∀ f ∈ A, ∀ x : Space N, dist x x0 < eta → dist (f x) (f x0) < epsilon := by
    intro x0 epsilon hepsilon
    obtain ⟨eta, heta, hmod⟩ := coordinate_unit_equicontinuity hN ha haN hd hσ.le x0 hepsilon
    refine ⟨eta, heta, ?_⟩
    rintro f ⟨H, hH, rfl⟩ x hx
    exact hmod H (hSnorm H hH) x hx
  have htail : ∀ epsilon > 0, ∃ B > 0, ∀ f ∈ A, ∀ x : Space N,
      B < ‖x‖ → |f x| ≤ epsilon := by
    intro epsilon hepsilon
    have hpower : Tendsto (fun r : ℝ => r ^ (sigma + alpha - (N : ℝ))) atTop (𝓝 0) := by
      simpa only [show -((N : ℝ) - sigma - alpha) = sigma + alpha - (N : ℝ) by ring] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < (N : ℝ) - sigma - alpha))
    have hshift : Tendsto (fun r : ℝ => 1 + r) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have hlimit : Tendsto (fun r : ℝ => C * (1 + r) ^ (sigma + alpha - (N : ℝ))) atTop (𝓝 0) :=
      by simpa only [Function.comp_def, mul_zero] using (hpower.comp hshift).const_mul C
    obtain ⟨B0, hB0⟩ := eventually_atTop.mp (hlimit.eventually (eventually_lt_nhds hepsilon))
    let B : ℝ := max B0 0 + 1
    have hB : 0 < B := by dsimp only [B]; linarith [le_max_right B0 0]
    have hBsmall : C * (1 + B) ^ (sigma + alpha - (N : ℝ)) < epsilon :=
      hB0 B (by dsimp only [B]; linarith [le_max_left B0 0])
    refine ⟨B, hB, ?_⟩
    rintro f ⟨H, hH, rfl⟩ x hx
    change |(Rmap H : Space N →ᵇ ℝ) x| ≤ epsilon
    rw [← weight_mul_abs_physical sigma (Rmap H) x]
    change weight sigma x * |physical sigma (rieszMap hN ha haN hd hσ.le H) x| ≤ epsilon
    rw [physical_rieszMap]
    have hdH := (densityPotential_decay hN ha haN hd zero_le_one
      (physical_continuous d H).aestronglyMeasurable
      (by simpa only [one_mul] using unit_envelope H (hSnorm H hH)) x).2
    rw [one_mul, Real.norm_eq_abs] at hdH
    calc
      _ ≤ weight sigma x * (C * (1 + ‖x‖) ^ (alpha - (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hdH (weight_pos sigma x).le
      _ = C * (1 + ‖x‖) ^ (sigma + alpha - (N : ℝ)) := by
        unfold weight
        rw [mul_left_comm, ← Real.rpow_add (by positivity : 0 < (1 : ℝ) + ‖x‖)]
        congr 2; ring
      _ ≤ C * (1 + B) ^ (sigma + alpha - (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith)
          (by linarith) (by linarith)) hC
      _ ≤ epsilon := hBsmall.le
  have htbA : TotallyBounded A := totallyBounded_of_local_and_tail hC hbounded hlocal htail
  have hi : IsUniformInducing emb := (Isometry.of_dist_eq (f := emb) (fun _ _ => rfl)).isUniformInducing
  have htb : TotallyBounded (Rmap '' S) := (totallyBounded_image_iff hi).mp (by
    simpa only [A, image_image, Function.comp_def] using htbA)
  change IsCompactOperator (Rmap : WeightedRadial N d → WeightedRadial N sigma)
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (Rmap : WeightedRadial N d →ₗ[ℝ] WeightedRadial N sigma) zero_lt_one).mpr
  exact htb.closure.isCompact_of_isClosed isClosed_closure

end TfcTf000.Sub45NearNewtonRieszCompact
end S04
end
end PartChartRiesz

section PartChartScalar
/- Extracted from Goldbach Proofs Tf008.Pack20,21,22,23,25,27 (Apache-2.0), ported from the TFC reference
   243c7a8980cd5688cb28803d8a461ec88d290945. Only the scalar and fixed-parameter
   mapping results relevant to TF014 have been retained. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace TfcTf000.Sub45NewtonCompact

open TfcTf000.OriginalPositiveInverse TfcTf000.BoundaryScalar

/-- The fixed source compact level, determined only by the original p and q. -/
def compactLevel (params : Parameters) : ℝ :=
  if params.p = 2 then 1 else boundaryNonlinearity params.p params.q (jumpValue params.p params.q)
end TfcTf000.Sub45NewtonCompact
namespace TfcTf000.Sub45NewtonReaction
open TfcTf000.Sub45NewtonCompact

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse

/-- The exact common lower source level in the three original regimes. -/
def sourceLevel (params : Parameters) : ℝ :=
  if params.p < 2 then 0 else compactLevel params

/-- The actual inverse-branch density on the source interior level ray.
No property is asserted at levels outside that ray. -/
def sourceReaction (params : Parameters) (t : ℝ) : ℝ :=
  if params.p < 2 then branchDensity params.p params.q 0 t
  else if params.p = 2 then (quadraticInverse params.q t) ^ (2 : ℕ)
  else branchDensity params.p params.q (jumpValue params.p params.q) t

/-- The quadratic branch is exactly the power stated in the source proof. -/
theorem sourceReaction_eq_quadratic {params : Parameters} (hp2 : params.p = 2)
    {t : ℝ} (ht : 1 < t) :
    sourceReaction params t = (t - 1) ^ (2 / (params.q - 2)) := by
  have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
  rw [sourceReaction, ite_eq_right hn, ite_eq_left hp2, quadraticInverse,
    max_eq_left (sub_pos.mpr ht).le]
  calc
    _ = (t - 1) ^ ((params.q - 2)⁻¹ * (2 : ℝ)) :=
      (Real.rpow_mul_natCast (sub_pos.mpr ht).le (params.q - 2)⁻¹ 2).symm
    _ = _ := by congr 1; simp only [div_eq_mul_inv]; ring

/-- Every actual source reaction is smooth strictly above its lower level.
The p=2 endpoint need not have a locally Lipschitz derivative. -/
theorem sourceReaction_contDiffAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    ContDiffAt ℝ ∞ (sourceReaction params) t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have ht0 : 0 < t := by simpa only [sourceLevel, ite_eq_left hp2] using ht
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      exact ht0
    have heq : sourceReaction params = branchDensity params.p params.q 0 := by
      funext y
      simp only [sourceReaction, ite_eq_left hp2]
    rw [heq]
    exact branchDensity_contDiffAt (show (0 : ℝ) ≤ 0 from le_rfl)
        (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
        (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p
        (fun s hs => boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs) hb
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, ite_eq_right hn, compactLevel, ite_eq_left hp2] using ht
    have heq : sourceReaction params = (fun y : ℝ => (quadraticInverse params.q y) ^ (2 : ℕ)) := by
      funext y
      simp only [sourceReaction, ite_eq_right hn, ite_eq_left hp2]
    rw [heq]
    exact (quadraticInverse_contDiffAt hp.q_gt_two ht1).pow 2
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, ite_eq_right hn, compactLevel, ite_eq_right (ne_of_gt hp2)] using ht
    have heq : sourceReaction params = branchDensity params.p params.q (jumpValue params.p params.q) := by
      funext y
      simp only [sourceReaction, ite_eq_right hn, ite_eq_right (ne_of_gt hp2)]
    rw [heq]
    exact jump_branchDensity_contDiffAt hp2 hp.q_gt_p hb

/-- The reaction is positive throughout the actual open source level ray. -/
theorem sourceReaction_pos {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) : 0 < sourceReaction params t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have ht0 : 0 < t := by simpa only [sourceLevel, ite_eq_left hp2] using ht
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      exact ht0
    have hs := branchInverse_gt (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
      (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p hb
    simpa only [sourceReaction, ite_eq_left hp2, branchDensity] using
      Real.rpow_pos_of_pos hs params.p
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, ite_eq_right hn, compactLevel, ite_eq_left hp2] using ht
    rw [sourceReaction, ite_eq_right hn, ite_eq_left hp2, quadraticInverse,
      max_eq_left (sub_pos.mpr ht1).le]
    exact pow_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht1) _) 2
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, ite_eq_right hn, compactLevel, ite_eq_right (ne_of_gt hp2)] using ht
    have hL := TfcTf000.Endpoint.jumpValue_pos hp2 hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
        (Ici (jumpValue params.p params.q)) := by
      intro s hs
      exact (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
    have hs := branchInverse_gt (TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p)
      hc hp.q_gt_p hb
    simpa only [sourceReaction, ite_eq_right hn, ite_eq_right (ne_of_gt hp2), branchDensity] using
      Real.rpow_pos_of_pos (hL.trans hs) params.p
end TfcTf000.Sub45NewtonReaction
namespace TfcTf000.Sub45NewtonPrimitive

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.Sub45NewtonCompact TfcTf000.Sub45NewtonReaction

def sourceAmplitude (params : Parameters) (t : ℝ) : ℝ :=
  if params.p < 2 then branchInverse params.p params.q 0 t
  else if params.p = 2 then quadraticInverse params.q t
  else branchInverse params.p params.q (jumpValue params.p params.q) t
theorem sourceReaction_eq_amplitude_power (params : Parameters) (t : ℝ) :
    sourceReaction params t = (sourceAmplitude params t) ^ params.p := by
  by_cases hp2 : params.p < 2
  · simp only [sourceReaction, sourceAmplitude, ite_eq_left hp2, branchDensity]
  · by_cases heq : params.p = 2
    · simp [sourceReaction, sourceAmplitude, heq]
    · simp only [sourceReaction, sourceAmplitude, ite_eq_right hp2, ite_eq_right heq, branchDensity]

/-- The frozen original branch theorems pay the positive amplitude, right
inverse, nondegenerate scalar derivative and smooth inverse above beta. -/
theorem sourceAmplitude_branch_properties {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    0 < sourceAmplitude params t ∧
      boundaryNonlinearity params.p params.q (sourceAmplitude params t) = t ∧
      0 < deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t) ∧
      ContDiffAt ℝ ∞ (sourceAmplitude params) t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q) (Ici 0) :=
      (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      simpa only [sourceLevel, ite_eq_left hp2] using ht
    have hs := branchInverse_gt hm hc hp.q_gt_p hb
    have heq : sourceAmplitude params = branchInverse params.p params.q 0 := by
      funext y
      simp only [sourceAmplitude, ite_eq_left hp2]
    simp only [heq]
    exact ⟨hs, (branchInverse_mem_and_right hm hc hp.q_gt_p hb.le).2,
      boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs,
      branchInverse_contDiffAt (show (0 : ℝ) ≤ 0 from le_rfl) hm hc hp.q_gt_p
        (fun s hs' => boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs') hb⟩
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, ite_eq_right hn, compactLevel, ite_eq_left hp2] using ht
    have hs : 0 < quadraticInverse params.q t := by
      rw [quadraticInverse, max_eq_left (sub_pos.mpr ht1).le]
      exact Real.rpow_pos_of_pos (sub_pos.mpr ht1) _
    have hright : boundaryNonlinearity params.p params.q (quadraticInverse params.q t) = t := by
      rw [hp2, boundaryNonlinearity, quadraticInverse,
        max_eq_left (sub_pos.mpr ht1).le, sub_self, Real.rpow_zero,
        Real.rpow_inv_rpow (sub_pos.mpr ht1).le (sub_pos.mpr hp.q_gt_two).ne']
      ring
    have heq : sourceAmplitude params = quadraticInverse params.q := by
      funext y
      simp only [sourceAmplitude, ite_eq_right hn, ite_eq_left hp2]
    simp only [heq]
    exact ⟨hs, hright, boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs,
      quadraticInverse_contDiffAt hp.q_gt_two ht1⟩
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hL := TfcTf000.Endpoint.jumpValue_pos hp2 hp.q_gt_p
    have hm := TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
        (Ici (jumpValue params.p params.q)) := by
      intro s hs
      exact (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, ite_eq_right hn, compactLevel, ite_eq_right (ne_of_gt hp2)] using ht
    have hs := branchInverse_gt hm hc hp.q_gt_p hb
    have heq : sourceAmplitude params = branchInverse params.p params.q (jumpValue params.p params.q) := by
      funext y
      simp only [sourceAmplitude, ite_eq_right hn, ite_eq_right (ne_of_gt hp2)]
    simp only [heq]
    exact ⟨hL.trans hs, (branchInverse_mem_and_right hm hc hp.q_gt_p hb.le).2,
      TfcTf000.Endpoint.boundary_derivative_pos_on_jump_branch hp2 hp.q_gt_p hs.le,
      jump_branch_contDiffAt hp2 hp.q_gt_p hb⟩

/-- Original inverse continuity includes the actual lower endpoint. -/
theorem sourceAmplitude_continuousOn {params : Parameters} (hp : params.IsAdmissible) :
    ContinuousOn (sourceAmplitude params) (Ici (sourceLevel params)) := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have heq : sourceAmplitude params = branchInverse params.p params.q 0 := by
      funext y; simp only [sourceAmplitude, ite_eq_left hp2]
    rw [heq]
    simpa only [sourceLevel, ite_eq_left hp2, boundary_zero_p_lt_two hp2 hp.q_gt_p] using
      branchInverse_continuousOn (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
        (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have heq : sourceAmplitude params = quadraticInverse params.q := by
      funext y; simp only [sourceAmplitude, ite_eq_right hn, ite_eq_left hp2]
    rw [heq]
    exact (quadraticInverse_continuous hp.q_gt_two).continuousOn
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have heq : sourceAmplitude params = branchInverse params.p params.q (jumpValue params.p params.q) := by
      funext y; simp only [sourceAmplitude, ite_eq_right hn, ite_eq_right (ne_of_gt hp2)]
    rw [heq]
    simpa only [sourceLevel, ite_eq_right hn, compactLevel, ite_eq_right (ne_of_gt hp2)] using
      jump_branch_continuousOn hp2 hp.q_gt_p

/-- The actual amplitude inverse derivative is obtained from its proved
right identity and smoothness; no inverse derivative is prescribed. -/
theorem sourceAmplitude_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourceAmplitude params)
      (deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t))⁻¹ t := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hd := (hs.2.2.2.differentiableAt (by simp)).hasDerivAt
  have hf := (hasDerivAt_boundaryNonlinearity (p := params.p) (q := params.q) hs.1).differentiableAt.hasDerivAt
  have hi : HasDerivAt (fun y : ℝ => y)
      (deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t) *
        deriv (sourceAmplitude params) t) t := by
    apply (hf.comp t hd).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact (sourceAmplitude_branch_properties hp (mem_Ioi.mp hy)).2.1.symm
  have hmul := hi.deriv
  simp only [deriv_id''] at hmul
  apply hd.congr_deriv
  rw [← one_div]
  apply (eq_div_iff hs.2.2.1.ne').mpr
  simpa only [mul_comm] using hmul.symm

/-- The actual reaction derivative follows from the genuine inverse branch. -/
theorem sourceReaction_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourceReaction params)
      (params.p * (sourceAmplitude params t) ^ (params.p - 1) /
        deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t)) t := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hd := (sourceAmplitude_hasDerivAt hp ht).rpow_const (p := params.p) (Or.inl hs.1.ne')
  have hd' : HasDerivAt (fun y : ℝ => (sourceAmplitude params y) ^ params.p)
      (params.p * (sourceAmplitude params t) ^ (params.p - 1) /
        deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t)) t := by
    apply hd.congr_deriv
    simp only [div_eq_mul_inv]
    ring
  exact hd'.congr_of_eventuallyEq
    (Eventually.of_forall (fun y => sourceReaction_eq_amplitude_power params y))
end TfcTf000.Sub45NewtonPrimitive
namespace TfcTf000.Sub45NewtonSourceAsymptotics

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.Sub45NewtonReaction TfcTf000.Sub45NewtonPrimitive

def sourceDensityExponent (params : Parameters) : ℝ := params.p / (2 - params.p)
theorem sourceAmplitude_zero {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    sourceAmplitude params 0 = 0 := by
  have h := branchInverse_left (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
    (show (0 : ℝ) ≤ 0 from le_rfl)
  rw [boundary_zero_p_lt_two hp2 hp.q_gt_p] at h
  simpa only [sourceAmplitude, ite_eq_left hp2] using h

theorem sourceAmplitude_tendsto_zero {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (sourceAmplitude params) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousWithinAt (sourceAmplitude params) (Ici (0 : ℝ)) 0 := by
    simpa only [sourceLevel, ite_eq_left hp2] using
      (sourceAmplitude_continuousOn hp) (sourceLevel params) self_mem_Ici
  have h : Tendsto (sourceAmplitude params) (𝓝[>] 0) (𝓝 (sourceAmplitude params 0)) :=
    hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  simpa only [sourceAmplitude_zero hp hp2] using h

private theorem amplitude_inputs {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    0 < sourceAmplitude params t ∧
      t = (sourceAmplitude params t) ^ (2 - params.p) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
  have hs := sourceAmplitude_branch_properties hp (show sourceLevel params < t by
    simpa only [sourceLevel, ite_eq_left hp2] using ht)
  refine ⟨hs.1, ?_⟩
  have hpow : (sourceAmplitude params t) ^ (2 - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2) =
      (sourceAmplitude params t) ^ (params.q - params.p) := by
    rw [← Real.rpow_add hs.1]
    congr 1
    ring
  calc
    t = boundaryNonlinearity params.p params.q (sourceAmplitude params t) := hs.2.1.symm
    _ = _ := by rw [boundaryNonlinearity, ← hpow]; ring

/-- The exact factorized actual density ratio above zero. -/
theorem sourceReaction_scaled_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    sourceReaction params t / t ^ sourceDensityExponent params =
      1 / (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params := by
  have hs := amplitude_inputs hp hp2 ht
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _)
  have he : (2 - params.p) * sourceDensityExponent params = params.p := by
    unfold sourceDensityExponent
    exact mul_div_cancel₀ _ (sub_pos.mpr hp2).ne'
  have hden : t ^ sourceDensityExponent params = (sourceAmplitude params t) ^ params.p *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params := by
    calc
      _ = ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) ^ sourceDensityExponent params :=
        congrArg (fun z : ℝ => z ^ sourceDensityExponent params) hs.2
      _ = _ := by rw [Real.mul_rpow (Real.rpow_pos_of_pos hs.1 _).le hbase.le,
        ← Real.rpow_mul hs.1.le, he]
  rw [sourceReaction_eq_amplitude_power, hden]
  field_simp [(Real.rpow_pos_of_pos hs.1 params.p).ne',
    (Real.rpow_pos_of_pos hbase (sourceDensityExponent params)).ne']

private theorem amplitudePower_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 0) :=
  (sourceAmplitude_tendsto_zero hp hp2).rpow_const_nhds_zero (sub_pos.mpr hp.q_gt_two)

/-- Actual F(t)~t^k with its exact leading coefficient one. -/
theorem sourceReaction_scaled_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourceReaction params t / t ^ sourceDensityExponent params)
      (𝓝[>] 0) (𝓝 1) := by
  have hb : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using (amplitudePower_tendsto_zero hp hp2).const_add 1
  have h : Tendsto (fun t : ℝ => 1 /
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params)
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.one_rpow, inv_one, one_div] using
      (hb.rpow_const (Or.inl one_ne_zero)).inv₀ (by simp)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourceReaction_scaled_eq hp hp2 (mem_Ioi.mp ht)).symm
end TfcTf000.Sub45NewtonSourceAsymptotics
namespace TfcTf000.Sub45NewtonKernelCoefficient

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.Sub45NewtonReaction TfcTf000.Sub45NewtonPrimitive
open TfcTf000.Sub45NewtonSourceAsymptotics
/-- Exact derivative endpoint factorization, including the branch denominator. -/
theorem sourceReaction_deriv_scaled_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    deriv (sourceReaction params) t / t ^ (sourceDensityExponent params - 1) =
      params.p / (((2 - params.p) + (params.q - params.p) *
        (sourceAmplitude params t) ^ (params.q - 2)) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^
          (sourceDensityExponent params - 1)) := by
  have hsl : sourceLevel params < t := by
    simpa only [sourceLevel, ite_eq_left hp2] using ht
  have hs := sourceAmplitude_branch_properties hp hsl
  have ha0 : 0 < 2 - params.p := sub_pos.mpr hp2
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hs.1.le _)
  have hfac : 0 < (2 - params.p) + (params.q - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2) := add_pos_of_pos_of_nonneg ha0
      (mul_nonneg (sub_pos.mpr hp.q_gt_p).le (Real.rpow_nonneg hs.1.le _))
  have hpow : (sourceAmplitude params t) ^ (1 - params.p) *
      (sourceAmplitude params t) ^ (2 * params.p - 2) =
      (sourceAmplitude params t) ^ (params.p - 1) := by
    rw [← Real.rpow_add hs.1]
    congr 1
    ring
  have hd : deriv (sourceReaction params) t =
      params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) /
        ((2 - params.p) + (params.q - params.p) *
          (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [(sourceReaction_hasDerivAt hp hsl).deriv,
      (hasDerivAt_boundaryNonlinearity hs.1).deriv,
      show -(params.p - 2) = 2 - params.p by ring]
    apply (div_eq_div_iff
      (mul_ne_zero (Real.rpow_pos_of_pos hs.1 _).ne' hfac.ne') hfac.ne').mpr
    rw [← hpow]
    ring
  have hvalue : t = (sourceAmplitude params t) ^ (2 - params.p) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
    have he : (sourceAmplitude params t) ^ (2 - params.p) *
        (sourceAmplitude params t) ^ (params.q - 2) =
        (sourceAmplitude params t) ^ (params.q - params.p) := by
      rw [← Real.rpow_add hs.1]
      congr 1
      ring
    calc
      t = boundaryNonlinearity params.p params.q (sourceAmplitude params t) := hs.2.1.symm
      _ = _ := by rw [boundaryNonlinearity, ← he]; ring
  have he : (2 - params.p) * (sourceDensityExponent params - 1) =
      2 * params.p - 2 := by
    unfold sourceDensityExponent
    field_simp [ha0.ne']; ring
  have hden : t ^ (sourceDensityExponent params - 1) =
      (sourceAmplitude params t) ^ (2 * params.p - 2) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^
          (sourceDensityExponent params - 1) := by
    calc
      _ = ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) ^
            (sourceDensityExponent params - 1) := congrArg
              (fun z : ℝ => z ^ (sourceDensityExponent params - 1)) hvalue
      _ = _ := by
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hs.1 _).le hbase.le,
          ← Real.rpow_mul hs.1.le, he]
  rw [hd, hden]
  calc
    _ = (params.p / (((2 - params.p) + (params.q - params.p) *
        (sourceAmplitude params t) ^ (params.q - 2)) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^
          (sourceDensityExponent params - 1))) *
        ((sourceAmplitude params t) ^ (2 * params.p - 2) /
          (sourceAmplitude params t) ^ (2 * params.p - 2)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [div_self (Real.rpow_pos_of_pos hs.1 (2 * params.p - 2)).ne', mul_one]

/-- The source-derived coefficient F'(t)~k*t^(k-1), with literal k=p/(2-p). -/
theorem sourceReaction_deriv_scaled_tendsto_zero {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => deriv (sourceReaction params) t /
      t ^ (sourceDensityExponent params - 1)) (𝓝[>] 0)
      (𝓝 (sourceDensityExponent params)) := by
  have hx : Tendsto (fun t : ℝ => (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 0) :=
    (sourceAmplitude_tendsto_zero hp hp2).rpow_const_nhds_zero (sub_pos.mpr hp.q_gt_two)
  have hfac : Tendsto (fun t : ℝ => (2 - params.p) + (params.q - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 (2 - params.p)) := by
    simpa only [mul_zero, add_zero] using
      (hx.const_mul (params.q - params.p)).const_add (2 - params.p)
  have hbase : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by simpa only [add_zero] using hx.const_add 1
  have hden := hfac.mul
    (hbase.rpow_const (p := sourceDensityExponent params - 1) (Or.inl one_ne_zero))
  simp only [Real.one_rpow, mul_one] at hden
  have h := (tendsto_const_nhds (x := params.p)).div hden (sub_pos.mpr hp2).ne'
  change Tendsto (fun t : ℝ => params.p /
    (((2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ (sourceDensityExponent params - 1)))
    (𝓝[>] 0) (𝓝 (sourceDensityExponent params)) at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourceReaction_deriv_scaled_eq hp hp2 (mem_Ioi.mp ht)).symm
end TfcTf000.Sub45NewtonKernelCoefficient
section S04
/-!
# The original signed positive-part scalar reaction is C1

F043 / TF008, weighted-map Sections 1 and 3. The inverse branch's unused
classical defaults at negative levels are deliberately not interpreted as
F. The source's actual extension is zero there. The positive reaction and
both endpoint limits are reused from frozen original consumers; derivative
zero, continuity across zero and the continuous endpoint factor are proved.
No positivity-open-cone assumption or Nemytskii C1 oracle is introduced.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.Sub45NearNewtonScalar

open TfcTf000.Sub45NewtonReaction TfcTf000.Sub45NewtonSourceAsymptotics TfcTf000.Sub45NewtonKernelCoefficient

private def positiveExtension (f : ℝ → ℝ) (L : ℝ) (t : ℝ) : ℝ :=
  if 0 < t then f t else L

private theorem continuous_positiveExtension {f : ℝ → ℝ} {L : ℝ}
    (hc : ContinuousOn f (Ioi (0 : ℝ)))
    (hzero : Tendsto f (𝓝[>] 0) (𝓝 L)) : Continuous (positiveExtension f L) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => L) t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    simp only [positiveExtension, ite_eq_right (not_lt.mpr hs.le)]
  · apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · change Tendsto (positiveExtension f L) (𝓝[<] 0) (𝓝 (positiveExtension f L 0))
      simp only [positiveExtension, lt_self_iff_false, ite_false]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [positiveExtension, ite_eq_right (not_lt.mpr (mem_Iio.mp hs).le)]
    · change Tendsto (positiveExtension f L) (𝓝[>] 0) (𝓝 (positiveExtension f L 0))
      simp only [positiveExtension, lt_self_iff_false, ite_false]
      apply hzero.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [positiveExtension, ite_eq_left (mem_Ioi.mp hs)]
  · apply ((hc t ht).continuousAt (isOpen_Ioi.mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    simp only [positiveExtension, ite_eq_left hs]

/-- The exact source F: actual inverse density for positive arguments and
zero for all nonpositive arguments. -/
def signedReaction (params : Parameters) : ℝ → ℝ :=
  positiveExtension (sourceReaction params) 0

/-- The actual all-real derivative candidate, including its value at zero. -/
def signedReactionDerivative (params : Parameters) : ℝ → ℝ :=
  positiveExtension (deriv (sourceReaction params)) 0

/-- The continuous endpoint factor A with A(0)=k; negative arguments have
the same harmless constant value and are killed by the positive part. -/
def derivativeFactor (params : Parameters) : ℝ → ℝ :=
  positiveExtension (fun t => deriv (sourceReaction params) t /
    t ^ (sourceDensityExponent params - 1)) (sourceDensityExponent params)

theorem signedReaction_of_nonpos (params : Parameters) {t : ℝ} (ht : t ≤ 0) :
    signedReaction params t = 0 := by
  simp only [signedReaction, positiveExtension, ite_eq_right (not_lt.mpr ht)]

theorem signedReaction_of_pos (params : Parameters) {t : ℝ} (ht : 0 < t) :
    signedReaction params t = sourceReaction params t := by
  simp only [signedReaction, positiveExtension, ite_eq_left ht]

theorem signedReactionDerivative_of_nonpos (params : Parameters)
    {t : ℝ} (ht : t ≤ 0) : signedReactionDerivative params t = 0 := by
  simp only [signedReactionDerivative, positiveExtension, ite_eq_right (not_lt.mpr ht)]

theorem signedReactionDerivative_of_pos (params : Parameters)
    {t : ℝ} (ht : 0 < t) :
    signedReactionDerivative params t = deriv (sourceReaction params) t := by
  simp only [signedReactionDerivative, positiveExtension, ite_eq_left ht]

/-- The source exponent is genuinely above one in every original low-p
admissible regime, so the extension has derivative zero at the endpoint. -/
theorem densityExponent_gt_one {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : 1 < sourceDensityExponent params := by
  unfold sourceDensityExponent
  apply (lt_div_iff₀ (sub_pos.mpr hp2)).mpr
  linarith [hp.p_gt_one]

private theorem reaction_slope_tendsto_zero {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourceReaction params t / t) (𝓝[>] 0) (𝓝 0) := by
  have hk : 0 < sourceDensityExponent params - 1 := sub_pos.mpr (densityExponent_gt_one hp hp2)
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow := hid.rpow_const_nhds_zero hk
  have h := (sourceReaction_scaled_tendsto_zero hp hp2).mul hpow
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have he : t ^ sourceDensityExponent params = t ^ (sourceDensityExponent params - 1) * t := by
    calc
      _ = t ^ ((sourceDensityExponent params - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add ht0, Real.rpow_one]
  rw [he]
  field_simp [ht0.ne', (Real.rpow_pos_of_pos ht0 (sourceDensityExponent params - 1)).ne']

/-- This endpoint derivative is obtained from the actual two one-sided slopes. -/
theorem signedReaction_hasDerivAt_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : HasDerivAt (signedReaction params) 0 0 := by
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] 0) (𝓝 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field, signedReaction_of_nonpos params (mem_Iio.mp ht).le,
      signedReaction_of_nonpos params le_rfl, sub_self, zero_div]
  · apply (reaction_slope_tendsto_zero hp hp2).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field, signedReaction_of_pos params (mem_Ioi.mp ht),
      signedReaction_of_nonpos params le_rfl, sub_zero]

/-- The stated derivative is proved at every real input, including zero. -/
theorem signedReaction_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) :
    HasDerivAt (signedReaction params) (signedReactionDerivative params t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedReactionDerivative_of_nonpos params ht.le]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    exact signedReaction_of_nonpos params hs.le
  · simpa only [signedReactionDerivative_of_nonpos params le_rfl] using
      signedReaction_hasDerivAt_zero hp hp2
  · rw [signedReactionDerivative_of_pos params ht]
    have hlevel : sourceLevel params < t := by simpa only [sourceLevel, ite_eq_left hp2] using ht
    apply ((sourceReaction_contDiffAt hp hlevel).differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact signedReaction_of_pos params hs

private theorem source_derivative_continuousOn {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    ContinuousOn (deriv (sourceReaction params)) (Ioi (0 : ℝ)) := by
  intro t ht
  have hlevel : sourceLevel params < t := by
    simpa only [sourceLevel, ite_eq_left hp2] using (mem_Ioi.mp ht)
  exact ((sourceReaction_contDiffAt hp hlevel).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt

private theorem source_derivative_tendsto_zero {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (deriv (sourceReaction params)) (𝓝[>] 0) (𝓝 0) := by
  have hk : 0 < sourceDensityExponent params - 1 := sub_pos.mpr (densityExponent_gt_one hp hp2)
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (sourceReaction_deriv_scaled_tendsto_zero hp hp2).mul (hid.rpow_const_nhds_zero hk)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne'

/-- Continuity in the derivative includes the negative half-line and zero. -/
theorem signedReactionDerivative_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Continuous (signedReactionDerivative params) :=
  continuous_positiveExtension (source_derivative_continuousOn hp hp2)
    (source_derivative_tendsto_zero hp hp2)

/-- The source signed extension is globally C1; positivity is not an open
cone in a later weighted space and is not a premise here. -/
theorem signedReaction_contDiff_one {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : ContDiff ℝ 1 (signedReaction params) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (signedReaction_hasDerivAt hp hp2 t).differentiableAt, ?_⟩
  have heq : deriv (signedReaction params) = signedReactionDerivative params := by
    funext t
    exact (signedReaction_hasDerivAt hp hp2 t).deriv
  rw [heq]
  exact signedReactionDerivative_continuous hp hp2

/-- This is the literal continuous A factor used in the weighted Nemytskii
proof, with its value at zero paid by the existing exact inverse limit. -/
theorem derivativeFactor_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Continuous (derivativeFactor params) := by
  apply continuous_positiveExtension _ (sourceReaction_deriv_scaled_tendsto_zero hp hp2)
  exact (source_derivative_continuousOn hp hp2).div
    (continuousOn_id.rpow_const (fun t ht => Or.inl (mem_Ioi.mp ht).ne'))
    (fun t ht => (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne')

theorem derivativeFactor_zero (params : Parameters) :
    derivativeFactor params 0 = sourceDensityExponent params := by
  simp only [derivativeFactor, positiveExtension, lt_self_iff_false, ite_false]

/-- Exact factorization at every signed argument, including the positive-part
zero where the exponent is strictly positive. -/
theorem signedReactionDerivative_eq_factor {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) :
    signedReactionDerivative params t = (max t 0) ^ (sourceDensityExponent params - 1) *
      derivativeFactor params (max t 0) := by
  have hk : 0 < sourceDensityExponent params - 1 := sub_pos.mpr (densityExponent_gt_one hp hp2)
  by_cases ht : 0 < t
  · rw [max_eq_left ht.le]
    simp only [signedReactionDerivative, derivativeFactor, positiveExtension, ite_eq_left ht]
    rw [mul_comm (t ^ (sourceDensityExponent params - 1)),
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']
  · rw [signedReactionDerivative_of_nonpos params (not_lt.mp ht), max_eq_right (not_lt.mp ht)]
    rw [Real.zero_rpow hk.ne', zero_mul]

/-- The actual signed extension is nonnegative, and strictly positive exactly
on the positive half-line in the original low-p regime. -/
theorem signedReaction_pos_iff {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) : 0 < signedReaction params t ↔ 0 < t := by
  constructor
  · intro h
    by_contra ht
    rw [signedReaction_of_nonpos params (not_lt.mp ht)] at h
    exact lt_irrefl 0 h
  · intro ht
    rw [signedReaction_of_pos params ht]
    exact sourceReaction_pos hp (by simpa only [sourceLevel, ite_eq_left hp2] using ht)

theorem signedReaction_nonneg {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) : 0 ≤ signedReaction params t := by
  by_cases ht : 0 < t
  · exact ((signedReaction_pos_iff hp hp2 t).mpr ht).le
  · rw [signedReaction_of_nonpos params (not_lt.mp ht)]

end TfcTf000.Sub45NearNewtonScalar
end S04
end
end PartChartScalar
end Prior45BaseScalar
