import Conjectures.Tfc.Tf000.KernelIntegrability
import Mathlib.Tactic
import Conjectures.Tfc.Tf000.LocalIntegrability
import Conjectures.Tfc.Tf000.ConstraintConsequences
import Conjectures.Tfc.Tf000.FixedCostInteraction
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Conjectures.Tfc.Tf000.ReflectionDirection
import Conjectures.Tfc.Tf004.SolutionPotential
import Conjectures.Tfc.Tf004.OriginalRepresentatives

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Exact Gamma constants for the original fractional extension

F044 / TF006, CGHMV (2.1)--(2.5) and Cabre--Sire Remark 3.11.
The source Riesz constant is identified with the frozen original one.
The conormal-to-dual-Poisson coefficient is derived rather than assumed.
Poisson kernel unit mass and fractional inversion are separate unpaid proofs.
-/


namespace TfcTf000.P2Fractional

def sourceRieszConstant (N : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((N : ℝ) / 2 - s) /
    (Real.pi ^ ((N : ℝ) / 2) * (4 : ℝ) ^ s * Real.Gamma s)

def extensionConstant (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * s - 1) * Real.Gamma s / Real.Gamma (1 - s)

def poissonConstant (N : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((N : ℝ) / 2 + s) /
    (Real.pi ^ ((N : ℝ) / 2) * Real.Gamma s)

theorem four_rpow_eq_two_twice (s : ℝ) : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
  calc
    (4 : ℝ) ^ s = ((2 : ℝ) ^ (2 : ℝ)) ^ s := by norm_num
    _ = (2 : ℝ) ^ (2 * s) := (Real.rpow_mul (by norm_num) 2 s).symm

theorem sourceRieszConstant_eq_original (N : ℕ) (s : ℝ) :
    sourceRieszConstant N s = rieszConstant N (2 * s) := by
  have hnum : (N : ℝ) / 2 - s = ((N : ℝ) - 2 * s) / 2 := by ring
  have hden : 2 * s / 2 = s := by ring
  unfold sourceRieszConstant rieszConstant
  rw [four_rpow_eq_two_twice, hnum, hden]

theorem extensionConstant_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < extensionConstant s := by
  unfold extensionConstant
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
      (Real.Gamma_pos_of_pos hs))
    (Real.Gamma_pos_of_pos (sub_pos.mpr hs1))

theorem poissonConstant_pos {N : ℕ} {s : ℝ} (hs : 0 < s) :
    0 < poissonConstant N s := by
  unfold poissonConstant
  apply div_pos
  · exact Real.Gamma_pos_of_pos (by positivity)
  · exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hs)

/-- Differentiating the ACTUAL extended original Riesz kernel produces
exactly the normalized dual Poisson coefficient after multiplication by d_s. -/
theorem riesz_extension_dual_coefficient {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) :
    extensionConstant s * rieszConstant N (2 * s) * ((N : ℝ) - 2 * s) =
      poissonConstant N (1 - s) := by
  have harg : 0 < (N : ℝ) / 2 - s := by linarith
  have hg : Real.Gamma ((N : ℝ) / 2 + (1 - s)) =
      ((N : ℝ) / 2 - s) * Real.Gamma ((N : ℝ) / 2 - s) := by
    have heq : (N : ℝ) / 2 + (1 - s) = ((N : ℝ) / 2 - s) + 1 := by ring
    rw [heq, Real.Gamma_add_one harg.ne']
  have hpow : (2 : ℝ) ^ (2 * s - 1) = (2 : ℝ) ^ (2 * s) / 2 := by
    rw [Real.rpow_sub (by norm_num)]
    norm_num
  have hpi : Real.pi ^ ((N : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have htwo : (2 : ℝ) ^ (2 * s) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  have hgs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hg1s : Real.Gamma (1 - s) ≠ 0 :=
    (Real.Gamma_pos_of_pos (sub_pos.mpr hs1)).ne'
  rw [← sourceRieszConstant_eq_original]
  unfold extensionConstant sourceRieszConstant poissonConstant
  rw [four_rpow_eq_two_twice, hg, hpow]
  field_simp [hpi, htwo, hgs, hg1s]

end TfcTf000.P2Fractional
end S01

section S02
/-!
# Exact parameters for the original p=2 fractional-plasma slice

F044 / TF006. These arithmetic statements keep both strict q endpoints and
all N >= 1, including N=1. They do not invoke a plasma uniqueness theorem.
-/


namespace TfcTf000.P2Fractional

/-- The literal original TF006 slice; alpha < min(2,N) is split explicitly. -/
def OriginalSlice (params : Parameters) : Prop :=
  1 ≤ params.N ∧ 0 < params.alpha ∧ params.alpha < 2 ∧
  params.alpha < (params.N : ℝ) ∧ params.p = 2 ∧
  4 * (params.N : ℝ) / ((params.N : ℝ) + params.alpha) < params.q ∧ params.q < 4

def fractionalOrder (alpha : ℝ) : ℝ := alpha / 2

def plasmaExponent (q : ℝ) : ℝ := 2 / (q - 2)

/-- The strict original slice implies the unchanged original parameter domain. -/
theorem OriginalSlice.isAdmissible {params : Parameters} (h : OriginalSlice params) :
    params.IsAdmissible := by
  rcases h with ⟨hN, ha, ha2, haN, hp, hq, hq4⟩
  have hNr : 0 < (params.N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  refine ⟨hN, ha, haN, ?_, ?_⟩
  · rw [hp]
    apply (div_lt_iff₀ hNr).2
    linarith
  · rw [hp]
    convert hq using 1 <;> ring

theorem OriginalSlice.p_eq_two {params : Parameters} (h : OriginalSlice params) :
    params.p = 2 := h.2.2.2.2.1

theorem OriginalSlice.q_lt_four {params : Parameters} (h : OriginalSlice params) :
    params.q < 4 := h.2.2.2.2.2.2

theorem OriginalSlice.order_pos_lt_one {params : Parameters} (h : OriginalSlice params) :
    0 < fractionalOrder params.alpha ∧ fractionalOrder params.alpha < 1 := by
  rcases h with ⟨hN, ha, ha2, haN, hp, hq, hq4⟩
  dsimp [fractionalOrder]
  constructor <;> linarith

theorem OriginalSlice.dimension_gt_twice_order {params : Parameters}
    (h : OriginalSlice params) :
    2 * fractionalOrder params.alpha < (params.N : ℝ) := by
  dsimp [fractionalOrder]
  linarith [h.2.2.2.1]

theorem OriginalSlice.exponent_gt_one {params : Parameters} (h : OriginalSlice params) :
    1 < plasmaExponent params.q := by
  have hd : 0 < params.q - 2 := sub_pos.mpr h.isAdmissible.q_gt_two
  dsimp [plasmaExponent]
  apply (lt_div_iff₀ hd).2
  linarith [h.q_lt_four]

theorem OriginalSlice.exponent_subcritical {params : Parameters} (h : OriginalSlice params) :
    plasmaExponent params.q <
      ((params.N : ℝ) + 2 * fractionalOrder params.alpha) /
        ((params.N : ℝ) - 2 * fractionalOrder params.alpha) := by
  have hp := h.isAdmissible
  have hd : 0 < params.q - 2 := sub_pos.mpr hp.q_gt_two
  have hdiff : 0 < (params.N : ℝ) - params.alpha := sub_pos.mpr hp.alpha_lt_N
  have hlo : 4 * (params.N : ℝ) < params.q * ((params.N : ℝ) + params.alpha) :=
    (div_lt_iff₀ hp.N_add_alpha_pos).1 h.2.2.2.2.2.1
  dsimp [plasmaExponent, fractionalOrder]
  have htwice : 2 * (params.alpha / 2) = params.alpha := by ring
  rw [htwice]
  apply (div_lt_div_iff₀ hd hdiff).2
  nlinarith

end TfcTf000.P2Fractional
end S02

section S03
/-!
# Original quadratic ground moments

Steps 1 and the parameter identities for Steps 2--3 of the existing
U-P2-MASS consumer.  The original Gamma kernel, real L2/Lq class and
full own-P minimum are the imported TFC definitions.  No mass is prescribed.
This file does not prove uniqueness or a height-interpolation theorem.
-/

open MeasureTheory

namespace TfcTf000.P2Mass

/-- The probability entropy exponent, with the original real q. -/
def entropyExponent (params : Parameters) : ℝ := params.q / 2

/-- The local-moment exponent of the sharp quadratic quotient. -/
def beta (params : Parameters) : ℝ :=
  2 * ((params.N : ℝ) - params.alpha) / ((params.N : ℝ) * (params.q - 2))

/-- The mass exponent of the sharp quadratic quotient. -/
def massExponent (params : Parameters) : ℝ :=
  1 + params.alpha / (params.N : ℝ) - beta params

/-- Both excluded source endpoints are retained: q=4 and N=1 are allowed. -/
theorem parameters_admissible {params : Parameters} (hN : 1 ≤ params.N)
    (ha : 0 < params.alpha) (haN : params.alpha < (params.N : ℝ))
    (hp : params.p = 2) (hq : 4 ≤ params.q) : params.IsAdmissible := by
  have hNr : (0 : ℝ) < params.N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNa : 0 < (params.N : ℝ) + params.alpha := by positivity
  refine ⟨hN, ha, haN, ?_, ?_⟩
  · rw [hp, div_lt_iff₀ hNr]
    linarith
  · rw [hp]
    apply lt_of_lt_of_le _ hq
    rw [div_lt_iff₀ hNa]
    nlinarith

theorem entropyExponent_ge_two {params : Parameters} (hq : 4 ≤ params.q) :
    2 ≤ entropyExponent params := by
  unfold entropyExponent
  linarith

theorem beta_pos {params : Parameters} (hparams : params.IsAdmissible) :
    0 < beta params := by
  unfold beta
  exact div_pos (mul_pos two_pos (sub_pos.mpr hparams.alpha_lt_N))
    (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))

theorem beta_lt_one {params : Parameters} (hparams : params.IsAdmissible)
    (hq : 4 ≤ params.q) : beta params < 1 := by
  unfold beta
  rw [div_lt_one (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))]
  have hN := hparams.N_pos_real
  have ha := hparams.alpha_pos
  nlinarith

theorem massExponent_pos {params : Parameters} (hparams : params.IsAdmissible)
    (hq : 4 ≤ params.q) : 0 < massExponent params := by
  have hb := beta_lt_one hparams hq
  have ha := div_pos hparams.alpha_pos hparams.N_pos_real
  unfold massExponent
  linarith

theorem exponents_dilation {params : Parameters} (hparams : params.IsAdmissible) :
    (params.N : ℝ) * (massExponent params + beta params) =
      (params.N : ℝ) + params.alpha := by
  unfold massExponent
  field_simp [hparams.N_pos_real.ne']
  ring

theorem exponents_amplitude {params : Parameters} (hparams : params.IsAdmissible) :
    2 * massExponent params + params.q * beta params = 4 := by
  unfold massExponent beta
  field_simp [hparams.N_pos_real.ne', (sub_pos.mpr hparams.q_gt_two).ne']
  ring

theorem ground_localLq_eq_beta_interaction {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp : params.p = 2) :
    localLq params.q u = params.q * beta params / 4 * interaction params u := by
  have hqne := hu.isAdmissible.q_pos.ne'
  have hNne := hu.isAdmissible.N_pos_real.ne'
  have hq2ne := (sub_pos.mpr hu.isAdmissible.q_gt_two).ne'
  have hcost := hu.isPohozaevCompetitor.cost_balance
  rw [hp] at hcost
  unfold localEnergy at hcost
  have hclear : 2 * (params.N : ℝ) * params.q * massL2 u +
      4 * (params.N : ℝ) * localLq params.q u =
      params.q * ((params.N : ℝ) + params.alpha) * interaction params u := by
    field_simp [hqne] at hcost
    nlinarith [hcost]
  have hneh := hu.isSolution.nehari hu.isAdmissible
  have hB : 2 * (params.N : ℝ) * (params.q - 2) * localLq params.q u =
      params.q * ((params.N : ℝ) - params.alpha) * interaction params u := by
    linear_combination -hclear - 2 * (params.N : ℝ) * params.q * hneh
  unfold beta
  field_simp [hNne, hq2ne]
  nlinarith [hB]

theorem ground_massL2_eq_interaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) :
    massL2 u = (1 - params.q * beta params / 4) * interaction params u := by
  have hB := ground_localLq_eq_beta_interaction hu hp
  have hneh := hu.isSolution.nehari hu.isAdmissible
  nlinarith

theorem ground_energy_eq_interaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) :
    energy params u = params.alpha * interaction params u / (4 * (params.N : ℝ)) := by
  have hcost := hu.isPohozaevCompetitor.cost_balance
  rw [hp] at hcost
  rw [energy_eq_localEnergy, hp]
  field_simp [hu.isAdmissible.N_pos_real.ne']
  nlinarith [hcost]

/-- This is a consumer of the existing common-moment proofs, not a new
definition of a ground or a premise of prescribed common mass. -/
theorem original_common_moments {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    energy params u = energy params v ∧
      interaction params u = interaction params v ∧
      massL2 u = massL2 v ∧ localLq params.q u = localLq params.q v :=
  ⟨hu.common_energy hv, hu.common_interaction hv,
    hu.common_massL2 hv, hu.common_localLq hv⟩

end TfcTf000.P2Mass
end S03

section S04
/-!
# Strict radial decrease for the actual general Riesz potential

The p=2 height consumer needs arbitrary 0 < alpha < N, including N=1.
This proof uses the existing literal reflection, Gamma-kernel ordering,
finite original convolution rows, and the L1 exclusion of a nonzero
translation period.  It does not restrict to the Newton alpha=2 formula.
No strict radiality, positive reflection gap, or uniqueness is an input.
-/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace TfcTf000.P2Mass

open HalfspacePolarization PolarizationOrbit PolarizationAlgebra RadialBoundary

def reflectionGain (params : Parameters) (rho : Profile params.N)
    (n : Space params.N) (t : ℝ) (x z : Space params.N) : ℝ :=
  (rieszKernel params.N params.alpha (x - z) -
      rieszKernel params.N params.alpha (reflection n t x - z)) *
    (rho (reflection n t z) - rho z)

set_option maxHeartbeats 2000000 in
theorem reflectionGain_eq_pairDifference (params : Parameters)
    (rho : Profile params.N) (n : Space params.N) (t : ℝ)
    (x z : Space params.N) :
    reflectionGain params rho n t x z =
      (rieszKernel params.N params.alpha (reflection n t x - z) * rho z -
        rieszKernel params.N params.alpha (x - z) * rho z) +
      (rieszKernel params.N params.alpha (reflection n t x - reflection n t z) *
          rho (reflection n t z) -
        rieszKernel params.N params.alpha (x - reflection n t z) *
          rho (reflection n t z)) := by
  unfold reflectionGain
  rw [kernel_reflection_both, ← kernel_reflection_left]
  ring

set_option maxHeartbeats 2000000 in
theorem reflectionGain_integrable_and_integral {params : Parameters}
    {rho : Profile params.N} {n x : Space params.N} {t : ℝ}
    (hx : Integrable (fun z => rieszKernel params.N params.alpha (x - z) * rho z)
      (lebesgue params.N))
    (hrx : Integrable (fun z =>
      rieszKernel params.N params.alpha (reflection n t x - z) * rho z)
      (lebesgue params.N)) :
    Integrable (reflectionGain params rho n t x) (lebesgue params.N) ∧
      (∫ z, reflectionGain params rho n t x z ∂lebesgue params.N) =
        2 * ((∫ z, rieszKernel params.N params.alpha (reflection n t x - z) *
          rho z ∂lebesgue params.N) -
        ∫ z, rieszKernel params.N params.alpha (x - z) * rho z ∂lebesgue params.N) := by
  let d : Profile params.N := fun z =>
    rieszKernel params.N params.alpha (reflection n t x - z) * rho z -
      rieszKernel params.N params.alpha (x - z) * rho z
  have hd : Integrable d (lebesgue params.N) := hrx.sub hx
  have hdr : Integrable (fun z => d (reflection n t z)) (lebesgue params.N) :=
    (reflection_measurePreserving n t).integrable_comp_of_integrable
      (ν := lebesgue params.N) (g := d) (f := reflection n t) hd
  have heq : ∀ z, reflectionGain params rho n t x z = d z + d (reflection n t z) :=
    reflectionGain_eq_pairDifference params rho n t x
  refine ⟨(hd.add hdr).congr (Eventually.of_forall fun z => (heq z).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall heq), integral_add hd hdr,
    (reflection_measurePreserving n t).integral_comp
      (reflection_measurableEmbedding n t) d]
  dsimp [d]
  rw [integral_sub hrx hx]
  ring

/-- A genuine strict convolution comparison.  The weak inward order is
enough: equality of the finite integral forces a second reflection
symmetry and hence a nonzero translation period, contradicting L1 mass. -/
theorem riesz_potential_reflection_strict {params : Parameters}
    (hp : params.IsAdmissible) {rho : Profile params.N}
    (hrho : Integrable rho (lebesgue params.N))
    (hmass : 0 < ∫ z, rho z ∂lebesgue params.N)
    {n x : Space params.N} (hn : ‖n‖ = 1) {t : ℝ} (ht : 0 < t)
    (hxs : x ∈ side n t)
    (hcenter : rho =ᵐ[lebesgue params.N] rho ∘ reflection n 0)
    (horder : ∀ᵐ z ∂lebesgue params.N,
      z ∈ side n t → rho z ≤ rho (reflection n t z))
    (hx : Integrable (fun z => rieszKernel params.N params.alpha (x - z) * rho z)
      (lebesgue params.N))
    (hrx : Integrable (fun z =>
      rieszKernel params.N params.alpha (reflection n t x - z) * rho z)
      (lebesgue params.N)) :
    (∫ z, rieszKernel params.N params.alpha (x - z) * rho z ∂lebesgue params.N) <
      ∫ z, rieszKernel params.N params.alpha (reflection n t x - z) *
        rho z ∂lebesgue params.N := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  have hne (a : Space params.N) : ∀ᵐ z ∂lebesgue params.N, z ≠ a := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne a
  have hplus : ∀ z : Space params.N, z ∈ side n t → z ≠ x →
      rieszKernel params.N params.alpha (reflection n t x - z) <
        rieszKernel params.N params.alpha (x - z) := by
    intro z hz hzx
    simpa only [kernel_reflection_left] using
      riesz_cross_lt_same hp hn hxs hz hzx.symm
  have hminus : ∀ z : Space params.N, ⟪n, z⟫_ℝ < t →
      z ≠ reflection n t x →
      rieszKernel params.N params.alpha (x - z) <
        rieszKernel params.N params.alpha (reflection n t x - z) := by
    intro z hz hzx
    have hzs : reflection n t z ∈ side n t := by
      change t < ⟪n, reflection n t z⟫_ℝ
      rw [reflection_height hn]
      linarith
    have hxr : x ≠ reflection n t z := by
      intro heq
      apply hzx
      have h := congrArg (reflection n t) heq
      exact (h.trans (reflection_involutive n t z)).symm
    have hk := riesz_cross_lt_same hp hn hxs hzs hxr
    rw [reflection_involutive] at hk
    exact hk.trans_eq (kernel_reflection_left params.alpha n t x z).symm
  have horderR := (reflection_measurePreserving n t).quasiMeasurePreserving.ae horder
  have hgeom := ReflectionMass.ae_height_ne hn t
  have hgain : 0 ≤ᵐ[lebesgue params.N] reflectionGain params rho n t x := by
    filter_upwards [horder, horderR, hgeom, hne x, hne (reflection n t x)] with
      z hz hzr hzt hzx hzrx
    unfold reflectionGain
    by_cases hzs : z ∈ side n t
    · exact mul_nonneg (sub_nonneg.mpr (hplus z hzs hzx).le) (sub_nonneg.mpr (hz hzs))
    · have hzlt : ⟪n, z⟫_ℝ < t := lt_of_le_of_ne (le_of_not_gt hzs) hzt
      have hzrs : reflection n t z ∈ side n t := by
        change t < ⟪n, reflection n t z⟫_ℝ
        rw [reflection_height hn]
        linarith
      have hro := hzr hzrs
      rw [reflection_involutive] at hro
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hminus z hzlt hzrx).le) (sub_nonpos.mpr hro)
  obtain ⟨hgi, hidentity⟩ := reflectionGain_integrable_and_integral hx hrx
  have hnonneg := integral_nonneg_of_ae hgain
  have hle : (∫ z, rieszKernel params.N params.alpha (x - z) * rho z ∂lebesgue params.N) ≤
      ∫ z, rieszKernel params.N params.alpha (reflection n t x - z) * rho z
        ∂lebesgue params.N := by
    rw [hidentity] at hnonneg
    linarith
  apply lt_of_le_of_ne hle
  intro hequal
  have hzero : (∫ z, reflectionGain params rho n t x z ∂lebesgue params.N) = 0 := by
    rw [hidentity, hequal]
    ring
  have hzeroAE := (integral_eq_zero_iff_of_nonneg_ae hgain hgi).1 hzero
  have hsymmetric : rho =ᵐ[lebesgue params.N] rho ∘ reflection n t := by
    filter_upwards [hzeroAE, hgeom, hne x, hne (reflection n t x)] with
      z hz hzt hzx hzrx
    change reflectionGain params rho n t x z = 0 at hz
    unfold reflectionGain at hz
    have hknz : rieszKernel params.N params.alpha (x - z) -
        rieszKernel params.N params.alpha (reflection n t x - z) ≠ 0 := by
      apply sub_ne_zero.mpr
      by_cases hzs : z ∈ side n t
      · exact (hplus z hzs hzx).ne'
      · exact (hminus z (lt_of_le_of_ne (le_of_not_gt hzs) hzt) hzrx).ne
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hknz)).symm
  have hsymmetricR := (reflection_measurePreserving n 0).quasiMeasurePreserving.ae hsymmetric
  have hperiod : rho =ᵐ[lebesgue params.N] rho ∘
      (fun z : Space params.N => z + (2 * t) • n) := by
    filter_upwards [hcenter, hsymmetricR] with z hz hzr
    change rho z = rho (z + (2 * t) • n)
    change rho z = rho (reflection n 0 z) at hz
    change rho (reflection n 0 z) = rho (reflection n t (reflection n 0 z)) at hzr
    rw [ReflectionDirection.reflection_parallel_comp hn, sub_zero] at hzr
    exact hz.trans hzr
  have hpositive : 0 < ⟪n, (2 * t) • n⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    simpa using mul_pos (by norm_num : (0 : ℝ) < 2) ht
  exact hmass.ne' (ReflectionDirection.integral_zero_of_translation_invariance
    hrho hpositive hperiod)

/-- The weak radial witness supplies both reflection inputs from the
original profile a.e.; its arbitrary value at radius zero is never used. -/
theorem original_density_reflection_inputs {params : Parameters}
    {u : Profile params.N} (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : WeakRadialWitness u) {n : Space params.N} (hn : ‖n‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    absPow params.p u =ᵐ[lebesgue params.N] absPow params.p u ∘ reflection n 0 ∧
      (∀ᵐ z ∂lebesgue params.N, z ∈ side n t →
        absPow params.p u z ≤ absPow params.p u (reflection n t z)) := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  have hne : ∀ᵐ z ∂lebesgue params.N, z ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  have hrep0 := (reflection_measurePreserving n 0).quasiMeasurePreserving.ae w.ae_eq
  have hrept := (reflection_measurePreserving n t).quasiMeasurePreserving.ae w.ae_eq
  have hnet := (reflection_measurePreserving n t).quasiMeasurePreserving.ae hne
  refine ⟨?_, ?_⟩
  · filter_upwards [w.ae_eq, hrep0] with z hz hzr
    change absPow params.p u z = absPow params.p u (reflection n 0 z)
    have hnorm : ‖reflection n 0 z‖ = ‖z‖ := by
      simpa only [reflection, zero_smul, sub_zero, map_zero, add_zero] using
        reflection_sub_norm n 0 z 0
    simp only [absPow, hz, hzr, hnorm]
  · filter_upwards [w.ae_eq, hrept, hne, hnet] with z hz hzr hz0 hzr0 hzs
    have hzpos := norm_pos_iff.mpr hz0
    have hzrpos := norm_pos_iff.mpr hzr0
    have hgap := cross_distance_sq_gap hn t (0 : Space params.N) z
    simp only [zero_sub, norm_neg, inner_zero_right] at hgap
    have hnorm : ‖reflection n t z‖ ≤ ‖z‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      have hprod : 0 < 4 * t * (⟪n, z⟫_ℝ - t) :=
        mul_pos (mul_pos (by norm_num) ht) (sub_pos.mpr hzs)
      nlinarith
    have hvalue := w.antitone hzrpos hzpos hnorm
    simp only [absPow, hz, hzr, abs_of_nonneg (w.nonnegative _ hzpos),
      abs_of_nonneg (w.nonnegative _ hzrpos)]
    exact Real.rpow_le_rpow (w.nonnegative _ hzpos) hvalue (zero_lt_one.trans hp.p_gt_one).le

/-- Arbitrary-alpha strict decrease of the literal original potential,
including the origin and N=1.  It is a consequence of original inputs. -/
theorem ground_potential_strictAntiOn_general {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (w : WeakRadialWitness u)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    StrictAntiOn (fun r : ℝ => potential params u (r • theta)) (Ici 0) := by
  intro a ha b hb hab
  let t : ℝ := (a + b) / 2
  have ha0 : 0 ≤ a := ha
  have ht : 0 < t := by dsimp [t]; linarith
  have hbs : b • theta ∈ side theta t := by
    change t < ⟪theta, b • theta⟫_ℝ
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, htheta]
    dsimp [t]
    linarith
  have hreflection : reflection theta t (b • theta) = a • theta := by
    rw [reflection_apply htheta, real_inner_smul_right, real_inner_self_eq_norm_sq, htheta]
    dsimp [t]
    module
  obtain ⟨hcenter, horder⟩ := original_density_reflection_inputs
    hu.isSolution hu.isAdmissible w htheta ht
  have h := riesz_potential_reflection_strict hu.isAdmissible
    (hu.isSolution.density_integrable hu.isAdmissible)
    (hu.isSolution.density_integral_pos hu.isAdmissible) htheta ht hbs hcenter horder
    (hu.isSolution.potential_row_integrable hu.isAdmissible (b • theta))
    (hu.isSolution.potential_row_integrable hu.isAdmissible (reflection theta t (b • theta)))
  rw [hreflection] at h
  exact h

end TfcTf000.P2Mass
end S04
