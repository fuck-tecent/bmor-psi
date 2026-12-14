import Conjectures.Tfc.Tf000.Definitions
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Original-domain parameter and local-energy interfaces

Claim TfcTf000-F007-local-integrability: translate the local L2 / Lq consequences
of the original GHLM (1.4) parameter range and energy definition, using the
actual pinned Mathlib `MemLp.integrable_norm_pow` / `integrable_norm_rpow`.

All profiles below may be real-valued. No regularity, sign, fixed mass, radial
condition, or nonlocal integrability assumption is added. This file does not
discharge `AdmissibleInteractionFiniteness`, the double Coulomb integral
bridge, or any original uniqueness / jump / endpoint theorem.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TfcTf000

theorem Parameters.IsAdmissible.N_pos {params : Parameters} (h : params.IsAdmissible) :
    0 < params.N := Nat.lt_of_lt_of_le Nat.zero_lt_one h.1

theorem Parameters.IsAdmissible.N_pos_real {params : Parameters} (h : params.IsAdmissible) :
    0 < (params.N : ℝ) := Nat.cast_pos.mpr h.N_pos

theorem Parameters.IsAdmissible.alpha_pos {params : Parameters} (h : params.IsAdmissible) :
    0 < params.alpha := h.2.1

theorem Parameters.IsAdmissible.alpha_lt_N {params : Parameters} (h : params.IsAdmissible) :
    params.alpha < (params.N : ℝ) := h.2.2.1

theorem Parameters.IsAdmissible.N_add_alpha_pos {params : Parameters}
    (h : params.IsAdmissible) : 0 < (params.N : ℝ) + params.alpha := by
  exact add_pos h.N_pos_real h.alpha_pos

theorem Parameters.IsAdmissible.p_gt_one {params : Parameters} (h : params.IsAdmissible) :
    1 < params.p := by
  have hratio : 1 < ((params.N : ℝ) + params.alpha) / (params.N : ℝ) := by
    apply (lt_div_iff₀ h.N_pos_real).2
    linarith [h.alpha_pos]
  exact lt_trans hratio h.2.2.2.1

theorem Parameters.IsAdmissible.p_pos {params : Parameters} (h : params.IsAdmissible) :
    0 < params.p := lt_trans zero_lt_one h.p_gt_one

theorem Parameters.IsAdmissible.q_gt_two {params : Parameters} (h : params.IsAdmissible) :
    2 < params.q := by
  have hp : (params.N : ℝ) + params.alpha < params.p * (params.N : ℝ) :=
    (div_lt_iff₀ h.N_pos_real).1 h.2.2.2.1
  have hratio : 2 < 2 * (params.N : ℝ) * params.p / ((params.N : ℝ) + params.alpha) := by
    apply (lt_div_iff₀ h.N_add_alpha_pos).2
    nlinarith [hp]
  exact lt_trans hratio h.2.2.2.2

theorem Parameters.IsAdmissible.q_pos {params : Parameters} (h : params.IsAdmissible) :
    0 < params.q := lt_trans (by norm_num : (0 : ℝ) < 2) h.q_gt_two

theorem Parameters.IsAdmissible.q_gt_p {params : Parameters} (h : params.IsAdmissible) :
    params.p < params.q := by
  have hsum : (params.N : ℝ) + params.alpha < 2 * (params.N : ℝ) := by
    linarith [h.alpha_lt_N]
  have hmul := mul_lt_mul_of_pos_right hsum h.p_pos
  have hratio : params.p <
      2 * (params.N : ℝ) * params.p / ((params.N : ℝ) + params.alpha) := by
    apply (lt_div_iff₀ h.N_add_alpha_pos).2
    nlinarith [hmul]
  exact lt_trans hratio h.2.2.2.2

/-- The actual square integrand in A is integrable on every original L2 profile. -/
theorem AdmissibleFunction.massL2_integrable {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) :
    Integrable (fun x => |u x| ^ 2) (lebesgue params.N) := by
  simpa only [Real.norm_eq_abs] using
    h.1.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)

/-- Real q is converted faithfully from the exact positive original parameter. -/
theorem AdmissibleFunction.localLq_integrable {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) (hq : 0 < params.q) :
    Integrable (absPow params.q u) (lebesgue params.N) := by
  have hq0 : ENNReal.ofReal params.q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hi := h.2.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  unfold absPow
  simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using hi

/-- The entire local-cost integrand is integrable, with no nonlocal premise. -/
theorem AdmissibleFunction.localEnergy_integrable {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) (hparams : params.IsAdmissible) :
    Integrable (fun x => |u x| ^ 2 / 2 + absPow params.q u x / params.q)
      (lebesgue params.N) := by
  exact (h.massL2_integrable.div_const 2).add
    ((h.localLq_integrable hparams.q_pos).div_const params.q)

theorem massL2_nonneg {N : ℕ} (u : Profile N) : 0 ≤ massL2 u := by
  exact integral_nonneg (fun x => sq_nonneg |u x|)

theorem localLq_nonneg {N : ℕ} (q : ℝ) (u : Profile N) : 0 ≤ localLq q u := by
  exact integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (u x)) q)

/-- Zero mass is exactly the zero a.e. class, using actual local integrability. -/
theorem AdmissibleFunction.massL2_eq_zero_iff {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) : massL2 u = 0 ↔ u =ᵐ[lebesgue params.N] 0 := by
  have hsq : (0 : Profile params.N) ≤ᵐ[lebesgue params.N] fun x => |u x| ^ 2 :=
    Filter.Eventually.of_forall (fun x => sq_nonneg |u x|)
  constructor
  · intro hzero
    have hae := (integral_eq_zero_iff_of_nonneg_ae hsq h.massL2_integrable).1 hzero
    filter_upwards [hae] with x hx
    change |u x| ^ 2 = 0 at hx
    exact abs_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro hu
    apply integral_eq_zero_of_ae
    filter_upwards [hu] with x hx
    change u x = 0 at hx
    simp [hx]

theorem AdmissibleFunction.massL2_pos {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) (hne : NonzeroAE u) : 0 < massL2 u := by
  have hmass : massL2 u ≠ 0 := fun hz => hne (h.massL2_eq_zero_iff.mp hz)
  exact lt_of_le_of_ne (massL2_nonneg u) hmass.symm

/-- The original common local cost C = A/2 + B/q is strictly positive on
every nonzero real original-domain profile; no ground-state existence is used. -/
theorem AdmissibleFunction.localEnergy_pos {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) (hparams : params.IsAdmissible) (hne : NonzeroAE u) :
    0 < localEnergy params u := by
  exact add_pos_of_pos_of_nonneg (div_pos (h.massL2_pos hne) two_pos)
    (div_nonneg (localLq_nonneg params.q u) hparams.q_pos.le)

theorem IsPohozaevCompetitor.localEnergy_pos {params : Parameters} {u : Profile params.N}
    (h : IsPohozaevCompetitor params u) (hparams : params.IsAdmissible) :
    0 < localEnergy params u := h.1.localEnergy_pos hparams h.2.1

theorem IsGroundState.localEnergy_pos {params : Parameters} {u : Profile params.N}
    (h : IsGroundState params u) : 0 < localEnergy params u :=
  h.isPohozaevCompetitor.localEnergy_pos h.isAdmissible

end TfcTf000
