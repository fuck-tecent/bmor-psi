import Conjectures.Tfc.Tf000.LocalIntegrability
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Exact parameters for the original p=2 fractional-plasma slice

F044 / TF006. These arithmetic statements keep both strict q endpoints and
all N >= 1, including N=1. They do not invoke a plasma uniqueness theorem.
-/

noncomputable section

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
