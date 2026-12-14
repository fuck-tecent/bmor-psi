import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Packing
import Conjectures.Goldbach.BealValuationHeight.Transports
import Conjectures.Goldbach.BealValuationHeight.Plans

/-
Adapted for v4.36.0 from OpenAI/math at
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Copyright OpenAI. Apache License 2.0, see LICENSE in that work.
Source module names are retained below. Imports have been regrouped,
with explicit instances, updated lemmas and proofs.
-/

open OAI.NumberTheory.Transcendence.Arith.SclHeight
-- OAI.NumberTheory.ABC.Effective.Fold.NetworkConstruction
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section
variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem lightBudget :
    p.q * p.X ^ 610 ≤ (1 / p.σ.S * (p.T * (p.X ^ 995)) / (8 * p.σ.n) / 6) ∧
    p.q * r.pad * exp r.hub ≤ (1 / p.σ.S * (p.T * (p.X ^ 995)) / (8 * p.σ.n) / 6) ∧
    p.q * p.X ^ 200 ≤ (1 / p.σ.S * (p.T * (p.X ^ 995)) / (8 * p.σ.n) / 6) := by
  have ss : p.σ.S = (p.s : ℝ) := rfl
  have nn : p.σ.n = p.k ^ 6 := rfl
  have s := p.s_pos
  have k := p.k_pos
  have xp := p.X_pos
  have big : 48 ≤ p.X := ((le_trans (by norm_num) p.s_lo).trans p.s_le_k).trans p.k_le_X
  have sx := p.s_le_k.trans p.k_le_X
  have X := p.one_le_X
  have sq : (p.q : ℝ) ≤ p.T := p.T_lo
  have ha : 48 * p.s * (p.k : ℝ)^6 ≤ p.X^385 := by
    calc
      _ ≤ p.X * p.X * p.X^6 := by gcongr; exact p.k_le_X
      _ = p.X ^ 8 := by ring
      _ ≤ _ := pow_le_pow_right₀ X (by decide)
  have hb : (p.q : ℝ) * p.X ^ 610 ≤
      1 / p.σ.S * ((p.T : ℝ) * p.X ^ 995) / (8 * p.σ.n) / 6 := by
    rw [ss, nn, Nat.cast_pow]
    field_simp
    calc
      _ = (p.q : ℝ) * (48 * p.s * (p.k : ℝ)^6) := by ring
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul ha sq (by positivity) (by positivity)
  refine ⟨hb, le_trans ?_ hb, le_trans ?_ hb⟩
  · have hfar : r.hub ≤ (p.s : ℝ)^300 := by
      apply r.bounds.2.2.1.trans
      calc
        _ ≤ (p.s : ℝ) * (p.s : ℝ)^214 := by
          exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.s_lo) (by positivity)
        _ = (p.s : ℝ)^215 := by ring
        _ ≤ _ := pow_le_pow_right₀ p.one_le_s (by decide)
    have h₁ := (exp_le_exp.mpr hfar).trans (p.k_lo.trans p.k_le_X)
    have h₂ := r.bounds.2.2.2.2.2.2
    have h₃ : 0 ≤ r.pad := (by positivity : 0 ≤ p.X^100).trans r.bounds.2.2.2.2.2.1
    calc
      _ ≤ p.q * (p.X * p.X ^ 100) * p.X := by
        apply mul_le_mul _ h₁ (exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (by positivity)
      _ = p.q * p.X^102 := by ring
      _ ≤ _ := by gcongr; decide
  · gcongr; decide

end
end Plan
end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
