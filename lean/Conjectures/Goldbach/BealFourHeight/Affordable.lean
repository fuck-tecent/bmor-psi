import Conjectures.Goldbach.BealFourHeight.Powers
import Conjectures.Goldbach.BealFourHeight.CompareFacts
import Conjectures.Goldbach.BealFourHeight.Positions
import Conjectures.Goldbach.BealFourHeight.BoxExpand
import Conjectures.Goldbach.BealFourHeight.Short
import Conjectures.Goldbach.BealFourHeight.Parameters

open OAI.NumberTheory.Transcendence.Arith.Scl
/-
Adapted from OpenAI/math (Apache License 2.0, https://github.com/openai/math).
Regrouped for version 4.36.0, with explicit instances and arithmetic proofs.
-/
-- Effective/Fold/ElementaryMove.lean
section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

set_option maxRecDepth 6500 in
set_option maxHeartbeats 3000000 in
def cost (m ν : ℕ) (t : ℤ) : ℝ := 10 * m * ν * log (2 + m + |(t : ℝ)|)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 3000000 in
def shift (t : ℤ) : p.Label → ℤ
  | none => t
  | some ℓ => t % (ℓ.val ^ p.s : ℕ)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 3000000 in
structure Affordable (p : Params) (m ν : ℕ) : Prop where
  small : (m : ℝ) ≤ exp (p.X ^ 2)
  budget (t : ℤ) (ℓ : p.primes) : cost m ν (shift t (some ℓ)) ≤ p.q * p.X ^ 570

set_option maxRecDepth 6500 in
set_option maxHeartbeats 3000000 in
lemma affordable (hσ : 1 / p.X ^ 510 ≤ σ) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / σ ^ 2)
    (hν : (ν : ℝ) ≤ σ * p.q) : Affordable p m ν := by
  have sx := p.s_le_k.trans p.k_le_X
  have hx : 10^10 ≤ p.X := p.s_lo.trans sx
  have hX := p.X_pos
  have hX1 := p.one_le_X
  have c : 1024 ≤ p.X := (by norm_num : (1024:ℝ) ≤ 10^10).trans hx
  have sp : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have inv : 1 / σ ≤ p.X ^ 510 := (div_le_iff₀ sp).mpr (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hσ)
  have mx : (m : ℝ) ≤ 12 * p.X ^ 2 * (p.X ^ 510)^2 := by
    refine hm.trans ?_
    rw [div_eq_mul_inv, ← inv_pow]
    have h : σ⁻¹ ≤ p.X ^ 510 := by simpa using inv
    gcongr
  have small : (m : ℝ) ≤ exp (p.X ^ 2) := by
    refine mx.trans ?_
    calc
      _ ≤ p.X * p.X^2 * (p.X^510)^2 := by gcongr; linarith
      _ = p.X ^ 1023 := by ring
      _ ≤ exp (p.X ^ 2) := by
        rw [← log_le_iff_le_exp (by positivity), log_pow, sq]
        apply mul_le_mul _ (log_le_self hX.le) (log_nonneg hX1) hX.le
        norm_num
        linarith
  refine ⟨small, fun t ℓ => ?_⟩
  have sh : |(shift t (some ℓ) : ℝ)| ≤ exp (p.X ^ 2) := p.small_mod ..
  have hlog : log (2 + (m:ℝ) + |(shift t (some ℓ) : ℝ)|) ≤ p.X ^ 3 := by
    have he : 1 ≤ exp (p.X ^ 2) := Real.one_le_exp (sq_nonneg _)
    refine (Real.log_le_log (by positivity) (show 2 + (m:ℝ) + |(shift t (some ℓ) : ℝ)| ≤
      4 * exp (p.X ^ 2) by linarith)).trans ?_
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
    have h2 := one_le_pow₀ hX1 (n := 2)
    have h3 : 5 * p.X^2 ≤ p.X ^ 3 := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith [log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  have mν : (m : ℝ) * ν ≤ 12 * p.X ^ 2 * p.X ^ 510 * p.q := by
    calc
      _ ≤ (12 * (p.s : ℝ)^2 / σ^2) * (σ * p.q) := by gcongr
      _ = 12 * (p.s : ℝ)^2 * (1 / σ) * p.q := by field_simp
      _ ≤ _ := by gcongr
  unfold cost
  rw [mul_assoc 10]
  refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_
  calc
    _ ≤ 10 * (12 * p.X ^ 2 * p.X ^ 510 * p.q) * p.X ^ 3 := by gcongr
    _ = (p.q : ℝ) * (120 * p.X ^ 515) := by ring
    _ ≤ (p.q : ℝ) * (p.X * p.X ^ 515) := by gcongr; linarith
    _ ≤ _ := by rw [← pow_succ']; gcongr; norm_num
end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end
