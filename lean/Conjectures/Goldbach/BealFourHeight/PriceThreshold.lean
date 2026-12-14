import Conjectures.Goldbach.BealFourHeight.CompareFacts
import Conjectures.Goldbach.BealFourHeight.PriceStart

open OAI.NumberTheory.Transcendence.Arith.Scl
/-
Adapted from OpenAI/math (Apache License 2.0, https://github.com/openai/math).
Regrouped for version 4.36.0, with explicit instances and arithmetic proofs.
-/
-- Effective/Price/Budget.lean
section
namespace OAI.NumberTheory.ABC.Effective.Price
open ABC
open Real (log)

variable (p : Params)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2300000 in
lemma threshold : Cost.threshold p.σ ≤ p.X ^ 300 := by
  have hb : p.σ.B ≤ p.X := by
    rw [p.σ.B_eq]
    exact (pow_le_pow_right₀ p.one_le_s (by decide : 200 ≤ 300)).trans (p.s_pow.trans p.k_le_X)
  have hn : (p.σ.n : ℝ) ≤ p.X := by
    change ((p.k ^ 6 : ℕ) : ℝ) ≤ p.X
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ p.one_le_k (by decide : 6 ≤ 10000)).trans p.k_pow_le
  have hS : p.σ.S ≤ p.X := p.s_le_k.trans p.k_le_X
  have hx : 10^10 ≤ p.X := p.s_lo.trans hS
  have hmask : p.σ.cmask ≤ p.X^20 := pow_le_pow_left₀ p.s_pos.le hS _
  have hlog : Real.log p.σ.N ≤ p.X ^ 3 := by
    refine p.σ.log_N_le.trans ?_
    have hb0 := zero_le_one.trans p.σ.one_le_B
    rw [show p.X ^ 3 = p.X * p.X * p.X by ring]
    exact mul_le_mul (mul_le_mul (le_trans (by norm_num) hx) hn (by positivity) p.X_pos.le)
      hb hb0 (by positivity)
  have X := p.X_pos
  have X1 := p.one_le_X
  have hb0 := zero_le_one.trans p.σ.one_le_B
  have hs0 := zero_le_one.trans p.σ.one_le_S
  have X40 : 40 ≤ p.X := (by norm_num : (40:ℝ) ≤ 10^10).trans hx
  have pow (a b : ℕ) (h : a ≤ b) := pow_le_pow_right₀ X1 h
  have lin (k : ℕ) (h : 1 ≤ k) : p.X ≤ p.X ^ k := by simpa using pow 1 k h
  have hinter : Cost.intercept p.σ ≤ p.X ^ 24 := by
    have h1 := mul_le_mul hn hb hb0 X.le
    have h2 := (Real.log_le_self hs0).trans hS
    have h3 := mul_le_mul hn (mul_le_mul hmask hb hb0 (by positivity))
      (mul_nonneg (pow_nonneg hs0 20) hb0) X.le
    rw [← sq] at h1
    rw [show p.X * (p.X ^ 20 * p.X) = p.X ^ 22 by ring] at h3
    unfold Cost.intercept
    have hh : 4 * p.X ^ 22 ≤ p.X ^ 23 := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith only [h1, h2, h3, hlog, pow 2 22 (by decide), pow 3 22 (by decide),
      lin 22 (by decide), hh, pow 23 24 (by decide)]
  have hm := mstar p
  have hm' := (Real.log_le_self (Nat.cast_nonneg _)).trans hm
  have hi : Cost.intercept p.σ + 2 * p.σ.n ≤ 3 * p.X ^ 24 := by
    linarith only [hn, hinter, lin 24 (by decide)]
  have hmul := (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg p.σ.mstar)).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [show p.X * (3 * p.X ^ 24) = 3 * p.X ^ 25 by ring] at hmul
  have hnumer : 16 + 8 * (log p.σ.mstar + p.σ.mstar * (Cost.intercept p.σ + 2 * p.σ.n)) ≤
      p.X ^ 26 := by
    have ht : 40 * p.X ^ 25 ≤ p.X ^ 26 := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left X40 (by positivity)
    linarith only [ht, hmul, hm', lin 25 (by decide), X40]
  unfold Cost.threshold Scale.zeta
  rw [one_div, div_inv_eq_mul]
  exact (mul_le_mul hnumer hS hs0 (by positivity)).trans (by
    rw [← pow_succ]; exact pow 27 300 (by decide))
end OAI.NumberTheory.ABC.Effective.Price
end
