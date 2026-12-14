import Conjectures.Goldbach.BealFourHeight.Powers
import Conjectures.Goldbach.BealFourHeight.CompareFacts
import Conjectures.Goldbach.BealFourHeight.PriceThreshold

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

set_option maxRecDepth 10500 in
set_option maxHeartbeats 1500000 in
lemma tall_height (r c d : ℕ) (hr : log r ≤ p.X ^ 5) (hc : log c ≤ p.X ^ 5)
    (hd : log d ≤ p.H ^ 3) (i : p.Label) :
    Cost.threshold p.σ * (1 + log r + log c + log d) ≤ p.height i := by
  have X := p.X_pos
  have H := p.H_pos
  have T := p.T_pos
  have X1 := p.one_le_X
  have H1 := p.one_le_H
  have h4 : 4 ≤ p.X := ((by norm_num : (4:ℝ) ≤ 10^10).trans p.s_lo).trans (p.s_le_k.trans p.k_le_X)
  have H3 : p.H ^ 3 ≤ (p.T:ℝ) := p.q_lo.trans p.T_lo
  have X5 : p.X ^ 5 ≤ p.H ^ 3 := by
    rw [p.H_eq, ← pow_mul]; exact pow_le_pow_right₀ X1 (by decide)
  have hpos : 0 ≤ 1 + log r + log c + log d := by
    linarith [Real.log_natCast_nonneg r, Real.log_natCast_nonneg c, Real.log_natCast_nonneg d]
  have hb : 1 + log r + log c + log d ≤ 4 * p.T := by
    linarith only [one_le_pow₀ H1 (n := 3), hr,hc,hd,H3,X5]
  have lo : p.T * p.X ^ 995 ≤ p.height i := by
    cases i
    · rw [Params.height, p.H_eq]; gcongr; norm_num
    · exact le_rfl
  refine le_trans ?_ lo
  calc
    _ ≤ p.X ^ 300 * (4 * p.T) :=
      mul_le_mul (threshold p) hb hpos (by positivity)
    _ ≤ p.X ^ 300 * (p.X * p.T) := by gcongr
    _ = (p.T:ℝ) * p.X ^ 301 := by ring
    _ ≤ _ := by gcongr; norm_num

open OAI.NumberTheory.Transcendence.Tensor

set_option maxRecDepth 10500 in
set_option maxHeartbeats 1500000 in
lemma transfer_cost_le_card_primes :
    (1 + (Flat.width p.σ.scene.sites + 1) * 300 / (1 / (2 * p.σ.mstar))) *
      (10 * p.height none) ≤ p.primes.card := by
  have hx : 10^10 ≤ p.X := p.s_lo.trans (p.s_le_k.trans p.k_le_X)
  have hh := p.H_pos
  have H1 := p.one_le_H
  have large : 6010 ≤ p.H := ((by norm_num : (6010:ℝ) ≤ 10^10).trans hx).trans p.X_le_H
  have hs : p.σ.S ≤ p.H := (p.s_le_k.trans p.k_le_X).trans p.X_le_H
  have hm := (mstar p).trans p.X_le_H
  have w := (Cost.Final.width p.σ).trans
    (pow_le_pow_left₀ (zero_le_one.trans p.σ.one_le_S) hs 21)
  rw [Params.height, one_div, div_inv_eq_mul]
  refine le_trans ?_ p.primes_card
  calc
    _ ≤ (1 + p.H ^ 21 * 300 * (2 * p.H)) * (10 * (p.H ^ 5 * p.H)) := by
      have ht := p.T_hi
      have ht0 := p.T_pos
      gcongr
    _ = 10 * p.H^6 + 6000 * p.H^28 := by ring
    _ ≤ 6010 * p.H^28 := by linarith only [pow_le_pow_right₀ H1 (by decide : 6 ≤ 28)]
    _ ≤ p.H * p.H^28 := by gcongr
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ H1 (by decide)
end OAI.NumberTheory.ABC.Effective.Price
end
