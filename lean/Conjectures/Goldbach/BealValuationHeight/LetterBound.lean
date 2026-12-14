import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Packing
import Conjectures.Goldbach.BealValuationHeight.Transports

/-
Adapted for v4.36.0 from OpenAI/math at
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Copyright OpenAI. Apache License 2.0, see LICENSE in that work.
Source module names are retained below. Imports have been regrouped,
with explicit instances, updated lemmas and proofs.
-/

open OAI.NumberTheory.Transcendence.Arith.SclHeight
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Fold
open Real

private lemma powerCap (x : ℝ) (hx : 1000 ≤ x) (n : ℕ) (hn : n ≤ 200) :
    x ^ n ≤ exp (x ^ 20) := by
  have hx0 : 0 < x := by linarith
  have hn' : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn : (n : ℝ) ≤ 200) (by linarith)
  rw [← exp_log (pow_pos hx0 n), exp_le_exp, log_pow]
  calc
    _ ≤ (n : ℝ) * x := mul_le_mul_of_nonneg_left (log_le_self hx0.le) (by positivity)
    _ ≤ x * x := mul_le_mul_of_nonneg_right hn' hx0.le
    _ ≤ x ^ 20 := by rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by decide)

private lemma logCap (x z : ℝ) (hx : 1000 ≤ x) (hz : 0 < z)
    (hle : z ≤ exp (x ^ 20) ^ 4) : log z ≤ x ^ 21 := by
  apply (log_le_log hz hle).trans
  rw [log_pow, log_exp, pow_succ' x 20]
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 12000 in
theorem letterCost (p : Params) (m ν : ℕ) (ℓ : p.primes) (t : ℤ)
    (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
    (hν : (ν : ℝ) ≤ 1 / p.X ^ 80 * p.q) (ht : |(t : ℝ)| ≤ exp (p.X ^ 20)) :
    10 * (m : ℝ) * ν * log (2 + (m : ℝ) + |(t : ℝ)|) +
    log (1 + (ℓ.val : ℝ) * m * ν) ≤ p.q * p.X ^ 150 := by
  have sx := p.s_le_k.trans p.k_le_X
  have big : 1000 ≤ p.X := (le_trans (by norm_num) p.s_lo).trans sx
  have X := p.one_le_X
  have Xp := p.X_pos
  have Hp := p.H_pos
  have hm' : (m : ℝ) ≤ 12 * p.X ^ 2 * p.X ^ 160 := by
    apply hm.trans
    rw [one_div, inv_pow, div_inv_eq_mul, ← pow_mul]
    gcongr
  let E := exp (p.X ^ 20)
  have EX : p.X ≤ E := by simpa [E] using powerCap p.X big 1 (by decide)
  have E4 : 4 ≤ E := (by linarith : 4 ≤ p.X).trans EX
  have E1 : 1 ≤ E := X.trans EX
  have hmE : (m : ℝ) ≤ E := calc
    _ ≤ 12 * p.X ^ 2 * p.X ^ 160 := hm'
    _ ≤ p.X * p.X ^ 2 * p.X ^ 160 := by gcongr; linarith
    _ = p.X ^ 163 := by ring
    _ ≤ E := powerCap p.X big _ (by decide)
  have hH : p.H ^ 100 ≤ E := by
    unfold E
    rw [← exp_log (pow_pos Hp 100), exp_le_exp, log_pow]
    apply le_trans (b := p.X ^ 2) _ (pow_le_pow_right₀ X (by decide))
    rw [sq]
    exact (mul_le_mul_of_nonneg_left p.log_H (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) Xp.le)
  have hl : (ℓ.val : ℝ) ≤ E := (p.prime_hi ℓ).trans hH
  have hc : 1 / p.X ^ 80 ≤ 1 := one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ X) |>.trans (by norm_num)
  have hv' : (ν : ℝ) ≤ p.q := hν.trans (mul_le_of_le_one_left (by positivity) hc)
  have hvE : (ν : ℝ) ≤ E := hv'.trans (p.q_hi.trans ((pow_le_pow_right₀ p.one_le_H (by decide)).trans hH))
  have hEpos : 0 ≤ E := by linarith
  have maxlog : log (2 + (m : ℝ) + |(t : ℝ)|) ≤ p.X ^ 21 := by
    apply logCap p.X _ big (by positivity)
    calc
      _ ≤ 4 * E := by change _ ≤ E at ht; linarith only [ht,hmE,E4]
      _ ≤ E * E := mul_le_mul_of_nonneg_right E4 hEpos
      _ ≤ E ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ E1 (by decide)
  have auxlog : log (1 + (ℓ.val : ℝ) * m * ν) ≤ p.X ^ 21 := by
    apply logCap p.X _ big (by positivity)
    calc
      _ ≤ 1 + E * E * E := by gcongr
      _ ≤ 2 * E ^ 3 := by linarith only [one_le_pow₀ (n := 3) E1]
      _ ≤ E * E ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = E ^ 4 := by ring
  have q1 : (1 : ℝ) ≤ p.q := (one_le_pow₀ p.one_le_H).trans p.q_lo
  have main : 10 * (m : ℝ) * ν * log (2 + (m : ℝ) + |(t : ℝ)|) ≤
      120 * ((p.q : ℝ) * p.X ^ 103) := by
    apply (mul_le_mul_of_nonneg_left maxlog (by positivity : (0:ℝ) ≤ 10 * m * ν)).trans
    calc
      _ ≤ 10 * (12 * p.X ^ 2 * p.X ^ 160) * (1 / p.X ^ 80 * p.q) * p.X ^ 21 := by gcongr
      _ = _ := by field_simp; ring
  have aux : p.X ^ 21 ≤ (p.q : ℝ) * p.X ^ 103 :=
    (pow_le_pow_right₀ X (by decide : 21 ≤ 103)).trans (le_mul_of_one_le_left (by positivity) q1)
  calc
    _ ≤ 121 * ((p.q : ℝ) * p.X ^ 103) := by linarith only [main, auxlog, aux]
    _ ≤ p.X * ((p.q : ℝ) * p.X ^ 103) := by gcongr; linarith
    _ = (p.q : ℝ) * p.X ^ 104 := by ring
    _ ≤ _ := by gcongr; all_goals first | exact X | decide

end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
