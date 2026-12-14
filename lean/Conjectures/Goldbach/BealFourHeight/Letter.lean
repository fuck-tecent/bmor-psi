import Conjectures.Goldbach.BealFourHeight.Powers
import Conjectures.Goldbach.BealFourHeight.CompareFacts
import Conjectures.Goldbach.BealFourHeight.Stable

open OAI.NumberTheory.Transcendence.Arith.Scl
/-
Adapted from OpenAI/math (Apache License 2.0, https://github.com/openai/math).
Regrouped for version 4.36.0, with explicit instances and arithmetic proofs.
-/
-- Effective/Fold/CongruenceBridge.lean
section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

section

variable {p : Params} {L : ℝ} {m ν : ℕ}
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2600000 in
private lemma letterBound (ℓ : p.primes) (t : ℤ) (ht : |(t:ℝ)| ≤ exp (p.X ^ 20))
    (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
    (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν) :
    10 * (m:ℝ) * ν * log (2 + m + |(t:ℝ)|) + log (1 + (ℓ.val:ℝ) * m * ν) ≤ p.q * p.X ^ 150 := by
  have sx := p.s_le_k.trans p.k_le_X
  have hx : 10^10 ≤ p.X := p.s_lo.trans sx
  have hX := p.X_pos
  have X1 := p.one_le_X
  have c : 1024 ≤ p.X := (by norm_num : (1024:ℝ) ≤ 10^10).trans hx
  have q1 : (1:ℝ) ≤ p.q := (one_le_pow₀ p.one_le_H).trans p.q_lo
  have mx : (m : ℝ) ≤ p.X ^ 163 := by
    refine hm.trans ?_
    rw [one_div, inv_pow, div_inv_eq_mul]
    calc
      _ ≤ p.X * p.X^2 * (p.X^80)^2 := by gcongr; linarith
      _ = _ := by ring
  have hmn : (m:ℝ) * ν ≤ p.X ^ 83 * p.q := by
    refine (mul_le_mul mx fit.many (Nat.cast_nonneg ν) (by positivity)).trans ?_
    field_simp
    <;> norm_num
  have small : (m : ℝ) ≤ exp (p.X ^ 20) := by
    refine mx.trans ?_
    rw [← log_le_iff_le_exp (by positivity), log_pow]
    refine le_trans ?_ (pow_le_pow_right₀ X1 (by decide : 2 ≤ 20))
    rw [sq]
    apply mul_le_mul _ (log_le_self hX.le) (log_nonneg X1) hX.le
    norm_num; linarith
  have hl : log (2 + (m:ℝ) + |(t:ℝ)|) ≤ p.X ^ 21 := by
    have he : 1 ≤ exp (p.X ^ 20) := one_le_exp (by positivity)
    refine (Real.log_le_log (by positivity) (show 2 + (m:ℝ) + |(t:ℝ)| ≤
      4 * exp (p.X ^ 20) by linarith)).trans ?_
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
    have h2 := one_le_pow₀ X1 (n := 20)
    have h3 : 5 * p.X^20 ≤ p.X ^ 21 := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  have h1 : 10 * (m:ℝ) * ν * log (2 + m + |(t:ℝ)|) ≤ p.q * p.X ^ 130 := by
    rw [mul_assoc 10]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    calc
      _ ≤ p.X * (p.X ^ 83 * p.q) * p.X ^ 21 := by gcongr; linarith
      _ = (p.q : ℝ) * p.X ^ 105 := by ring
      _ ≤ _ := by gcongr; norm_num
  have h2 : log (1 + (ℓ.val:ℝ) * m * ν) ≤ p.q * p.X ^ 130 := by
    have hh := p.H_pos
    have hq := p.q_pos
    have a1 := one_le_pow₀ p.one_le_H (n := 100)
    have a2 := one_le_pow₀ X1 (n := 83)
    have h0 := one_le_mul_of_one_le_of_one_le a1 (one_le_mul_of_one_le_of_one_le a2 q1)
    have hab : (ℓ.val : ℝ) * m * ν ≤ p.H ^ 100 * (p.X ^ 83 * p.q) := by
      rw [mul_assoc]; exact mul_le_mul (p.prime_hi ℓ) hmn (by positivity) (by positivity)
    refine (Real.log_le_log (by positivity) (show 1 + (ℓ.val:ℝ) * m * ν ≤
      2 * (p.H ^ 100 * (p.X ^ 83 * p.q)) by linarith)).trans ?_
    rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) hq.ne', log_pow, log_pow]
    have lq := log_le_log hq p.q_hi
    rw [log_pow] at lq
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) q1)
    refine le_trans ?_ (pow_le_pow_right₀ X1 (by decide : 2 ≤ 130))
    have sq' := mul_le_mul_of_nonneg_right c hX.le
    rw [sq]
    norm_num at lq ⊢
    linarith only [sq', log_le_self (by norm_num : (0:ℝ) ≤ 2), p.log_H, lq, c, log_le_self hX.le]
  refine (add_le_add h1 h2).trans ?_
  rw [← mul_add, ← two_mul, mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ p.q_pos.le
  refine le_trans (mul_le_mul_of_nonneg_left (show 2 ≤ p.X by linarith) (pow_nonneg p.X_pos.le _)) ?_
  rw [← pow_succ]; exact pow_le_pow_right₀ X1 (by decide)

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)
include hL hm fit
variable (hP : P.Strong p.σ.a p.q)
include hP

set_option maxRecDepth 10500 in
set_option maxHeartbeats 1500000 in
lemma letter (ℓ : p.primes) :
    ∀ a ∈ alphabet p.s ℓ (p.X ^ 20),
      Match (fun b : (Box p.s L × Hermite.Slot m ν) => b.1.val) (fun b => b.1.val * a) (1 / p.X ^ 70) ∧
      IdTrip P ℓ (fun b : (Box p.s L × Hermite.Slot m ν) => b.1.val) (fun b => b.1.val * a)
        (p.q * p.X ^ 150) ((1 / p.X ^ 70) + 2 * (1 / p.X ^ 70)) := by
  have sx := p.s_le_k.trans p.k_le_X
  have hx : 10^10 ≤ p.X := p.s_lo.trans sx
  have hX := p.X_pos
  have X1 := p.one_le_X
  have c : 1024 ≤ p.X := (by norm_num : (1024:ℝ) ≤ 10^10).trans hx
  have mx : (m : ℝ) ≤ p.X ^ 163 := by
    refine hm.trans ?_
    rw [one_div, inv_pow, div_inv_eq_mul]
    calc
      _ ≤ p.X * p.X^2 * (p.X^80)^2 := by gcongr; linarith
      _ = _ := by ring
  have small : (m : ℝ) ≤ exp (p.X ^ 20) := by
    refine mx.trans ?_
    rw [← log_le_iff_le_exp (by positivity), log_pow]
    refine le_trans ?_ (pow_le_pow_right₀ X1 (by decide : 2 ≤ 20))
    rw [sq]
    apply mul_le_mul _ (log_le_self hX.le) (log_nonneg X1) hX.le
    norm_num; linarith
  rintro _ ⟨i, t, ht, hd, rfl⟩
  have hW : 0 ≤ (p.X ^ 20) := pow_nonneg p.X_pos.le _
  refine ⟨match_batch (fun _ => stable hL (Tiny.simple i hW ht)), ?_⟩

  have offsets : Match (fun b : (Box p.s L × Hermite.Slot m ν) => b.1.val)
      (fun b => b.1.val * simple i (b.2.1.val : ℤ)) (1 / p.X ^ 70) := by
    refine match_batch fun j => ?_
    change Match Box.val (fun g : Box p.s L => g.val * simple i (j.1.val : ℤ)) (1 / p.X ^ 70)
    refine stable hL (Tiny.simple i hW ?_)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr j.1.isLt.le).trans small
  refine IdTrip.rematch (· * simple i t) offsets (IdTrip.batch fun g => ?_)
  simp only [Function.comp_apply, mul_assoc, ← simple_add, add_comm _ t]
  refine (hermite_idTrip fit P hP i g.val t ℓ (p.prime ℓ) ?_ hd).mono ?_ ?_
  · apply (Nat.cast_le (α := ℝ)).mp
    refine mx.trans (le_trans ?_ (p.prime_lo ℓ))
    rw [p.H_eq, ← pow_mul]
    exact pow_le_pow_right₀ X1 (by decide)
  · exact letterBound ℓ t ht hm fit
  · unfold Scale.a
    change 10 * (p.s : ℝ)^3 * (1 / p.X^80) / (1 / (p.s : ℝ)^7) ≤ 1 / p.X^70
    have ht1 : 10 * (p.s : ℝ)^10 ≤ p.X ^ 10 := by
      have h10 : (10:ℝ) ≤ p.s := (by norm_num : (10:ℝ) ≤ 10^10).trans p.s_lo
      calc
        _ ≤ (p.s : ℝ) * (p.s : ℝ)^10 := by gcongr
        _ = (p.s : ℝ)^11 := (pow_succ' _ _).symm
        _ ≤ (p.s : ℝ)^300 := pow_le_pow_right₀ p.one_le_s (by decide)
        _ ≤ p.X := p.s_pow.trans p.k_le_X
        _ ≤ _ := le_self_pow₀ X1 (by decide)
    have hs := p.s_pos
    field_simp
    <;> linarith only [ht1]

end
end OAI.NumberTheory.ABC.Effective.Fold
end
end
