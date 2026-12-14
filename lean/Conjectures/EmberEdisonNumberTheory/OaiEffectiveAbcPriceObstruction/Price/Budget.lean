import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part110FocusResult
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Bounds
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcPriceObstruction.Primes
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part111MarkedResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Price/Budget.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective.Price

open ABC
open Real (exp log)

variable (p : Params)

private lemma s_le_X : (p.s : ℝ) ≤ p.X := p.s_le_k.trans p.k_le_X

private lemma enough_X : (1001 : ℝ) ≤ p.X :=
  ((by norm_num : (1001 : ℝ) ≤ 10 ^ 10).trans p.s_lo).trans (s_le_X p)

private lemma X_pow_nonneg (n : ℕ) : 0 ≤ p.X ^ n := pow_nonneg p.X_pos.le n

private lemma mstar : (p.σ.mstar : ℝ) ≤ p.X := by
  have hs : (p.s : ℝ) ^ 200 ≤ p.k :=
    (pow_le_pow_right₀ p.one_le_s (by decide : 200 ≤ 300)).trans p.s_pow
  have hk : (101 : ℝ) ≤ p.k :=
    ((by norm_num : (101 : ℝ) ≤ 10 ^ 10).trans p.s_lo).trans p.s_le_k
  have hlog : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp : 100 * (p.k : ℝ) ^ 6 * (p.s : ℝ) ^ 200 + log 2 ≤ (p.k : ℝ) ^ 10000 := by
    calc
      _ ≤ 100 * (p.k : ℝ) ^ 6 * p.k + 1 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) hlog
      _ = 100 * (p.k : ℝ) ^ 7 + 1 := by ring
      _ ≤ 101 * (p.k : ℝ) ^ 7 := by linarith only [one_le_pow₀ (n := 7) p.one_le_k]
      _ ≤ (p.k : ℝ) * (p.k : ℝ) ^ 7 := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (p.k : ℝ) ^ 8 := by ring
      _ ≤ (p.k : ℝ) ^ 10000 := pow_le_pow_right₀ p.one_le_k (by decide)
  calc
    _ ≤ 2 * exp (100 * (p.k : ℝ) ^ 6 * (p.s : ℝ) ^ 200) := by
      simpa only [Scale.B_eq, Params.σ, Nat.cast_pow] using p.σ.mstar_le
    _ = exp (100 * (p.k : ℝ) ^ 6 * (p.s : ℝ) ^ 200 + log 2) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
    _ ≤ exp ((p.k : ℝ) ^ 10000) := Real.exp_le_exp.mpr hexp
    _ ≤ p.X := p.X_lo

set_option maxRecDepth 8192 in
lemma height_gap (ℓ : p.primes) :
    p.σ.separation * p.height (some ℓ) ≤ p.height none := by
  have hSep : p.σ.separation ≤ p.X ^ 5 := by
    rw [Scale.separation, Scale.zeta, one_div, div_inv_eq_mul]
    change 1 + 64 * (p.σ.mstar : ℝ) * (p.s : ℝ) ≤ p.X ^ 5
    calc
      _ ≤ 1 + 64 * p.X * p.X := by
        exact add_le_add le_rfl (mul_le_mul
          (mul_le_mul_of_nonneg_left (mstar p) (by norm_num : (0 : ℝ) ≤ 64)) (s_le_X p)
          p.s_pos.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) p.X_pos.le))
      _ ≤ 65 * p.X ^ 2 := by nlinarith only [one_le_pow₀ (n := 2) p.one_le_X]
      _ ≤ p.X * p.X ^ 2 :=
        mul_le_mul_of_nonneg_right ((by norm_num : (65 : ℝ) ≤ 1001).trans (enough_X p)) (X_pow_nonneg p 2)
      _ = p.X ^ 3 := by ring
      _ ≤ p.X ^ 5 := pow_le_pow_right₀ p.one_le_X (by decide)
  rw [Params.height, Params.height, p.H_eq]
  calc
    _ ≤ p.X ^ 5 * ((p.T : ℝ) * p.X ^ 995) :=
      mul_le_mul_of_nonneg_right hSep (mul_nonneg p.T_pos.le (X_pow_nonneg p 995))
    _ = (p.T : ℝ) * p.X ^ 1000 := by ring

set_option maxRecDepth 8192 in
private lemma threshold : Cost.threshold p.σ ≤ p.X ^ 300 := by
  have hn : (p.σ.n : ℝ) ≤ p.X ^ 6 := by
    simpa only [Params.σ, Nat.cast_pow] using pow_le_pow_left₀ p.k_pos.le p.k_le_X 6
  have hB : p.σ.B ≤ p.X ^ 200 := by
    rw [p.σ.B_eq]
    exact pow_le_pow_left₀ p.s_pos.le (s_le_X p) 200
  have hMask : p.σ.cmask ≤ p.X ^ 20 := by
    exact pow_le_pow_left₀ p.s_pos.le (s_le_X p) 20
  have hnB : (p.σ.n : ℝ) * p.σ.B ≤ p.X ^ 206 := by
    rw [show p.X ^ 206 = p.X ^ 6 * p.X ^ 200 by ring]
    exact mul_le_mul hn hB p.σ.B_pos.le (X_pow_nonneg p 6)
  have hN : log p.σ.N ≤ 1001 * p.X ^ 206 := by
    calc
      _ ≤ 1001 * p.σ.n * p.σ.B := p.σ.log_N_le
      _ = 1001 * ((p.σ.n : ℝ) * p.σ.B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnB (by norm_num)
  have hNMask : (p.σ.n : ℝ) * (p.σ.cmask * p.σ.B) ≤ p.X ^ 226 := by
    rw [show p.X ^ 226 = p.X ^ 6 * (p.X ^ 20 * p.X ^ 200) by ring]
    exact mul_le_mul hn (mul_le_mul hMask hB p.σ.B_pos.le (X_pow_nonneg p 20))
      (mul_nonneg p.σ.cmask_pos.le p.σ.B_pos.le) (X_pow_nonneg p 6)
  have hLogS : log p.σ.S ≤ p.X := (Real.log_le_self p.σ.S_pos.le).trans (s_le_X p)
  have hI : Cost.intercept p.σ ≤ p.X ^ 227 := by
    unfold Cost.intercept
    calc
      _ ≤ p.X ^ 206 + 1001 * p.X ^ 206 + p.X + p.X ^ 226 := by
        exact add_le_add (add_le_add (add_le_add hnB hN) hLogS) hNMask
      _ ≤ 1004 * p.X ^ 226 := by
        linarith only [pow_le_pow_right₀ p.one_le_X (by decide : 206 ≤ 226),
          le_self_pow₀ p.one_le_X (by decide : 226 ≠ 0)]
      _ ≤ p.X * p.X ^ 226 := by
        apply mul_le_mul_of_nonneg_right _ (X_pow_nonneg p 226)
        exact ((by norm_num : (1004 : ℝ) ≤ 10 ^ 10).trans p.s_lo).trans (s_le_X p)
      _ = p.X ^ 227 := by ring
  have hInside : Cost.intercept p.σ + 2 * p.σ.n ≤ 3 * p.X ^ 227 := by
    refine (add_le_add hI (mul_le_mul_of_nonneg_left hn (by norm_num))).trans ?_
    linarith only [pow_le_pow_right₀ p.one_le_X (by decide : 6 ≤ 227)]
  have hTerm : (p.σ.mstar : ℝ) * (Cost.intercept p.σ + 2 * p.σ.n) ≤ 3 * p.X ^ 228 := by
    calc
      _ ≤ (p.σ.mstar : ℝ) * (3 * p.X ^ 227) :=
        mul_le_mul_of_nonneg_left hInside (Nat.cast_nonneg _)
      _ ≤ p.X * (3 * p.X ^ 227) :=
        mul_le_mul_of_nonneg_right (mstar p) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (X_pow_nonneg p 227))
      _ = 3 * p.X ^ 228 := by ring
  have hLogM : log (p.σ.mstar : ℝ) ≤ p.X := (Real.log_le_self (Nat.cast_nonneg _)).trans (mstar p)
  have hCoeff : 16 + 8 * (log p.σ.mstar + p.σ.mstar * (Cost.intercept p.σ + 2 * p.σ.n))
      ≤ 48 * p.X ^ 228 := by
    have hsum : log p.σ.mstar + p.σ.mstar * (Cost.intercept p.σ + 2 * p.σ.n)
        ≤ p.X + 3 * p.X ^ 228 := add_le_add hLogM hTerm
    refine (add_le_add (show (16 : ℝ) ≤ 16 from le_rfl)
      (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 8))).trans ?_
    linarith only [one_le_pow₀ (n := 228) p.one_le_X, le_self_pow₀ p.one_le_X (by decide : 228 ≠ 0)]
  rw [Cost.threshold, Scale.zeta, one_div, div_inv_eq_mul]
  calc
    _ ≤ (48 * p.X ^ 228) * (p.s : ℝ) := mul_le_mul_of_nonneg_right hCoeff p.s_pos.le
    _ ≤ (48 * p.X ^ 228) * p.X :=
      mul_le_mul_of_nonneg_left (s_le_X p) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) (X_pow_nonneg p 228))
    _ = 48 * p.X ^ 229 := by ring
    _ ≤ p.X * p.X ^ 229 :=
      mul_le_mul_of_nonneg_right ((by norm_num : (48 : ℝ) ≤ 1001).trans (enough_X p)) (X_pow_nonneg p 229)
    _ = p.X ^ 230 := by ring
    _ ≤ p.X ^ 300 := pow_le_pow_right₀ p.one_le_X (by decide)

set_option maxRecDepth 8192 in
lemma tall_height (r c d : ℕ) (hr : log r ≤ p.X ^ 5) (hc : log c ≤ p.X ^ 5)
    (hd : log d ≤ p.H ^ 3) (i : p.Label) :
    Cost.threshold p.σ * (1 + log r + log c + log d) ≤ p.height i := by
  have lo : (p.T : ℝ) * p.X ^ 995 ≤ p.height i := by
    cases i with
    | none =>
      rw [Params.height, p.H_eq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.one_le_X (by decide)) p.T_pos.le
    | some ℓ => exact le_rfl
  have hT : p.H ^ 3 ≤ p.T := p.q_lo.trans p.T_lo
  have hX5 : p.X ^ 5 ≤ p.H ^ 3 := by
    rw [p.H_eq, ← pow_mul]
    exact pow_le_pow_right₀ p.one_le_X (by decide)
  have hT1 : (1 : ℝ) ≤ p.T := (one_le_pow₀ p.one_le_H).trans hT
  have hSize : 1 + log r + log c + log d ≤ 4 * (p.T : ℝ) := by
    linarith only [hT1, hr.trans (hX5.trans hT), hc.trans (hX5.trans hT), hd.trans hT]
  have hSizeNonneg : 0 ≤ 1 + log r + log c + log d := by
    linarith only [Real.log_natCast_nonneg r, Real.log_natCast_nonneg c, Real.log_natCast_nonneg d]
  calc
    _ ≤ p.X ^ 300 * (1 + log r + log c + log d) :=
      mul_le_mul_of_nonneg_right (threshold p) hSizeNonneg
    _ ≤ p.X ^ 300 * (4 * (p.T : ℝ)) := mul_le_mul_of_nonneg_left hSize (X_pow_nonneg p 300)
    _ = (p.T : ℝ) * (4 * p.X ^ 300) := by ring
    _ ≤ (p.T : ℝ) * (p.X * p.X ^ 300) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((by norm_num : (4 : ℝ) ≤ 1001).trans (enough_X p)) (X_pow_nonneg p 300))
      p.T_pos.le
    _ = (p.T : ℝ) * p.X ^ 301 := by ring
    _ ≤ (p.T : ℝ) * p.X ^ 995 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.one_le_X (by decide)) p.T_pos.le
    _ ≤ _ := lo

open OAI.NumberTheory.Transcendence.Tensor

set_option maxRecDepth 8192 in
lemma transfer_cost_le_card_primes :
    (1 + (Flat.width p.σ.scene.sites + 1) * 300 / (1 / (2 * p.σ.mstar))) *
      (10 * p.height none) ≤ p.primes.card := by
  have hWidth : Flat.width p.σ.scene.sites + 1 ≤ p.X ^ 21 :=
    (Cost.Final.width p.σ).trans (pow_le_pow_left₀ p.s_pos.le (s_le_X p) 21)
  have hBudget : (1 + (Flat.width p.σ.scene.sites + 1) * 300 / (1 / (2 * p.σ.mstar)))
      ≤ p.X ^ 23 := by
    rw [one_div, div_inv_eq_mul]
    calc
      _ ≤ 1 + (p.X ^ 21 * 300) * (2 * p.X) := by
        refine add_le_add le_rfl ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_right hWidth (by norm_num))
          (mul_le_mul_of_nonneg_left (mstar p) (by norm_num : (0 : ℝ) ≤ 2))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _))
          (mul_nonneg (X_pow_nonneg p 21) (by norm_num : (0 : ℝ) ≤ 300))
      _ = 1 + 600 * p.X ^ 22 := by ring
      _ ≤ 601 * p.X ^ 22 := by linarith only [one_le_pow₀ (n := 22) p.one_le_X]
      _ ≤ p.X * p.X ^ 22 :=
        mul_le_mul_of_nonneg_right ((by norm_num : (601 : ℝ) ≤ 1001).trans (enough_X p)) (X_pow_nonneg p 22)
      _ = p.X ^ 23 := by ring
  have hXH : p.X ^ 23 ≤ p.H := by
    rw [p.H_eq]
    exact pow_le_pow_right₀ p.one_le_X (by decide)
  have hTen : (10 : ℝ) ≤ p.H := ((by norm_num : (10 : ℝ) ≤ 1001).trans (enough_X p)).trans p.X_le_H
  rw [Params.height]
  calc
    _ ≤ p.X ^ 23 * (10 * ((p.T : ℝ) * p.H)) :=
      mul_le_mul_of_nonneg_right hBudget (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (mul_nonneg p.T_pos.le p.H_pos.le))
    _ ≤ p.H * (p.H * (p.H ^ 5 * p.H)) :=
      mul_le_mul hXH (mul_le_mul hTen (mul_le_mul_of_nonneg_right p.T_hi p.H_pos.le)
        (mul_nonneg p.T_pos.le p.H_pos.le) p.H_pos.le)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (mul_nonneg p.T_pos.le p.H_pos.le)) p.H_pos.le
    _ = p.H ^ 8 := by ring
    _ ≤ p.H ^ 90 := pow_le_pow_right₀ p.one_le_H (by decide)
    _ ≤ _ := p.primes_card

end OAI.NumberTheory.ABC.Effective.Price
