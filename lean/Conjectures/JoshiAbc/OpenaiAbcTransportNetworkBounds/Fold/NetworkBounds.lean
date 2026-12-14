import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcTransportGrid.Fold.BoxScales
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldBoxExpansion.Fold.ExpansionBounds
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Bounds
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part078BoxMain

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective.Fold.Plan

open ABC Transport Real

variable {p : Params} (r : Plan p)

set_option maxRecDepth 8192 in
private lemma small_s {c : ℝ} (h : c ≤ 10 ^ 10) : c ≤ (p.s : ℝ) := h.trans p.s_lo

set_option maxRecDepth 8192 in
private lemma sX : (p.s : ℝ) ≤ p.X := p.s_le_k.trans p.k_le_X

set_option maxRecDepth 8192 in
private lemma Xpower {a b : ℕ} (h : a ≤ b) : p.X ^ a ≤ p.X ^ b :=
  pow_le_pow_right₀ p.one_le_X h

set_option maxRecDepth 8192 in
private lemma spower {a b : ℕ} (h : a ≤ b) : (p.s : ℝ) ^ a ≤ (p.s : ℝ) ^ b :=
  pow_le_pow_right₀ p.one_le_s h

set_option maxRecDepth 8192 in
private lemma small_X {c : ℝ} (h : c ≤ 10 ^ 10) : c ≤ p.X := (small_s h).trans sX

set_option maxRecDepth 8192 in
private lemma scale1000 : 1000 ≤ p.s := by
  exact_mod_cast (small_s (p := p) (by norm_num : (1000 : ℝ) ≤ 10 ^ 10))

set_option maxRecDepth 8192 in
private lemma twice_s (a : ℕ) : 2 * (p.s : ℝ) ^ a ≤ (p.s : ℝ) ^ (a + 1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (small_s (by norm_num)) (pow_nonneg p.s_pos.le a)

set_option maxRecDepth 8192 in
private lemma twice_X (a : ℕ) : 2 * p.X ^ a ≤ p.X ^ (a + 1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (small_X (by norm_num)) (pow_nonneg p.X_pos.le a)

set_option maxRecDepth 8192 in
theorem source_range : (p.s : ℝ) ^ 56 ≤ r.start ∧ r.start ≤ (p.s : ℝ) ^ 220 := by
  rw [r.bounds.1]
  refine ⟨(spower (by decide : 56 ≤ 196)).trans
    (le_mul_of_one_le_left (pow_nonneg p.s_pos.le 196) (by norm_num)), ?_⟩
  calc
    _ ≤ (p.s : ℝ) * (p.s : ℝ) ^ 196 :=
      mul_le_mul_of_nonneg_right (small_s (by norm_num)) (pow_nonneg p.s_pos.le 196)
    _ = (p.s : ℝ) ^ 197 := by rw [← pow_succ']
    _ ≤ _ := spower (by decide)

set_option maxRecDepth 8192 in
theorem hub_range : (p.s : ℝ) ^ 56 ≤ r.hub ∧ r.hub ≤ (p.s : ℝ) ^ 220 :=
  ⟨(spower (by decide : 56 ≤ 214)).trans r.bounds.2.1,
    r.bounds.2.2.1.trans ((twice_s 214).trans (spower (by decide : 215 ≤ 220)))⟩

set_option maxRecDepth 8192 in
theorem hub_limit : r.hub ≤ p.X ^ 1000 :=
  r.hub_range.2.trans <| (pow_le_pow_left₀ p.s_pos.le sX 220).trans (Xpower (by decide : 220 ≤ 1000))

set_option maxRecDepth 8192 in
theorem far_limit : r.far ≤ p.X ^ 1000 := by
  have k20 : (20 : ℝ) ≤ p.k := (small_s (by norm_num)).trans p.s_le_k
  have h : 2 * (10 * p.H / p.k) ≤ p.H := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ p.k_pos).mpr
    calc
      _ = p.H * 20 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k20 p.H_pos.le
  exact (r.bounds.2.2.2.2.1.trans h).trans_eq p.H_eq

set_option maxRecDepth 8192 in
theorem pad_limit : r.pad ≤ p.X ^ 101 := r.bounds.2.2.2.2.2.2.trans (twice_X 100)

set_option maxRecDepth 8192 in
theorem far_large : (p.s : ℝ) ^ 214 ≤ r.far := by
  refine le_trans ?_ r.bounds.2.2.2.1
  apply (le_div_iff₀ p.k_pos).mpr
  have hs : (p.s : ℝ) ^ 214 ≤ p.k := (spower (by decide : 214 ≤ 300)).trans p.s_pow
  have hk : (p.k : ℝ) ^ 2 ≤ p.X :=
    (pow_le_pow_right₀ p.one_le_k (by decide : 2 ≤ 10000)).trans p.k_pow_le
  calc
    _ ≤ (p.k : ℝ) * p.k := mul_le_mul_of_nonneg_right hs p.k_pos.le
    _ = (p.k : ℝ) ^ 2 := by rw [pow_two]
    _ ≤ p.H := hk.trans p.X_le_H
    _ ≤ _ := by linarith only [p.H_pos]

set_option maxRecDepth 8192 in
theorem far_half : 3 * p.H / p.k ≤ r.far / 2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have h := r.bounds.2.2.2.1
  rw [mul_div_assoc] at h ⊢
  linarith only [h, (div_pos p.H_pos p.k_pos)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem start_box : log (Fintype.card (Box p.s r.start)) ≤ p.σ.B := by
  refine (boxTheorems.log_card scale1000
    ((spower (by decide : 4 ≤ 56)).trans r.source_range.1)).trans ?_
  rw [Scale.B_eq, p.bounds.2.2.2.2.2.2.2.1]
  rw [r.bounds.1]
  calc
    _ = 2048 * (p.s : ℝ) ^ 199 := by rw [show (199 : ℕ) = 3 + 196 by decide, pow_add]; ring
    _ ≤ (p.s : ℝ) * (p.s : ℝ) ^ 199 :=
      mul_le_mul_of_nonneg_right (small_s (by norm_num)) (pow_nonneg p.s_pos.le 199)
    _ = (p.s : ℝ) ^ 200 := (pow_succ' _ 199).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem hub_box : log (Fintype.card (Box p.s r.hub)) ≤ p.σ.cmask * p.σ.B := by
  refine (boxTheorems.log_card scale1000
    ((spower (by decide : 4 ≤ 56)).trans r.hub_range.1)).trans ?_
  rw [Scale.cmask, Scale.B_eq, p.bounds.2.2.2.2.2.2.2.1, ← pow_add]
  calc
    _ ≤ 4 * (p.s : ℝ) ^ 3 * (2 * (p.s : ℝ) ^ 214) :=
      mul_le_mul_of_nonneg_left r.bounds.2.2.1 (by positivity)
    _ = 8 * (p.s : ℝ) ^ 217 := by rw [show (217 : ℕ) = 3 + 214 by decide, pow_add]; ring
    _ ≤ (p.s : ℝ) * (p.s : ℝ) ^ 217 :=
      mul_le_mul_of_nonneg_right (small_s (by norm_num)) (pow_nonneg p.s_pos.le 217)
    _ = (p.s : ℝ) ^ 218 := (pow_succ' _ 217).symm
    _ ≤ _ := spower (by decide)

set_option maxRecDepth 8192 in
private def heightScale (i : p.Label) : ℝ := i.elim p.H (fun _ => p.X ^ 995)

set_option maxRecDepth 8192 in
private lemma height_scale_lower (i : p.Label) : p.X ^ 995 ≤ heightScale i := by
  cases i with
  | none => simpa only [heightScale, Option.elim_none, p.H_eq] using (Xpower (p := p) (by decide : 995 ≤ 1000))
  | some _ => rfl

set_option maxRecDepth 8192 in
private lemma budget_eq (i : p.Label) :
    p.σ.zeta * p.height i / (8 * p.σ.n) / 6 = p.q * heightScale i / (48 * (p.s : ℝ) ^ 4) := by
  cases i <;>
    simp only [heightScale, Option.elim_none, Option.elim_some, Params.height, Scale.zeta, Params.σ,
      Nat.cast_pow, p.T_eq] <;>
    field_simp [p.s_pos.ne', p.k_pos.ne'] <;> ring

set_option maxRecDepth 8192 in
private lemma within_budget (i : p.Label) {u : ℝ}
    (h : 48 * (p.s : ℝ) ^ 4 * u ≤ heightScale i) :
    (p.q : ℝ) * u ≤ p.σ.zeta * p.height i / (8 * p.σ.n) / 6 := by
  rw [budget_eq i]
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 48) (pow_pos p.s_pos 4))).mpr
  calc
    _ = (p.q : ℝ) * (48 * (p.s : ℝ) ^ 4 * u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h p.q_pos.le

set_option maxRecDepth 8192 in
private lemma budget_of_power (i : p.Label) {u : ℝ} (h : u ≤ p.X ^ 610) :
    (p.q : ℝ) * u ≤ p.σ.zeta * p.height i / (8 * p.σ.n) / 6 := by
  apply within_budget i
  calc
    _ ≤ 48 * (p.s : ℝ) ^ 4 * p.X ^ 610 :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (p.X * p.X ^ 4) * p.X ^ 610 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (small_X (by norm_num)) (pow_le_pow_left₀ p.s_pos.le sX 4)
          (pow_nonneg p.s_pos.le 4) p.X_pos.le) (pow_nonneg p.X_pos.le 610)
    _ = p.X ^ 615 := by rw [← pow_succ', ← pow_add]
    _ ≤ _ := (Xpower (by decide : 615 ≤ 995)).trans (height_scale_lower i)

set_option maxRecDepth 8192 in
private lemma hub_margin : 960 * (p.s : ℝ) ^ 4 * exp r.hub ≤ p.k := by
  have h960 : 960 * (p.s : ℝ) ^ 4 ≤ exp ((p.s : ℝ) ^ 299) := by
    calc
      _ ≤ (p.s : ℝ) * (p.s : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (small_s (by norm_num)) (pow_nonneg p.s_pos.le 4)
      _ = (p.s : ℝ) ^ 5 := by rw [← pow_succ']
      _ ≤ (p.s : ℝ) ^ 299 := spower (by decide)
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hhub : r.hub ≤ (p.s : ℝ) ^ 299 := r.hub_range.2.trans (spower (by decide : 220 ≤ 299))
  calc
    _ ≤ exp ((p.s : ℝ) ^ 299) * exp ((p.s : ℝ) ^ 299) :=
      mul_le_mul h960 (Real.exp_le_exp.mpr hhub) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = exp (2 * (p.s : ℝ) ^ 299) := by rw [← Real.exp_add, two_mul]
    _ ≤ p.k := (Real.exp_le_exp.mpr (twice_s 299)).trans p.k_lo

set_option maxRecDepth 8192 in
private lemma exp_hub : exp r.hub ≤ p.k :=
  (Real.exp_le_exp.mpr (r.hub_range.2.trans (spower (by decide : 220 ≤ 300)))).trans p.k_lo

set_option maxRecDepth 8192 in
private lemma exp_start : exp r.start ≤ p.k :=
  (Real.exp_le_exp.mpr (r.source_range.2.trans (spower (by decide : 220 ≤ 300)))).trans p.k_lo

set_option maxRecDepth 8192 in
theorem leg_costs (i : p.Label) :
    labelCost (p.q * r.far * exp r.hub) (p.q * p.X ^ 610) i ≤
      p.σ.zeta * p.height i / (8 * p.σ.n) / 6 ∧
    p.q * r.pad * exp r.hub ≤ p.σ.zeta * p.height i / (8 * p.σ.n) / 6 ∧
    labelCost 0 (p.q * p.X ^ 200) i ≤ p.σ.zeta * p.height i / (8 * p.σ.n) / 6 := by
  have hPad : r.pad * exp r.hub ≤ p.X ^ 610 := by
    calc
      _ ≤ p.X ^ 101 * p.X := mul_le_mul r.pad_limit (r.exp_hub.trans p.k_le_X) (exp_pos _).le
        (pow_nonneg p.X_pos.le 101)
      _ = p.X ^ 102 := by rw [← pow_succ]
      _ ≤ _ := Xpower (by decide)
  refine ⟨?_, ?_, ?_⟩
  · cases i with
    | none =>
      rw [labelCost_none, mul_assoc]
      apply within_budget
      change 48 * (p.s : ℝ) ^ 4 * (r.far * exp r.hub) ≤ p.H
      calc
        _ ≤ 48 * (p.s : ℝ) ^ 4 * ((2 * (10 * p.H / p.k)) * exp r.hub) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right r.bounds.2.2.2.2.1 (exp_pos _).le) (by positivity)
        _ = (p.H / p.k) * (960 * (p.s : ℝ) ^ 4 * exp r.hub) := by ring
        _ ≤ (p.H / p.k) * p.k := mul_le_mul_of_nonneg_left r.hub_margin (div_pos p.H_pos p.k_pos).le
        _ = _ := div_mul_cancel₀ _ p.k_pos.ne'
    | some ℓ => exact budget_of_power (some ℓ) le_rfl
  · rw [mul_assoc]
    exact budget_of_power i hPad
  · cases i with
    | none =>
      simpa only [labelCost_none, mul_zero] using
        budget_of_power (none : p.Label) (u := 0) (pow_nonneg p.X_pos.le 610)
    | some ℓ => exact budget_of_power (some ℓ) (Xpower (by decide : 200 ≤ 610))

set_option maxRecDepth 8192 in
theorem first_cost (i : p.Label) :
    labelCost (p.q * r.hub * exp r.start) (p.q * p.X ^ 610) i ≤
      p.σ.zeta * p.height i / (8 * p.σ.n) := by
  have hh : 0 ≤ p.σ.zeta * p.height i / (8 * p.σ.n) :=
    div_nonneg (mul_nonneg p.σ.zeta_pos.le (p.height_pos i).le) (by positivity)
  refine le_trans ?_ (div_le_self hh (by norm_num : (1 : ℝ) ≤ 6))
  cases i with
  | none =>
    rw [labelCost_none, mul_assoc]
    apply budget_of_power
    have hHub : r.hub ≤ p.X ^ 220 :=
      r.hub_range.2.trans (pow_le_pow_left₀ p.s_pos.le sX 220)
    calc
      _ ≤ p.X ^ 220 * p.X := mul_le_mul hHub (r.exp_start.trans p.k_le_X) (exp_pos _).le
        (pow_nonneg p.X_pos.le 220)
      _ = p.X ^ 221 := by rw [← pow_succ]
      _ ≤ _ := Xpower (by decide)
  | some ℓ => exact budget_of_power (some ℓ) le_rfl

set_option maxRecDepth 8192 in
private lemma long_leak {L c : ℝ} (hL : (p.s : ℝ) ^ 214 ≤ L) (hc : 0 < c) (hc64 : c ≤ 64) :
    exp (-L / (c * p.s)) ≤ exp (-(p.s : ℝ) ^ 211) / 14 := by
  have hs : c ≤ p.s := hc64.trans (small_s (by norm_num))
  have hl : log 14 ≤ (p.s : ℝ) ^ 211 :=
    (Real.log_le_self (by norm_num)).trans ((small_s (by norm_num)).trans (le_self_pow₀ p.one_le_s (by decide)))
  have hdiv : (p.s : ℝ) ^ 212 ≤ L / (c * p.s) := by
    apply (le_div_iff₀ (mul_pos hc p.s_pos)).mpr
    calc
      _ ≤ (p.s : ℝ) ^ 212 * ((p.s : ℝ) * p.s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs p.s_pos.le) (pow_nonneg p.s_pos.le 212)
      _ = (p.s : ℝ) ^ 214 := by rw [← pow_two, ← pow_add]
      _ ≤ L := hL
  have h : (p.s : ℝ) ^ 211 + log 14 ≤ L / (c * p.s) := by
    refine le_trans ?_ ((twice_s 211).trans hdiv)
    linarith only [hl]
  calc
    _ ≤ exp (-(p.s : ℝ) ^ 211 - log 14) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [h])
    _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 14)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem leg_leaks :
    2 * exp (-r.hub / (64 * p.s)) ≤ exp (-p.σ.kappa * p.σ.B) / 7 ∧
    exp (-r.far / (16 * p.s)) ≤ exp (-p.σ.kappa * p.σ.B) / 7 ∧
    1 / p.X ^ 50 + 1 / p.X ^ 50 ≤ exp (-p.σ.kappa * p.σ.B) / 7 := by
  have hκ : -p.σ.kappa * p.σ.B = -(p.s : ℝ) ^ 211 := by
    rw [Scale.kappa, Scale.B_eq, p.bounds.2.2.2.2.2.2.2.1, neg_mul, ← pow_add]
  rw [hκ]
  have hHub := long_leak r.bounds.2.1 (by norm_num : (0 : ℝ) < 64) (le_refl 64)
  have hFar := long_leak r.far_large (by norm_num : (0 : ℝ) < 16) (by norm_num : (16 : ℝ) ≤ 64)
  refine ⟨by linarith only [hHub], by linarith only [hFar, exp_pos (-(p.s : ℝ) ^ 211)], ?_⟩
  have hS : (p.s : ℝ) ^ 211 ≤ p.k := (spower (by decide : 211 ≤ 300)).trans p.s_pow
  have h14 : log 14 ≤ p.k := (Real.log_le_self (by norm_num)).trans
    ((small_s (by norm_num)).trans p.s_le_k)
  have hk : 2 * (p.k : ℝ) ≤ (p.k : ℝ) ^ 10000 := by
    refine le_trans ?_ (pow_le_pow_right₀ p.one_le_k (by decide : 2 ≤ 10000))
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right ((small_s (by norm_num : (2 : ℝ) ≤ 10 ^ 10)).trans p.s_le_k) p.k_pos.le
  have he : 14 * exp ((p.s : ℝ) ^ 211) ≤ p.X := by
    calc
      _ = exp (log 14 + (p.s : ℝ) ^ 211) := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 14)]
      _ ≤ exp ((p.k : ℝ) ^ 10000) := Real.exp_le_exp.mpr ((by linarith only [h14, hS] :
        log 14 + (p.s : ℝ) ^ 211 ≤ 2 * (p.k : ℝ)).trans hk)
      _ ≤ p.X := p.X_lo
  rw [← two_mul, mul_one_div, Real.exp_neg, ← one_div, div_div]
  apply (div_le_div_iff₀ (pow_pos p.X_pos 50) (by positivity)).mpr
  calc
    _ = 14 * exp ((p.s : ℝ) ^ 211) := by ring
    _ ≤ p.X := he
    _ ≤ _ := by simpa only [one_mul] using (le_self_pow₀ p.one_le_X (by decide : 50 ≠ 0))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem first_leak : 2 * exp (-r.start / (64 * p.s)) ≤ exp (-p.σ.lam * p.σ.B) := by
  have hlam : -p.σ.lam * p.σ.B = -(p.s : ℝ) ^ 195 := by
    rw [Scale.lam, Scale.B_eq, p.bounds.2.2.2.2.2.2.2.1,
      show (200 : ℕ) = 195 + 5 by decide, pow_add]
    field_simp [(pow_pos p.s_pos 5).ne'] <;> ring
  have hlog : log 2 ≤ (p.s : ℝ) ^ 195 := (Real.log_le_self (by norm_num)).trans
    ((small_s (by norm_num)).trans (le_self_pow₀ p.one_le_s (by decide)))
  have hd : 2 * (p.s : ℝ) ^ 195 ≤ r.start / (64 * p.s) := by
    apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) p.s_pos)).mpr
    rw [r.bounds.1]
    calc
      _ = 128 * (p.s : ℝ) ^ 196 := by rw [pow_succ']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg p.s_pos.le 196)
  rw [hlam]
  calc
    _ = exp (log 2 + -r.start / (64 * p.s)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [hlog, hd])

end OAI.NumberTheory.ABC.Effective.Fold.Plan
