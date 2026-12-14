import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.TowerArithmetic

open Real (exp)

theorem iterate_mono : Monotone fun m => exp^[m] :=
  Function.monotone_iterate_of_id_le fun x =>
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

theorem self_le_iterate (m : ℕ) (x : ℝ) : x ≤ exp^[m] x :=
  iterate_mono (Nat.zero_le m) x

private theorem square_le_exp {x : ℝ} (hx : 4 ≤ x) : x ^ 2 ≤ exp x := by
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ x / 2 by linarith)
  have hh : x ≤ exp (x / 2) := by nlinarith only [h, sq_nonneg (x - 2)]
  calc
    x ^ 2 ≤ exp (x / 2) ^ 2 := pow_le_pow_left₀ (by linarith) hh 2
    _ = exp x := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private theorem exp_le_iterate {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : exp x ≤ exp^[m] x := by
  simpa only [Function.iterate_one] using iterate_mono hm x

theorem pow_le_iterate {x : ℝ} (hx : 4 ≤ x) (k j : ℕ) (hk : k ≤ 2 ^ j) :
    x ^ k ≤ exp^[j] x := by
  have each (n : ℕ) : x ^ (2 ^ n) ≤ exp^[n] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have large : 4 ≤ exp^[n] x := hx.trans (self_le_iterate n x)
      have nonnegative : 0 ≤ x ^ (2 ^ n) := pow_nonneg (by linarith) _
      rw [pow_succ 2 n, pow_mul, Function.iterate_succ_apply']
      exact (pow_le_pow_left₀ nonnegative ih 2).trans (square_le_exp large)
  exact (pow_le_pow_right₀ (by linarith) hk).trans (each j)

theorem long {x : ℝ} (hx : 10 ≤ x) : x ^ 10 ≤ exp^[6] x :=
  pow_le_iterate (by linarith) 10 6 (by decide)

theorem triple {x : ℝ} (hx : 10 ^ 10 ≤ x) : x ^ 3 ≤ exp x := by
  have h := Real.pow_div_factorial_le_exp x (by linarith : 0 ≤ x) 4
  norm_num at h
  have q : 0 ≤ x ^ 3 * (x - 24) :=
    mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
  nlinarith only [h, q]

theorem gluing_constant {A c : ℝ} (hA : 10 ^ 10 ≤ A) (hc : 1 ≤ c) :
    c ≤ exp (A + c) / 100 := by
  have h := (Real.add_one_le_exp A)
  have h100 : 100 ≤ exp A := by linarith
  have he : c ≤ exp c := by linarith only [Real.add_one_le_exp c]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr
  rw [Real.exp_add]
  rw [mul_comm c]
  exact mul_le_mul h100 he (by linarith) (Real.exp_pos _).le

private theorem room_step {s c r : ℝ} (hr : 10 ≤ r) (hrs : r ≤ s) (hc : 0 ≤ c)
    (hcs : c ≤ s) (hm : (⌈r⌉₊ : ℝ) ≤ r + 1) :
    (⌈r⌉₊ : ℝ) ^ 20 + c ≤ exp (exp s) := by
  have hs : 10 ≤ s := hr.trans hrs
  have positive : 0 < s := by linarith
  have h : (⌈r⌉₊ : ℝ) ≤ 2 * s := by linarith
  have hpow : (⌈r⌉₊ : ℝ) ^ 20 ≤ (2 * s) ^ 20 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h _
  have hsmall : (2 * s) ^ 20 + s ≤ exp (101 * s) := by
    have hlinear : 2 * s ≤ exp (5 * s) := by
      linarith only [Real.add_one_le_exp (5 * s), hs]
    have hp : (2 * s) ^ 20 ≤ exp (100 * s) := by
      calc
        (2 * s) ^ 20 ≤ exp (5 * s) ^ 20 := pow_le_pow_left₀ (by positivity) hlinear _
        _ = exp (100 * s) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hs100 : s ≤ exp (100 * s) := by
      linarith only [Real.add_one_le_exp (100 * s), hs]
    have h2 : 2 ≤ exp s := by linarith only [Real.add_one_le_exp s, hs]
    rw [show 101 * s = 100 * s + s by ring, Real.exp_add]
    calc
      (2 * s) ^ 20 + s ≤ 2 * exp (100 * s) := by linarith
      _ ≤ exp (100 * s) * exp s := by
        rw [mul_comm 2 (exp (100 * s))]
        exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hfast : 101 * s ≤ exp s := by
    have hterm := Real.pow_div_factorial_le_exp s positive.le 6
    norm_num at hterm
    have hbig : 72720 * s ≤ s ^ 6 := by
      have h5 : (10 : ℝ) ^ 5 ≤ s ^ 5 := pow_le_pow_left₀ (by norm_num) hs _
      have hconst : (72720 : ℝ) ≤ s ^ 5 := by linarith
      calc
        72720 * s ≤ s ^ 5 * s := mul_le_mul_of_nonneg_right hconst positive.le
        _ = s ^ 6 := by ring
    linarith
  exact (add_le_add hpow hcs).trans (hsmall.trans (Real.exp_le_exp.mpr hfast))

theorem chart_room {n c : ℝ} (hn : 10 ≤ n) (hc : 0 ≤ c) {t : ℕ}
    (ht : t ≤ 60) :
    exp^[t] ((⌈exp^[6] n⌉₊ : ℝ) ^ 20 + c) ≤ exp^[100] (n + c) := by
  let r := exp^[6] n
  let s := exp^[6] (n + c)
  have hr : 10 ≤ r := hn.trans (self_le_iterate 6 n)
  have hrs : r ≤ s := (Real.exp_monotone.iterate 6) (le_add_of_nonneg_right hc)
  have hcs : c ≤ s := (show c ≤ n + c by linarith).trans (self_le_iterate 6 (n + c))
  have hm : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have step := room_step hr hrs hc hcs hm
  refine le_trans ?_ (iterate_mono (show t + 8 ≤ 100 by omega) _)
  change _ ≤ exp^[t + 8] (n + c)
  rw [Function.iterate_add_apply]
  apply Real.exp_monotone.iterate
  change _ ≤ exp^[8] (n + c)
  rw [show (8 : ℕ) = 2 + 6 from rfl, Function.iterate_add_apply]
  exact step

theorem chart_dimensions {n m i a : ℝ}
    (hn : 10 ≤ n) (hm : n ^ 10 ≤ m) (hi0 : 0 ≤ i) (hi : i ≤ n)
    (ha0 : 0 ≤ a) (ha : a ≤ n) :
    10 ^ 10 ≤ m ^ 20 ∧ 10 ^ 6 ≤ m + 1 ∧ m + 1 ≤ m ^ 20 ∧
      i + a * i + a + 4 ≤ m ^ 20 ∧ i ≤ m ^ 20 := by
  have h10 : (10 : ℝ) ^ 10 ≤ n ^ 10 := pow_le_pow_left₀ (by norm_num) hn _
  have hmb := h10.trans hm
  have hbig : 10 ^ 10 ≤ m := hmb
  have h20 : m ≤ m ^ 20 := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (show (1 : ℝ) ≤ m by linarith) (by decide : 1 ≤ 20)
  have hsq : m ^ 2 ≤ m ^ 20 := pow_le_pow_right₀ (by linarith) (by decide)
  have hn10 : n ≤ n ^ 10 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ n by linarith)
      (by decide : 1 ≤ 10)
  have hib : i ≤ m := hi.trans (hn10.trans hm)
  have hab : a * i ≤ n ^ 2 := by
    simpa only [pow_two] using
      mul_le_mul ha hi hi0 (show 0 ≤ n by linarith)
  have hcap : n + n ^ 2 + n + 4 ≤ n ^ 10 := by
    have hdouble : n ^ 2 * 2 ≤ n ^ 10 := by
      have h8 : (2 : ℝ) ≤ n ^ 8 := by
        exact (by norm_num : (2 : ℝ) ≤ 10 ^ 8).trans (pow_le_pow_left₀ (by norm_num) hn _)
      rw [show (10 : ℕ) = 2 + 8 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_left h8 (by positivity)
    nlinarith only [hdouble, hn, sq_nonneg (n - 2)]
  exact ⟨hmb.trans h20, by linarith, by
    nlinarith only [hsq, hmb, sq_nonneg (m - 2)], (by linarith : i + a * i + a + 4 ≤
    n + n ^ 2 + n + 4).trans (hcap.trans (hm.trans h20)), hib.trans h20⟩

end OAI.NumberTheory.EffectiveVojta.Jacobian.TowerArithmetic
