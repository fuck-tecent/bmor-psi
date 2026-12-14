import Mathlib
import Conjectures.Goldbach.BealAbcEffective.Part2
import Conjectures.Goldbach.BealAbcEffective.Part7
import Conjectures.Goldbach.BealAbcEffective.Part8

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

private theorem triple_le_exp {n : ℕ} (h : 4 ≤ n) : n*3 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

private theorem grow_three {a b : ℕ} (h : a ≤ b) (hb : 4 ≤ b) :
    (2^a : ℕ)^3 ≤ 2^(2^b : ℕ) := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right 3 h).trans (triple_le_exp hb))

private theorem cut_le (n : ℕ) (hn : 41600000 ≤ n) (η : ℝ) (he : ⌈(64000 : ℝ) / η⌉₊ * 50 ≤ n) :
    2 * heightThreshold η ≤ (fun u : ℕ => 2^u)^[5] n := by
  have h : wittLength η ^ 50 ≤ 2^n := by
    rw [wittLength, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) he
  have g : 4 ≤ (2:ℕ)^n := (show 4 ≤ (2:ℕ)^2 from by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have t := grow_three h g
  have u : heightThreshold η ≤ 2^(2^(2^(2^n : ℕ) : ℕ) : ℕ) :=
    Nat.pow_le_pow_right (by decide) t
  let f := fun a : ℕ => 2^a
  have gf (i : ℕ) : 4 ≤ f^[i] n := by
    induction i with
    | zero => exact show 4 ≤ n from by omega
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (show 4 ≤ (2:ℕ)^4 from by decide).trans (Nat.pow_le_pow_right (by decide) ih)
  change 2 * heightThreshold η ≤ 2^(f^[4] n)
  change heightThreshold η ≤ f^[4] n at u
  exact le_trans (by omega : 2 * heightThreshold η ≤ (f^[4] n)*3) (triple_le_exp (gf 4))

private theorem log_cut (n C : ℕ) (hn : 41600000 ≤ n)
    (hc : (fun u : ℕ => 2^u)^[6] n < C) : (heightThreshold (1/13) : ℝ) ≤ Real.log C := by
  let m := (fun u : ℕ => 2^u)^[5] n
  have hm : 2 * heightThreshold (1/13) ≤ m := cut_le n hn _ (by norm_num; exact hn)
  have hm' : 2 * (heightThreshold (1/13) : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := Real.log_le_log (show (0 : ℝ) < 2^m by positivity)
    (show (2:ℝ)^m ≤ C by exact_mod_cast (show (2:ℕ)^m ≤ C from hc.le))
  rw [Real.log_pow] at hlog
  have htwo : (1 : ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) m)]

theorem Conjectures.Goldbach.BealAbcEffective : (by
  classical
  exact
    let T := fun n t : ℕ => (fun u : ℕ => 2^u)^[n] t
    let M := T 6 (10^15*13)
    ∀ A B C : ℕ, 0 < A → 0 < B → A+B=C → Nat.Coprime A B → C ≤ M ∨ C^12 ≤ (∏ p ∈ (A*B*C).primeFactors, p)^13) := by
  intro T M A B C ha hb hs co
  by_cases hc : C ≤ M
  · exact Or.inl hc
  right
  have h := Rational.log_radical_bound_of_nonvanishing Line.nonvanishing one_target
    (1/13) (by norm_num) (by norm_num) A B C ha hb hs co
    (log_cut (10^15*13) C (by decide) (lt_of_not_ge hc))
  have hC : 0 < C := by omega
  have hR : 0 < radical (A*B*C) := Rational.Probes.radical_pos _
  have hpow : (C : ℝ)^12 ≤ (radical (A*B*C) : ℝ)^13 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    norm_num
    linarith
  change C ^ 12 ≤ radical (A*B*C) ^ 13
  exact_mod_cast hpow
