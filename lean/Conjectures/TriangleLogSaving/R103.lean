import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset Filter Topology

private lemma alternating103 (n : ℕ) (a : ℕ → ℝ) (hp : ∀ i, 0 ≤ a i)
    (hd : ∀ i, a (i+1) ≤ a i) :
    (∑ i ∈ range n, (-1 : ℝ)^i * a i) ∈ Set.Icc 0 (a 0) := by
  induction n generalizing a with
  | zero => simp [hp]
  | succ n ih =>
    have h := ih (fun i => a (i+1)) (fun i => hp _) (fun i => hd _)
    rw [sum_range_succ']
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib, pow_zero, one_mul]
    exact ⟨by linarith [h.2, hd 0], by linarith [h.1]⟩

theorem Conjectures.TriangleLogSaving.R103 :
∀ (u : ℝ), |u| ≤ 1 / 10 →
  let J2 : ℝ := ∑' k : ℕ, ((-1 : ℝ) ^ k) * (u ^ (2 * k + 2)) / (((Nat.factorial k * Nat.factorial (k + 2)) : ℕ) : ℝ)
  |J2 - u ^ 2 / 2| ≤ u ^ 4 / 6 ∧
  u ^ 2 / 3 ≤ J2 ∧ J2 ≤ u ^ 2 / 2 := by
  intro u hu
  let a : ℕ → ℝ := fun k => u^(2*k+2) / ((k.factorial * (k+2).factorial : ℕ) : ℝ)
  have hu2 : u^2 < 1 := by
    obtain ⟨hl, hr⟩ := abs_le.mp hu
    nlinarith
  have he (k : ℕ) : u^(2*k+2) = (u^2)^k * u^2 := by rw [pow_add, pow_mul]
  have hp (k) : 0 ≤ a k := by
    dsimp [a]
    rw [he]
    positivity
  have hd (k) : a (k+1) ≤ a k := by
    unfold a
    rw [he, he]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg u)
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hu2.le
    · norm_cast
      apply Nat.mul_le_mul <;> apply Nat.factorial_le <;> omega
  have hs : Summable (fun k => (-1 : ℝ)^k * a k) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (sq_nonneg u) hu2)
    intro k
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (hp k)]
    unfold a
    rw [he]
    refine le_trans (div_le_self (by positivity) ?_) ?_
    · norm_cast
      exact Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k+2))
    · exact mul_le_of_le_one_right (by positivity) hu2.le
  have h := isClosed_Icc.mem_of_tendsto
    (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (s := Set.Icc (a 0 - a 1) (a 0)) (by
      apply Eventually.of_forall
      intro n
      simp only [Function.comp_apply, sum_range_succ', pow_succ, mul_neg_one, neg_mul,
        sum_neg_distrib, pow_zero, one_mul]
      have ht := alternating103 n (fun i => a (i+1)) (fun i => hp _) (fun i => hd _)
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have h0 : a 0 = u^2/2 := by norm_num [a, Nat.factorial]
  have h1 : a 1 = u^4/6 := by norm_num [a, Nat.factorial]
  rw [h0, h1, Set.mem_Icc] at h
  simp only [a, ← mul_div_assoc] at h
  dsimp only
  have h4 : u^4 ≤ u^2 := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu2.le)]
  exact ⟨abs_le.mpr ⟨by linarith [h.1], by linarith [h.2, sq_nonneg (u^2)]⟩,
    by linarith [h.1], h.2⟩

