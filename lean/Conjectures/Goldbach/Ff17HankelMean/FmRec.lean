import Mathlib

namespace Fm

theorem solve (C : ℕ → ℚ) (h0 : C 0 = 1)
    (h : ∀ n : ℕ, 1 ≤ n → C n = ∑ k ∈ Finset.range n,
      (-1 : ℚ)^((k+1).choose 2) * (1 + (-1 : ℚ)^(k+1)) * 3^(k+1) * C (n-(k+1)))
    (l : ℕ) (hl : 1 ≤ l) :
    C l / (3 : ℚ)^(2*l) = if Even l then (-1 : ℚ)^(l/2) * (2/3) / (3 : ℚ)^(l/2) else 0 := by
  let a (k : ℕ) := (-1 : ℚ)^((k+1).choose 2) * (1 + (-1 : ℚ)^(k+1)) * 3^(k+1)
  have ha : ∀ k : ℕ, a (k + 2) = -9 * a k := by
    intro k
    have he : (k+2+1).choose 2 = (k+1).choose 2 + 1 + 2*(k+1) := by
      rw [Nat.choose_succ_succ' (k+2) 1, Nat.choose_succ_succ' (k+1) 1,
        Nat.choose_one_right, Nat.choose_one_right]
      simp only [Nat.reduceAdd]
      omega
    unfold a
    rw [he, pow_add, pow_mul, show k+2+1 = k+1+2 by omega,
      pow_add (-1 : ℚ) (k+1) 2, pow_add (3 : ℚ) (k+1) 2, pow_succ]
    norm_num
    ring
  have h' : ∀ n : ℕ, 1 ≤ n → C n = ∑ k ∈ Finset.range n, a k * C (n-(k+1)) := h
  have h1 : C 1 = 0 := by
    rw [h 1 le_rfl]
    norm_num [Finset.sum_range_succ]
  have h2 : C 2 = -18 := by
    rw [h 2 (by decide)]
    norm_num [Finset.sum_range_succ, h0]
  have recC (n : ℕ) (hn : 1 ≤ n) : C (n+2) = -27 * C n := by
    have ha0 : a 0 = 0 := by norm_num [a]
    have ha1 : a 1 = -18 := by norm_num [a]
    have hs : (∑ k ∈ Finset.range n, a (k+1+1) * C (n+2-(k+1+1+1))) = -9 * C n := by
      rw [h' n hn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ha k, show n+2-(k+1+1+1) = n-(k+1) by omega, mul_assoc]
    rw [h' (n+2) (by omega), Finset.sum_range_succ' _ (n+1), Finset.sum_range_succ' _ n,
      hs, ha0, ha1, show n+2-(0+1+1) = n by omega]
    ring
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 => omega
    | 1 => norm_num [h1, Nat.even_iff]
    | 2 => norm_num [h2, Nat.even_iff]
    | n+3 =>
      have hn := ih (n+1) (by omega) (by omega)
      have he : Even (n+3) ↔ Even (n+1) := by simp only [Nat.even_iff]; omega
      rw [recC (n+1) (by omega), show 2*(n+3) = 2*(n+1)+4 by omega, pow_add,
        show (n+3)/2 = (n+1)/2+1 by omega, pow_succ (-1 : ℚ) ((n+1)/2), pow_succ (3 : ℚ) ((n+1)/2)]
      rw [show -27 * C (n+1) / ((3 : ℚ)^(2*(n+1)) * 3^4) =
        (-1/3) * (C (n+1) / (3 : ℚ)^(2*(n+1))) by ring, hn]
      by_cases hp : Even (n+1)
      · rw [ite_eq_left hp, ite_eq_left (he.mpr hp)]
        ring
      · rw [ite_eq_right hp, ite_eq_right (mt he.mp hp)]
        ring

end Fm
