import Mathlib
import Conjectures.Goldbach.R32S0LeFour

namespace Conjectures.Goldbach.Tao2014EveryOddIntegerSumOfFivePrimesAux

theorem main
    (h : ∀ n : ℕ, 2 ≤ n →
      ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n) :
    ∀ n : ℕ, 3 ≤ n → n % 2 = 1 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧
        ∃ ps : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (ps i)) ∧
          Finset.sum Finset.univ ps = n := by
  intro n hn _
  obtain ⟨l, hlen, hp, hs⟩ := h n (by omega)
  let s := l.filter (· ≠ 0)
  have remove_zero (t : List ℕ) : (t.filter (· ≠ 0)).sum = t.sum := by
    induction t with
    | nil => simp
    | cons a t ih => by_cases ha : a = 0 <;> simp [ha] <;> simpa using ih
  have hsum : s.sum = n := (remove_zero l).trans hs
  have hne : s ≠ [] := by
    intro he
    rw [he] at hsum
    simp at hsum
    omega
  have hlen' := List.length_filter_le (fun p : ℕ => decide (p ≠ 0)) l
  have hpos := List.length_pos_iff.mpr hne
  refine ⟨s.length, hpos, ?_, s.get, ?_, ?_⟩
  · change s.length ≤ l.length at hlen'
    omega
  · intro i
    have hi := List.get_mem s i
    have hmem := List.mem_filter.mp hi
    exact (hp _ hmem.1).resolve_left (by simpa using hmem.2)
  · rw [← List.sum_ofFn, List.ofFn_get]
    exact hsum

end Conjectures.Goldbach.Tao2014EveryOddIntegerSumOfFivePrimesAux

theorem Conjectures.Goldbach.Tao2014EveryOddIntegerSumOfFivePrimes : (letI := Classical.propDecidable;
∀ n : ℕ, 3 ≤ n → n % 2 = 1 →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧
    ∃ ps : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (ps i)) ∧
      Finset.sum Finset.univ ps = n) := by
  exact Conjectures.Goldbach.Tao2014EveryOddIntegerSumOfFivePrimesAux.main Conjectures.Goldbach.R32S0LeFour
