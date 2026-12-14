import Mathlib

namespace ST

open Finset

theorem triple (S : ℕ → Prop) [DecidablePred S] (x : ℕ → ℤ)
    (hx : ∀ n, x n = if 0 < n ∧ S n then 1 else 0) (M : ℕ) :
    (∑ n ∈ Icc 1 M, x n * x (n-1) * x (n-2)) =
    (((Icc 2 (M-1)).filter fun m => S (m-1) ∧ S m ∧ S (m+1)).card : ℤ) := by
  have sub : Icc 3 M ⊆ Icc 1 M := by
    intro n hn
    simp only [mem_Icc] at *
    omega
  rw [← sum_subset sub, ← sum_boole]
  · refine sum_bij (fun n _ => n-1) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_Icc] at *
      omega
    · intro a ha b hb e
      simp only [mem_Icc] at *
      omega
    · intro m hm
      refine ⟨m+1, ?_, by omega⟩
      simp only [mem_Icc] at *
      omega
    · intro n hn
      have a := (mem_Icc.mp hn).1
      have p : 0 < n := by omega
      have q : 0 < n-1 := by omega
      have r : 0 < n-2 := by omega
      rw [show n-1+1=n by omega, show n-1-1=n-2 by omega]
      by_cases h : S n <;> by_cases i : S (n-1) <;> by_cases j : S (n-2) <;>
        simp [hx, p, q, r, h, i, j]
  · intro n hn hn'
    simp only [mem_Icc] at hn hn'
    rw [show n-2=0 by omega]
    simp [hx]

end ST
