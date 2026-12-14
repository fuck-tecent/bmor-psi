import Mathlib

theorem Conjectures.Goldbach.LiuPcAextract : (by
  classical
  exact
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let P := fun (W : ℝ → ℂ) (N : ℕ) => ∑ m ∈ Finset.Icc 1 (N-1), if m.Prime ∧ (N-m).Prime then (V m:ℂ)*V (N-m)*W (m/(N:ℝ))*star (W ((N-m:ℕ)/(N:ℝ))) else 0
    ∀ W n, P W n ≠ 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) := by
  intro V R P W n h
  by_contra hnone
  apply h
  apply Finset.sum_eq_zero
  intro m hm
  rw [if_neg]
  intro hp
  have hb := (Finset.mem_Icc.mp hm).2
  exact hnone ⟨m, n-m, hp.1, hp.2, by omega⟩
