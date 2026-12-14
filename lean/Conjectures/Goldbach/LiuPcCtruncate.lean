import Mathlib

theorem Conjectures.Goldbach.LiuPcCtruncate : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ ⊤ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let B := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else R W X (k*n)
    let U := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else (S (k*n):ℂ)*D W (k*n/X)
    ∀ W, Small W → ∀ n : ℕ, 0<n → B W n n=R W n n) := by
  intro twin S V R Good Small D J B U W hW n hn
  dsimp only [B]
  rw [tsum_eq_single 1]
  · simp
  intro k hk
  split
  · rfl
  next h0 =>
    apply Finset.sum_eq_zero
    intro m _
    have hw (l : ℕ) (hl : n ≤ l) : W (l / (n : ℝ)) = 0 := by
      by_contra h
      have hlt := (hW.2 (subset_tsupport W h)).2
      exact (not_lt_of_ge ((one_le_div (by exact_mod_cast hn : (0:ℝ) < n)).2
        (by exact_mod_cast hl))) hlt
    have hkn : 2 * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
    by_cases hm : n ≤ m
    · rw [hw m hm, mul_zero, zero_mul]
    · rw [hw (k*n-m) (by omega), star_zero, mul_zero]
