import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure

theorem Conjectures.Goldbach.Dyadic2kLitHighModulusSignedBudget : (by
  classical
  exact
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ J : ℕ, ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ, let H : ℕ := 2 ^ k; let scale : ℝ := (H : ℝ) / Real.log (H : ℝ); let D : ℕ := ⌊(H : ℝ) ^ (14 / 25 : ℝ)⌋₊; let T : ℕ := ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊; let progErr := fun r : ℕ => ((Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r)).sum (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / (Nat.totient r : ℝ); let highErr : ℝ := ((Finset.Ioc T D).filter (fun r => Odd r)).sum (fun r => c r * progErr r); ((∀ r : ℕ, T < r → r ≤ D → Odd r → |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧ (∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 14 / 25 → ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ), Finset.univ.sum (fun i => |b i|) ≤ (1 + (k : ℝ)) ^ J ∧ (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧ (∀ (i : Fin N) (n : ℕ), (⌊(H : ℝ) ^ x⌋₊ < n → α i n = 0) ∧ (⌊(H : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β i n = 0)) ∧ ∀ r : ℕ, T < r → r ≤ D → Odd r → c r = Finset.univ.sum (fun i => b i * r.divisors.sum (fun d => α i d * β i (r / d))))) → -(4/100 : ℝ) * scale ≤ highErr) := by
  intro hGRH J
  obtain ⟨K,hK,h⟩ := Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure hGRH J (4/100) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro k hk c H scale D T progErr highErr hw
  have hh : |highErr| ≤ (4/100:ℝ)*scale := h k hk c hw
  simpa only [neg_mul] using (abs_le.mp hh).1
