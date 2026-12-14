import Mathlib

theorem Conjectures.Goldbach.Red2RoughSelectorMobiusInversion : (by
  classical
  exact
    ∀ (N P : ℕ) (f : ℕ → ℝ), 0 < P →
      ∑ d ∈ P.divisors, (ArithmeticFunction.moebius d : ℝ) *
          ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p), f (N - p)
        = ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) P), f (N - p)) := by
  intro N P f hP
  classical
  have weight (m : ℕ) :
      (∑ d ∈ P.divisors.filter (fun d => d ∣ m),
        (ArithmeticFunction.moebius d : ℝ)) =
        if Nat.Coprime m P then 1 else 0 := by
    have hg : m.gcd P ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right m hP)
    have hs : P.divisors.filter (fun d => d ∣ m) = (m.gcd P).divisors := by
      ext d
      simp [Nat.mem_divisors, hg, Nat.ne_of_gt hP, Nat.dvd_gcd_iff, and_comm]
    rw [hs]
    have hzeta : ArithmeticFunction.moebius *
        (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 := by
      first | exact ArithmeticFunction.moebius_mul_coe_zeta | solve_by_elim | exact?
    have heval (n : ℕ) :
        (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
          ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
      first
      | exact ArithmeticFunction.mul_coe_zeta_apply _ _
      | exact ArithmeticFunction.mul_zeta_apply _ _
      | solve | simp
      | exact?
    have hz := heval (m.gcd P)
    rw [hzeta, ArithmeticFunction.one_apply] at hz
    change _ = if m.gcd P = 1 then _ else _
    by_cases h : m.gcd P = 1
    · simp [h] at hz ⊢
    · simp [h, Ne.symm h] at hz ⊢
      exact_mod_cast hz.symm
  simp only [Finset.sum_filter]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : p.Prime
  · simp only [h, true_and, mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_mul, weight]
    split_ifs <;> simp
  · simp [h]
