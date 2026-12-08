import Mathlib

theorem Conjectures.Goldbach.R20FnConstantTerm : (by
    classical
    exact ∀ (N : ℕ), (∑ k ∈ Finset.range N,
        (∑ n ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2).coeff 0 =
      (((Finset.Icc 1 (N - 1)).filter (fun n => n.Prime ∧ Odd n)).card) ^ 2) := by
  intro N
  let s : Finset ℕ := Finset.Icc 1 (N - 1)
  let P : ℕ → Prop := fun n => n.Prime ∧ Odd n
  let g : ℕ → Polynomial ℤ := fun k =>
    ∑ n ∈ s, Polynomial.C (if P n then (1 : ℤ) else 0) *
      (Polynomial.X : Polynomial ℤ) ^ (k * n)
  have hmem : ∀ n ∈ s, 0 < n := by
    intro n hn
    exact (Finset.mem_Icc.mp hn).1
  have hinner0 : ∀ k : ℕ, (g k).eval 0 = if k = 0 then ((s.filter P).card : ℤ) else 0 := by
    intro k
    change (Polynomial.evalRingHom (0 : ℤ)) (g k) = _
    rw [show g k = ∑ n ∈ s, Polynomial.C (if P n then (1 : ℤ) else 0) *
      (Polynomial.X : Polynomial ℤ) ^ (k * n) from rfl]
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom]
    by_cases hk : k = 0
    · subst k
      simp only [Polynomial.eval_C, Nat.zero_mul, pow_zero, mul_one]
      simpa using (Finset.sum_boole (R := ℤ) P s)
    · have hzero : ∀ n ∈ s, (Polynomial.eval 0 (Polynomial.C (if P n then (1 : ℤ) else 0) *
          (Polynomial.X : Polynomial ℤ) ^ (k * n))) = 0 := by
        intro n hn
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        simp [Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (Nat.mul_ne_zero hk (Nat.ne_of_gt (hmem n hn)))]
      rw [Finset.sum_eq_zero hzero]
      simp [hk]
  by_cases hN : N = 0
  · subst N
    simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.evalRingHom (0 : ℤ))
      (∑ k ∈ Finset.range N, (g k) ^ 2) = ((s.filter P).card : ℤ) ^ 2
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow]
    rw [Finset.sum_eq_single 0]
    · rw [hinner0 0]
      simp
    · intro k hk hk0
      rw [hinner0 k]
      simp [hk0]
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr hNpos))
