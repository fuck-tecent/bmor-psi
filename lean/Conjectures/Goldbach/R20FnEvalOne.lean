import Mathlib

theorem Conjectures.Goldbach.R20FnEvalOne : (by
    classical
    exact ∀ (N : ℕ), (∑ k ∈ Finset.range N,
        (∑ n ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2).eval 1 =
      N * (((Finset.Icc 1 (N - 1)).filter (fun n => n.Prime ∧ Odd n)).card) ^ 2) := by
  intro N
  let s : Finset ℕ := Finset.Icc 1 (N - 1)
  let P : ℕ → Prop := fun n => n.Prime ∧ Odd n
  have hinner : ∀ k : ℕ,
      (∑ n ∈ s, Polynomial.C (if P n then (1 : ℤ) else 0) *
        (Polynomial.X : Polynomial ℤ) ^ (k * n)).eval 1 =
      ((s.filter P).card : ℤ) := by
    intro k
    change (Polynomial.evalRingHom (1 : ℤ))
      (∑ n ∈ s, Polynomial.C (if P n then (1 : ℤ) else 0) *
        (Polynomial.X : Polynomial ℤ) ^ (k * n)) = ((s.filter P).card : ℤ)
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow]
    simpa using (Finset.sum_boole (R := ℤ) P s)
  calc
    (∑ k ∈ Finset.range N,
        (∑ n ∈ s, Polynomial.C (if P n then (1 : ℤ) else 0) *
          (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2).eval 1
        = ∑ k ∈ Finset.range N,
            (((∑ n ∈ s, Polynomial.C (if P n then (1 : ℤ) else 0) *
              (Polynomial.X : Polynomial ℤ) ^ (k * n)).eval 1) ^ 2) := by
          change (Polynomial.evalRingHom (1 : ℤ))
            (∑ k ∈ Finset.range N, (∑ n ∈ s, Polynomial.C (if P n then (1 : ℤ) else 0) *
              (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2) = _
          rw [map_sum]
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow]
    _ = ∑ _k ∈ Finset.range N, (((s.filter P).card : ℤ) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [hinner k]
    _ = N * (((s.filter P).card : ℤ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = N * (((Finset.Icc 1 (N - 1)).filter (fun n => n.Prime ∧ Odd n)).card) ^ 2 := by
          rfl
