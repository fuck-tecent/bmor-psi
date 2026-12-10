import Mathlib

theorem Conjectures.TwinPrimes.F2TwoPointCharOrthogonality : (∀ (n : ℕ), 2 ≤ n →
  let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  (∑ c : Fin n → ZMod 2,
      if (polyOf c).eval 0 + (polyOf c).eval 1 = 0 then (1 : ℤ) else -1) = 0) := by
  classical
  intro n hn
  let P (c : Fin n → ZMod 2) : Polynomial (ZMod 2) :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let t : Fin n := ⟨1, by omega⟩
  let d : Fin n → ZMod 2 := fun i => if i = t then 1 else 0
  have translate (c : Fin n → ZMod 2) : P (c + d) = P c + Polynomial.X := by
    have h : (∑ i : Fin n, Polynomial.C (d i) * Polynomial.X ^ (i : ℕ)) = Polynomial.X := by
      rw [Finset.sum_eq_single t]
      · simp [d, t]
      · intro j _ hj
        simp [d, hj]
      · simp
    simp only [P, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, h, add_assoc]
  let f (c : Fin n → ZMod 2) : ℤ :=
    if (P c).eval 0 + (P c).eval 1 = 0 then 1 else -1
  have flip (c : Fin n → ZMod 2) : f (c + d) = -f c := by
    simp only [f, translate, Polynomial.eval_add, Polynomial.eval_X, add_zero, ← add_assoc]
    generalize (P c).eval 0 + (P c).eval 1 = z
    fin_cases z <;> decide
  have hsum := Fintype.sum_equiv (Equiv.addRight d) (fun c => -f c) f
    (fun c => (flip c).symm)
  change (∑ c, f c) = 0
  rw [Finset.sum_neg_distrib] at hsum
  omega
