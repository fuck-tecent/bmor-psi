import Conjectures.Oeis.A111291ColtonProblem.Asymptotic

theorem Conjectures.Oeis.A111291ColtonProblem : (by
  classical
  exact
    let countRefactorableNat (m : ℕ) : ℕ :=
      (Finset.Icc 1 m).filter (fun k : ℕ => 1 ≤ k ∧ k.divisors.card ∣ k) |>.card
    ∀ n : ℕ, Nat.primeCounting n ≤ 2 * countRefactorableNat n) := by
  exact ColtonTail.colton_all
