import Conjectures.Goldbach.SummandConductorCubicDiagonal.PartC

theorem Conjectures.Goldbach.SummandConductorCubicDiagonal : (by
  classical
  exact
    let pairs : ℕ → ℕ → Finset ℕ := fun X N =>
      (Finset.Ioc X (2*X)).filter (fun p =>
        let q := N-p
        p.Prime ∧ Nat.mod p 3=1 ∧ X<q ∧ q≤2*X ∧ q.Prime ∧ Nat.mod q 3=1 ∧ q≠p)
    let D : ℕ → ℕ → ℤ := fun X N =>
      let P := pairs X N
      let c := (P.filter (fun p => Nat.mod ((N-p)^((p-1)/3)) p=1)).card
      3*(c : ℤ) - (P.card : ℤ)
    ∃ k C X₀ : ℕ, 2 ≤ k ∧ 0<C ∧ 4≤X₀ ∧
      ∀ X : ℕ, X₀≤X →
        (∑ N ∈ Finset.Icc (2*X) (4*X), (D X N).natAbs^2)^k ≤ C*X^(3*k-1)) :=
  CubicDiagonal.cubic_diagonal_verified
