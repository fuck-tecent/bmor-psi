import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.ClusterTheorem
import Main

theorem Conjectures.Goldbach.FixedDiameterClusterPowerExceptions : (by
  classical
  exact
    ∀ m : ℕ, 2 ≤ m →
      ∃ H B C d X₀ : ℕ, 0 < H ∧ 0 < B ∧ 0 < C ∧ 2 ≤ d ∧ 16 ≤ X₀ ∧
        ∀ X : ℕ, X₀ ≤ X →
          let good := fun N : ℕ =>
            ∃ A : Finset (Finset ℕ),
              X ≤ A.card * (1 + Nat.log 2 X)^B ∧
              (∀ S ∈ A, S.card = m ∧
                (∀ p ∈ S, p.Prime ∧ (N-p).Prime ∧ N ≤ 9*p ∧ 2*p < N) ∧
                (∀ p ∈ S, ∀ q ∈ S, p ≤ q + H)) ∧
              (∀ S ∈ A, ∀ T ∈ A, S ≠ T → Disjoint S T)
          let E := (Finset.Icc X (2*X)).filter fun N => Even N ∧ ¬ good N
          E.card^d ≤ C*X^(d-1)) := by
  exact FixedCluster.cluster_theorem LFunction_eq_zero_re
