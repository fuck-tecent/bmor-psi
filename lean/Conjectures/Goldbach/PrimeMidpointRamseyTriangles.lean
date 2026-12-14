import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Density
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Pair
import Main

theorem Conjectures.Goldbach.PrimeMidpointRamseyTriangles : (by
  classical
  exact
    ∃ C k X₀ : ℕ, 0 < C ∧ 2 ≤ k ∧ 16 ≤ X₀ ∧
      ∀ (X : ℕ) (E : Finset ℕ), X₀ ≤ X →
        (∀ m ∈ E, m.Prime ∧ X < m ∧ m ≤ 2*X) →
        C*X^(k-1) < E.card^k →
        ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E,
          a < b ∧ b < c ∧
          (a+b-c).Prime ∧ (a+c-b).Prime ∧ (b+c-a).Prime) := by
  exact PrimeMid.density
    (PrimeMid.pair_bound LFunction_eq_zero_re (by norm_num) (by norm_num))
    (PrimeMid.pair_bound LFunction_eq_zero_re (by norm_num) (by norm_num))
