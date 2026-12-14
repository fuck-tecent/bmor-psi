import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.Transfer
import Main

/-!
# Primitive roots among 2, 3 and 5

Heath-Brown's three-base argument is implemented for the progression
53 modulo 120, using the Dirichlet L-function theorem from Main.
The stronger intermediate conclusion gives the explicit constant
1/350 and retains the progression restriction.
-/

theorem Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2 : (by
  classical
  exact
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
        (((Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧
          (orderOf (2 : ZMod p) = p - 1 ∨ orderOf (3 : ZMod p) = p - 1 ∨
            orderOf (5 : ZMod p) = p - 1))).card : ℝ)) := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (HBArtin.explicit_count LFunction_eq_zero_re)
  refine ⟨1/350,by norm_num,max 3 N,le_max_left _ _,?_⟩
  intro X hX
  refine (hN X ((le_max_right _ _).trans hX)).trans (Nat.cast_le.mpr
    (Finset.card_le_card ?_))
  intro p hp
  obtain ⟨hi,hp,_,hh⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hi,hp,hh⟩
