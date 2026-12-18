import Conjectures.MathEncyclopedia.LebesgueNagellOddPrime.Basics
import Conjectures.MathEncyclopedia.LebesgueNagellOddPrime.Case3
import Conjectures.MathEncyclopedia.LebesgueNagellOddPrime.SmallPrimes
import Conjectures.MathEncyclopedia.LebesgueNagellOddPrime.Farey
import Conjectures.MathEncyclopedia.LebesgueNagellOddPrime.Height

open LebesgueNagellOddPrime

theorem Conjectures.MathEncyclopedia.LebesgueNagellOddPrime : (by
  classical
  exact
    ∀ p : ℕ, p.Prime → Odd p → ∀ x y : ℤ, (x ^ 2 - 2 = y ^ p ↔ ((x = 1 ∨ x = -1) ∧ y = -1))) := by
  classical
  intro p hp hodd x y
  constructor
  · intro heq
    by_cases hy : y = -1
    · refine ⟨?_, hy⟩
      rw [hy, hodd.neg_one_pow] at heq
      have hx2 : x ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hx2 with h | h
      · exact Or.inl h
      · exact Or.inr h
    · exfalso
      obtain ⟨hy7, hy8, hodd_y, hodd_x⟩ := nontrivial_props hp hodd heq hy
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        obtain ⟨k, hk⟩ := hodd
        omega
      by_cases hp_eq3 : p = 3
      · subst hp_eq3
        exact Case3.no_nontrivial_p3 heq hy7 hodd_y
      · have hp5 : 5 ≤ p := by
          obtain ⟨k, hk⟩ := hodd
          omega
        rcases Height.bounds_ge_five hp hp5 heq hy7 hodd_x hodd_y with
          ⟨rfl, hbm⟩ | ⟨rfl, hbm⟩ | ⟨rfl, hbm⟩ | ⟨rfl, hbm⟩ | ⟨rfl, hbm⟩ | ⟨rfl, hbm⟩ |
          ⟨rfl, hbm⟩ | ⟨rfl, hbm⟩ | ⟨rfl, hbm⟩ | ⟨rfl, hbm⟩ | ⟨rfl, hbm⟩ | ⟨rfl, hbm⟩
        · exact Farey.no_sol_p5 heq hy7 hodd_y hbm
        · exact Farey.no_sol_p7 heq hy7 hodd_y hbm
        · exact SmallPrimes.no_sol_11 heq hy7 hy8 hbm
        · exact SmallPrimes.no_sol_13 heq hy7 hy8 hbm
        · exact SmallPrimes.no_sol_17 heq hy7 hy8 hbm
        · exact SmallPrimes.no_sol_19 heq hy7 hy8 hbm
        · exact SmallPrimes.no_sol_23 heq hy7 hy8 hbm
        · exact SmallPrimes.no_sol_29 heq hy7 hy8 hbm
        · exact SmallPrimes.no_sol_31 heq hy7 hy8 hbm
        · exact SmallPrimes.no_sol_37 heq hy7 hy8 hbm
        · exact SmallPrimes.no_sol_41 heq hy7 hy8 hbm
        · exact SmallPrimes.no_sol_43 heq hy7 hy8 hbm
  · exact trivial_sol hodd
