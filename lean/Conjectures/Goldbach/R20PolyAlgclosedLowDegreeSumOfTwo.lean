import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.R20PolyAlgclosedLowDegreeSumOfTwo : (by
    classical
    exact ∀ (K : Type) [Field K] [IsAlgClosed K], (2 : K) ≠ 0 →
      ∀ (f : Polynomial K), f.natDegree ≤ 1 →
        ∃ g h : Polynomial K, Irreducible g ∧ Irreducible h ∧ f = g + h) := by
  classical
  intro K _ _ h2 f hf
  have hf_eq : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hf
  set a : K := f.coeff 1
  set b : K := f.coeff 0
  by_cases ha : a = 0
  · refine ⟨Polynomial.X + Polynomial.C b, -Polynomial.X, ?_, ?_, ?_⟩
    · exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C b)
    · refine Polynomial.irreducible_of_degree_eq_one ?_
      rw [Polynomial.degree_neg, Polynomial.degree_X]
    · rw [hf_eq, ha, map_zero, zero_mul, zero_add]
      ring
  · have ha2 : a / 2 ≠ 0 := div_ne_zero ha h2
    refine ⟨Polynomial.C (a / 2) * Polynomial.X + Polynomial.C b,
      Polynomial.C (a / 2) * Polynomial.X, ?_, ?_, ?_⟩
    · refine Polynomial.irreducible_of_degree_eq_one ?_
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_C_mul_X ha2
      · rw [Polynomial.degree_C_mul_X ha2]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · refine Polynomial.irreducible_of_degree_eq_one ?_
      rw [Polynomial.degree_C_mul_X ha2]
    · have hsum : a / 2 + a / 2 = a := by
        rw [← add_div, ← two_mul, mul_div_cancel_left₀ a h2]
      calc f = Polynomial.C a * Polynomial.X + Polynomial.C b := hf_eq
        _ = Polynomial.C (a / 2 + a / 2) * Polynomial.X + Polynomial.C b := by rw [hsum]
        _ = (Polynomial.C (a / 2) * Polynomial.X + Polynomial.C b) +
              Polynomial.C (a / 2) * Polynomial.X := by rw [map_add]; ring
