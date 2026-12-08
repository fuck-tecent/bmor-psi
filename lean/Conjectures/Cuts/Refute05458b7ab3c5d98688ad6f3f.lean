import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

theorem Conjectures.Cuts.Refute05458b7ab3c5d98688ad6f3f : ¬ (by
    classical
    exact ∀ (K : Type) [Field K] [CharP K 2] (b : K),
      ¬ ∃ g h : Polynomial K, Irreducible g ∧ Irreducible h ∧
        Polynomial.X + Polynomial.C b = g + h) := by
  classical
  intro H
  apply H (RatFunc (ZMod 2)) 0
  let a : RatFunc (ZMod 2) := RatFunc.X
  have ha : a ≠ 0 := RatFunc.X_ne_zero
  have ha1 : a ≠ 1 := by
    intro hh
    have hp : (Polynomial.X : Polynomial (ZMod 2)) = 1 := by
      simpa only [a, RatFunc.num_X, RatFunc.num_one]
        using congrArg RatFunc.num hh
    have hc := congrArg (fun f : Polynomial (ZMod 2) => f.eval 0) hp
    norm_num at hc
  have hb : (1 - a : RatFunc (ZMod 2)) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  refine ⟨C a * X, C (1 - a) * X, ?_, ?_, ?_⟩
  · exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_C_mul_X ha)
  · exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_C_mul_X hb)
  · rw [← add_mul, ← Polynomial.C_add]
    have hsum : a + (1 - a) = 1 := by ring
    rw [hsum]
    simp
