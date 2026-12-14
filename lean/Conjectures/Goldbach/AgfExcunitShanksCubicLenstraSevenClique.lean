import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
open Polynomial

namespace SevenPoints

noncomputable def g : ℤ[X] := X^3 + X^2 - C 2 * X - 1
noncomputable def F (a b c : ℤ) : ℤ[X] := C a + C b * X + C c * X^2

lemma test (a b c A B D u v w r s : ℤ)
    (h : (a-A)*u + r = 1 ∧ (a-A)*v+(b-B)*u+2*r+s=0 ∧
    (a-A)*w+(b-B)*v+(c-D)*u-r+2*s=0 ∧ (b-B)*w+(c-D)*v-r-s=0 ∧ (c-D)*w=s) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {g}) (F a b c) -
      Ideal.Quotient.mk (Ideal.span {g}) (F A B D)) := by
  let m := Ideal.Quotient.mk (Ideal.span {g})
  have key : (F a b c - F A B D) * F u v w - 1 = (C r + C s * X) * g := by
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
    have k₀ := congrArg (C : ℤ →+* ℤ[X]) h₀
    have k₁ := congrArg (C : ℤ →+* ℤ[X]) h₁
    have k₂ := congrArg (C : ℤ →+* ℤ[X]) h₂
    have k₃ := congrArg (C : ℤ →+* ℤ[X]) h₃
    have k₄ := congrArg (C : ℤ →+* ℤ[X]) h₄
    simp only [map_add,map_mul,map_sub,map_zero,map_one,map_ofNat] at k₀ k₁ k₂ k₃ k₄
    unfold g F
    simp only [map_ofNat]
    linear_combination k₀ + X * k₁ + X^2 * k₂ + X^3 * k₃ + X^4 * k₄
  apply isUnit_iff_exists_inv.mpr
  refine ⟨m (F u v w),?_⟩
  have h0 : m g = 0 := Ideal.Quotient.mk_singleton_self _
  have he := congrArg m key
  simp only [map_sub,map_mul,map_one,h0,mul_zero,sub_eq_zero] at he
  exact he

end SevenPoints
open SevenPoints

theorem Conjectures.Goldbach.AgfExcunitShanksCubicLenstraSevenClique : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) :=
      Ideal.span {Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1}
    let mk7 : ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a b c =>
      Ideal.Quotient.mk I
        (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2)
    let c : Fin 7 → Polynomial ℤ ⧸ I :=
      ![mk7 0 0 0, mk7 1 0 0, mk7 (-4) 1 2, mk7 (-2) 0 1, mk7 (-2) 1 1, mk7 (-1) 0 1, mk7 (-1) 1 1]
    ∀ i j : Fin 7, i ≠ j → IsUnit (c i - c j)) := by
  intro I mk7 c i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact test 0 0 0 1 0 0 (-1) 0 0 0 0 (by decide)
  · exact test 0 0 0 (-4) 1 2 0 (-1) (-1) 1 2 (by decide)
  · exact test 0 0 0 (-2) 0 1 1 1 0 (-1) 0 (by decide)
  · exact test 0 0 0 (-2) 1 1 0 (-1) 0 1 0 (by decide)
  · exact test 0 0 0 (-1) 0 1 1 (-1) (-1) 0 1 (by decide)
  · exact test 0 0 0 (-1) 1 1 1 0 (-1) 0 1 (by decide)
  · exact test 1 0 0 0 0 0 1 0 0 0 0 (by decide)
  · exact (h rfl).elim
  · exact test 1 0 0 (-4) 1 2 0 0 1 1 (-2) (by decide)
  · exact test 1 0 0 (-2) 0 1 1 1 (-1) (-2) 1 (by decide)
  · exact test 1 0 0 (-2) 1 1 1 2 1 (-2) (-1) (by decide)
  · exact test 1 0 0 (-1) 0 1 1 1 0 (-1) 0 (by decide)
  · exact test 1 0 0 (-1) 1 1 0 (-1) 0 1 0 (by decide)
  · exact test (-4) 1 2 0 0 0 0 1 1 1 2 (by decide)
  · exact test (-4) 1 2 1 0 0 0 0 (-1) 1 (-2) (by decide)
  · exact (h rfl).elim
  · exact test (-4) 1 2 (-2) 0 1 0 1 0 1 0 (by decide)
  · exact test (-4) 1 2 (-2) 1 1 (-1) (-1) 0 (-1) 0 (by decide)
  · exact test (-4) 1 2 (-1) 0 1 (-1) (-2) (-1) (-2) (-1) (by decide)
  · exact test (-4) 1 2 (-1) 1 1 (-1) (-1) 1 (-2) 1 (by decide)
  · exact test (-2) 0 1 0 0 0 (-1) (-1) 0 (-1) 0 (by decide)
  · exact test (-2) 0 1 1 0 0 (-1) (-1) 1 (-2) 1 (by decide)
  · exact test (-2) 0 1 (-4) 1 2 0 (-1) 0 1 0 (by decide)
  · exact (h rfl).elim
  · exact test (-2) 0 1 (-2) 1 1 2 (-1) (-1) 1 0 (by decide)
  · exact test (-2) 0 1 (-1) 0 1 (-1) 0 0 0 0 (by decide)
  · exact test (-2) 0 1 (-1) 1 1 (-2) 0 1 (-1) 0 (by decide)
  · exact test (-2) 1 1 0 0 0 0 1 0 1 0 (by decide)
  · exact test (-2) 1 1 1 0 0 (-1) (-2) (-1) (-2) (-1) (by decide)
  · exact test (-2) 1 1 (-4) 1 2 1 1 0 (-1) 0 (by decide)
  · exact test (-2) 1 1 (-2) 0 1 (-2) 1 1 1 0 (by decide)
  · exact (h rfl).elim
  · exact test (-2) 1 1 (-1) 0 1 0 2 1 1 0 (by decide)
  · exact test (-2) 1 1 (-1) 1 1 (-1) 0 0 0 0 (by decide)
  · exact test (-1) 0 1 0 0 0 (-1) 1 1 0 1 (by decide)
  · exact test (-1) 0 1 1 0 0 (-1) (-1) 0 (-1) 0 (by decide)
  · exact test (-1) 0 1 (-4) 1 2 1 2 1 (-2) (-1) (by decide)
  · exact test (-1) 0 1 (-2) 0 1 1 0 0 0 0 (by decide)
  · exact test (-1) 0 1 (-2) 1 1 0 (-2) (-1) 1 0 (by decide)
  · exact (h rfl).elim
  · exact test (-1) 0 1 (-1) 1 1 2 (-1) (-1) 1 0 (by decide)
  · exact test (-1) 1 1 0 0 0 (-1) 0 1 0 1 (by decide)
  · exact test (-1) 1 1 1 0 0 0 1 0 1 0 (by decide)
  · exact test (-1) 1 1 (-4) 1 2 1 1 (-1) (-2) 1 (by decide)
  · exact test (-1) 1 1 (-2) 0 1 2 0 (-1) (-1) 0 (by decide)
  · exact test (-1) 1 1 (-2) 1 1 1 0 0 0 0 (by decide)
  · exact test (-1) 1 1 (-1) 0 1 (-2) 1 1 1 0 (by decide)
  · exact (h rfl).elim
