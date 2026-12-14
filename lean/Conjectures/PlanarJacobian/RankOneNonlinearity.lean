import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open MvPolynomial

namespace RankOneNonlinearityProof

private abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private noncomputable def directional {k : Type*} [Field k] (v : Fin 2 → k) (H : Plane k) :
    Plane k :=
  C (v 0) * pderiv 0 H + C (v 1) * pderiv 1 H

private noncomputable def line {k : Type*} [Field k] (v : Fin 2 → k) :
    Plane k →+* Polynomial (Plane k) :=
  eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (X i) + Polynomial.C (C (v i)) * Polynomial.X)

private theorem line_C {k : Type*} [Field k] (v : Fin 2 → k) (c : k) :
    line v (C c) = Polynomial.C (C c) := by simp [line]

private theorem line_X {k : Type*} [Field k] (v : Fin 2 → k) (i : Fin 2) :
    line v (X i) = Polynomial.C (X i) + Polynomial.C (C (v i)) * Polynomial.X := by
  simp [line]

private theorem derivative_line {k : Type*} [Field k] (v : Fin 2 → k) (H : Plane k) :
    (line v H).derivative = line v (directional v H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [line_C, directional]
  | add p q hp hq =>
    simp only [map_add, hp, hq, directional, map_mul]
    ring
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp]
    fin_cases i <;>
      simp [directional, line_C, line_X, Polynomial.derivative_mul,
        show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide] <;> ring

private theorem eval_line {k : Type*} [Field k] (v : Fin 2 → k) (a H : Plane k) :
    (line v H).eval a = bind₁ (fun i => X i + C (v i) * a) H := by
  let f : Fin 2 → Plane k := fun i => X i + C (v i) * a
  change ((Polynomial.evalRingHom a).comp (line v)) H = (bind₁ f).toRingHom H
  have eq : (Polynomial.evalRingHom a).comp (line v) = (bind₁ f).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [line_C]
    · intro i
      simp [line_X, f]
  rw [eq]

private theorem bind₁_fixed_of_directional_zero {k : Type*} [Field k] [CharZero k]
    (v : Fin 2 → k) (H : Plane k) (h : directional v H = 0) (a : Plane k) :
    bind₁ (fun i => X i + C (v i) * a) H = H := by
  have hd : (line v H).derivative = 0 := by rw [derivative_line, h, map_zero]
  have hc : line v H = Polynomial.C ((line v H).coeff 0) := by
    apply AddMonoidAlgebra.ext
    ext n : 1
    change (line v H).coeff n = (Polynomial.C ((line v H).coeff 0)).coeff n
    cases n with
    | zero => simp
    | succ n =>
      have hcoeff := congrArg (fun p : Polynomial (Plane k) => p.coeff n) hd
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcoeff
      have hn : (n : Plane k) + 1 ≠ 0 := by
        intro he
        have hcast : ((n + 1 : ℕ) : k) = 0 := by
          have hk := congrArg (constantCoeff : Plane k →+* k) he
          simpa [Nat.cast_succ] using hk
        exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hcast
      rw [Polynomial.coeff_C_succ]
      exact (mul_eq_zero.mp hcoeff).resolve_right hn
  calc
    _ = (line v H).eval a := (eval_line v a H).symm
    _ = (line v H).eval 0 := by rw [hc, Polynomial.eval_C, Polynomial.eval_C]
    _ = H := by simpa [bind₁_X_left] using eval_line v 0 H

end RankOneNonlinearityProof

open RankOneNonlinearityProof in
theorem Conjectures.PlanarJacobian.RankOneNonlinearity : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (v : Fin 2 → k) (H : A),
    let F : Fin 2 → A := fun i => X i + MvPolynomial.C (v i) * H
    let G : Fin 2 → A := fun i => X i - MvPolynomial.C (v i) * H
    J (F 0) (F 1) = 1 →
    (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
      (fun i => MvPolynomial.bind₁ G (F i)) = X) := by
  classical
  intro k _ _ A X J v H F G h
  have hJ : J (F 0) (F 1) = 1 + directional v H := by
    simp [J, F, X, directional,
      show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]
    ring
  have hz : directional v H = 0 := by
    calc
      directional v H = (1 + directional v H) - 1 := by ring
      _ = 0 := by rw [← hJ, h, sub_self]
  have hF : bind₁ F H = H := bind₁_fixed_of_directional_zero v H hz H
  have hG : bind₁ G H = H := by
    simpa [G, X, sub_eq_add_neg] using bind₁_fixed_of_directional_zero v H hz (-H)
  constructor
  · funext i
    change bind₁ F (X i - C (v i) * H) = X i
    rw [map_sub, map_mul, bind₁_X_right, bind₁_C_right, hF]
    exact add_sub_cancel_right _ _
  · funext i
    change bind₁ G (X i + C (v i) * H) = X i
    rw [map_add, map_mul, bind₁_X_right, bind₁_C_right, hG]
    exact sub_add_cancel _ _
