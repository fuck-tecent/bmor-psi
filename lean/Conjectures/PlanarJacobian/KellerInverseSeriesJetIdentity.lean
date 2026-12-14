import Mathlib

namespace Conjectures.PlanarJacobian.KellerInverseSeriesJetIdentityAux

variable {k : Type*} [Field k]

private noncomputable def jacobianDerivation (P : MvPolynomial (Fin 2) k) :
    Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
  MvPolynomial.pderiv 0 P • MvPolynomial.pderiv 1 -
    MvPolynomial.pderiv 1 P • MvPolynomial.pderiv 0

private theorem jacobianDerivation_apply (P F : MvPolynomial (Fin 2) k) :
    jacobianDerivation P F =
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 F -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 F := by
  simp only [jacobianDerivation, sub_apply, smul_apply, smul_eq_mul]

private noncomputable def jet
    (D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
    (F : MvPolynomial (Fin 2) k) : PowerSeries k :=
  PowerSeries.mk fun n => MvPolynomial.constantCoeff ((D^[n]) F) / (n.factorial : k)

private theorem jet_coeff
    (D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
    (F : MvPolynomial (Fin 2) k) (n : ℕ) :
    PowerSeries.coeff n (jet D F) =
      MvPolynomial.constantCoeff ((D^[n]) F) / (n.factorial : k) :=
  PowerSeries.coeff_mk _ _

private theorem jet_constantCoeff
    (D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
    (F : MvPolynomial (Fin 2) k) :
    PowerSeries.constantCoeff (jet D F) = MvPolynomial.constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, jet_coeff,
    Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, div_one]

private theorem jet_zero
    (D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) :
    jet D 0 = 0 := by
  apply PowerSeries.ext
  intro n
  rw [jet_coeff, Function.iterate_fixed D.map_zero, map_zero, zero_div, map_zero]

private theorem jet_add
    (D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
    (F G : MvPolynomial (Fin 2) k) : jet D (F + G) = jet D F + jet D G := by
  have iterate_additive (n : ℕ) (F G : MvPolynomial (Fin 2) k) :
      (D^[n]) (F + G) = (D^[n]) F + (D^[n]) G := by
    induction n generalizing F G with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply, map_add, ih]
  apply PowerSeries.ext
  intro n
  simp only [map_add, jet_coeff, iterate_additive, add_div]

private theorem jet_algebraMap
    (D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) (a : k) :
    jet D (algebraMap k (MvPolynomial (Fin 2) k) a) = algebraMap k (PowerSeries k) a := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, jet_constantCoeff,
      MvPolynomial.algebraMap_eq, PowerSeries.algebraMap_eq, MvPolynomial.constantCoeff_C,
      PowerSeries.constantCoeff_C]
  | succ n =>
    rw [jet_coeff, Function.iterate_succ_apply, D.map_algebraMap,
      Function.iterate_fixed D.map_zero, map_zero, zero_div, PowerSeries.algebraMap_eq,
      PowerSeries.coeff_succ_C]

private theorem succCast_ne_zero [CharZero k] (n : ℕ) : (n : k) + 1 ≠ 0 := by
  rw [← Nat.cast_succ]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)

private theorem jet_derivative [CharZero k]
    (D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
    (F : MvPolynomial (Fin 2) k) :
    PowerSeries.derivative (jet D F) = jet D (D F) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, jet_coeff, jet_coeff, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div_swap]
  exact div_mul_cancel₀ _ (succCast_ne_zero n)

private theorem jet_mul [CharZero k]
    (D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
    (F G : MvPolynomial (Fin 2) k) : jet D (F * G) = jet D F * jet D G := by
  apply PowerSeries.ext
  intro n
  induction n generalizing F G with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, jet_constantCoeff, map_mul]
  | succ n ih =>
    apply mul_right_cancel₀ (succCast_ne_zero (k := k) n)
    rw [← PowerSeries.coeff_derivative (jet D (F * G)) n,
      ← PowerSeries.coeff_derivative (jet D F * jet D G) n,
      jet_derivative, D.leibniz, (PowerSeries.derivative (R := k)).leibniz]
    simp only [smul_eq_mul, jet_add, map_add, ih, jet_derivative]

private noncomputable def jetHom [CharZero k]
    (D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) :
    MvPolynomial (Fin 2) k →ₐ[k] PowerSeries k where
  toFun := jet D
  map_zero' := jet_zero D
  map_one' := by simpa only [map_one] using jet_algebraMap D (1 : k)
  map_add' := jet_add D
  map_mul' := jet_mul D
  commutes' := jet_algebraMap D

end Conjectures.PlanarJacobian.KellerInverseSeriesJetIdentityAux

open Conjectures.PlanarJacobian.KellerInverseSeriesJetIdentityAux in
theorem Conjectures.PlanarJacobian.KellerInverseSeriesJetIdentity : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ P Q : A,

    J P Q = 1 → MvPolynomial.constantCoeff P = 0 → MvPolynomial.constantCoeff Q = 0 →
    let D : A → A := J P
    ∃ u : Fin 2 → PowerSeries k,
      (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
      MvPolynomial.aeval u P = 0 ∧ MvPolynomial.aeval u Q = PowerSeries.X ∧
      ∀ F : A, ∀ s : ℕ, MvPolynomial.constantCoeff ((D^[s]) F) =
        (s.factorial : k) * PowerSeries.coeff s (MvPolynomial.aeval u F)) := by
  intro k _ _
  dsimp only
  intro P Q hJ hP hQ
  let D := jacobianDerivation P
  have hD :
      (D : MvPolynomial (Fin 2) k → MvPolynomial (Fin 2) k) = fun F =>
        MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 F -
          MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 F :=
    funext (jacobianDerivation_apply P)
  have hDP : D P = 0 := by
    rw [hD]
    ring
  have hDQ : D Q = 1 := by
    rw [hD]
    exact hJ
  let Φ := jetHom D
  let u (i : Fin 2) := Φ (MvPolynomial.X i)
  have hu : MvPolynomial.aeval u = Φ := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X u i
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro i
    change PowerSeries.constantCoeff (jet D (MvPolynomial.X i)) = 0
    rw [jet_constantCoeff, MvPolynomial.constantCoeff_X]
  · rw [hu]
    change jet D P = 0
    apply PowerSeries.derivative.ext
    · rw [jet_derivative, hDP, jet_zero, map_zero]
    · rw [jet_constantCoeff, hP, map_zero]
  · rw [hu]
    change jet D Q = PowerSeries.X
    apply PowerSeries.derivative.ext
    · rw [jet_derivative, hDQ, PowerSeries.derivative_X]
      exact map_one Φ
    · rw [jet_constantCoeff, hQ, PowerSeries.constantCoeff_X]
  · intro F s
    rw [hu, ← hD]
    change MvPolynomial.constantCoeff ((D^[s]) F) =
      (s.factorial : k) * PowerSeries.coeff s (jet D F)
    rw [jet_coeff, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))]
