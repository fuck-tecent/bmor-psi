import Conjectures.EmberEdisonNumberTheory.OaiVojtaJacobianChartInterpolation.Unbounded_Switch_AdjoinCoordinate
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_ProjectiveLineSpecialization
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Filter MvPolynomial

variable {I K : Type} [Field K] [CharZero K]

lemma Specializes.mvaeval {y : K → I → K} {x : I → K} {z : Option K}
    (h : ∀ i, Specializes z (fun t => y t i) (x i)) (p : MvPolynomial I ℚ) :
    Specializes z (fun t => aeval (y t) p) (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    exact .const _
  | add p q ih jh =>
    simp only [map_add]
    exact ih.add jh
  | mul_X p i ih =>
    simp only [map_mul, aeval_X]
    exact ih.mul (h i)

lemma eval_extend_zero (x : I → K) (p : MvPolynomial (Option I) ℚ) :
    aeval (extend x 0) p = aeval x ((optionEquivLeft ℚ I p).eval 0) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [optionEquivLeft_C]
  | add p q ih jh => simp [ih, jh]
  | mul_X p i ih => cases i <;> simp [ih, optionEquivLeft_X_none, optionEquivLeft_X_some]

variable {x : I → K}

lemma factor (hx : AlgebraicIndependent ℚ x)
    {p : MvPolynomial (Option I) ℚ} (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : _), p = X none ^ n * q ∧ aeval (extend x 0) q ≠ 0 := by
  obtain ⟨q, hpq, hq⟩ :=
    (optionEquivLeft ℚ I p).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
      (by simpa using hp) 0
  rw [map_zero, sub_zero] at hpq
  refine ⟨(optionEquivLeft ℚ I p).rootMultiplicity 0, (optionEquivLeft ℚ I).symm q, ?_, ?_⟩
  · apply (optionEquivLeft ℚ I).injective
    rw [map_mul, map_pow, optionEquivLeft_X_none, AlgEquiv.apply_symm_apply]
    exact hpq
  · rw [eval_extend_zero, AlgEquiv.apply_symm_apply]
    exact mt (algebraicIndependent_iff.mp hx _) (mt Polynomial.dvd_iff_isRoot.mpr hq)

theorem eventually_algebraicIndependent [Countable I] (hx : AlgebraicIndependent ℚ x)
    {y : K → I → K} (hy : ∀ i, Specializes (some 0) (fun t => y t i) (x i)) :
    ∀ᶠ t in cocountable, AlgebraicIndependent ℚ (extend (y t) t) := by
  have : Countable (MvPolynomial (Option I) ℚ) := AddMonoidAlgebra.coeff_injective.countable
  have : CountableInterFilter (cocountable : Filter K) :=
    cardinalInterFilter_aleph_one_iff.mp inferInstance
  simp only [algebraicIndependent_iff]
  rw [eventually_countable_forall]
  intro p
  by_cases hp : p = 0
  · exact Eventually.of_forall fun _ _ => hp
  obtain ⟨n, q, rfl, hq⟩ := factor hx hp
  have h (i) : Specializes (some 0) (fun t => extend (y t) t i) (extend x 0 i) := by
    cases i
    · exact .id _
    · exact hy _
  filter_upwards [(Specializes.mvaeval h q).eventually_ne hq, eventually_cocardinal_ne 0]
    with t hqt ht
  rw [map_mul, map_pow, aeval_X]
  exact fun h => (mul_ne_zero (pow_ne_zero _ ht) hqt h).elim

end OAI.NumberTheory.Vojta.Unbounded.Switch
