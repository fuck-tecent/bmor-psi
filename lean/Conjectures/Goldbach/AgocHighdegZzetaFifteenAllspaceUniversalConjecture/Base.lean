import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Adapted for conductor 15 from @zhengjieji, Seven, Part001 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0 -/
open NumberField Polynomial IsCyclotomicExtension

namespace Fifteen
noncomputable section

abbrev K := CyclotomicField 15 ℚ
abbrev O := 𝓞 K

local instance : IsCyclotomicExtension {15} ℚ K :=
  CyclotomicField.isCyclotomicExtension 15 ℚ

def fifteenth : ℤ[X] := X^8 - X^7 + X^5 - X^4 + X^3 - X + 1

theorem fifteenth_eq : fifteenth = cyclotomic 15 ℤ := by
  apply mul_right_cancel₀ (cyclotomic_ne_zero 3 ℤ)
  rw [show 15 = 3 * 5 by rfl, ← cyclotomic_expand_eq_cyclotomic_mul
    (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 3)]
  simp [fifteenth]
  ring

def root15 : O := (zeta_spec 15 ℚ K).toInteger

lemma primitive : IsPrimitiveRoot root15 15 :=
  (zeta_spec 15 ℚ K).toInteger_isPrimitiveRoot

set_option maxHeartbeats 800000 in
lemma root_minpoly : minpoly ℤ root15 = fifteenth := by
  rw [fifteenth_eq, ← RingOfIntegers.minpoly_coe root15]
  change minpoly ℤ (zeta 15 ℚ K) = cyclotomic 15 ℤ
  exact (cyclotomic_eq_minpoly (zeta_spec 15 ℚ K) (by decide)).symm

lemma root_equation :
    root15^8 - root15^7 + root15^5 - root15^4 + root15^3 - root15 + 1 = 0 := by
  have h := minpoly.aeval ℤ root15
  rw [root_minpoly] at h
  simpa only [fifteenth, map_add, map_sub, map_pow, aeval_X, map_one] using h

def periodBasis : PowerBasis ℤ O := (zeta_spec 15 ℚ K).integralPowerBasis

lemma periodBasis_gen : periodBasis.gen = root15 :=
  (zeta_spec 15 ℚ K).integralPowerBasis_gen

def quotientEquiv : (ℤ[X] ⧸ Ideal.span ({fifteenth} : Set ℤ[X])) ≃+* O := by
  have h : minpoly ℤ periodBasis.gen = fifteenth := by
    rw [periodBasis_gen, root_minpoly]
  exact (AdjoinRoot.equiv' fifteenth periodBasis
    (by rw [h, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (by rw [← h]; exact minpoly.aeval ℤ periodBasis.gen)).toRingEquiv

private lemma square_ann : Polynomial.aeval (root15 ^ 2) (minpoly ℤ periodBasis.gen) = 0 := by
  rw [periodBasis_gen, root_minpoly]
  simp only [fifteenth, map_add, map_sub, map_pow, Polynomial.aeval_X, map_one]
  linear_combination
    (root15^8 + root15^7 - root15^5 - root15^4 - root15^3 + root15 + 1) * root_equation

def periodRotate : O →+* O :=
  (periodBasis.lift (root15 ^ 2) square_ann).toRingHom

lemma periodRotate_root : periodRotate root15 = root15 ^ 2 := by
  have h := periodBasis.lift_gen (root15 ^ 2) square_ann
  rw [periodBasis_gen] at h
  exact h

end
end Fifteen
