import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Adapted for conductor 20 from @zhengjieji, Seven, Part001 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0 -/
open NumberField Polynomial IsCyclotomicExtension

namespace Twenty
noncomputable section

abbrev K := CyclotomicField 20 ℚ
abbrev O := 𝓞 K

local instance : IsCyclotomicExtension {20} ℚ K :=
  CyclotomicField.isCyclotomicExtension 20 ℚ

def twentieth : ℤ[X] := X^8 - X^6 + X^4 - X^2 + 1

theorem twentieth_eq : twentieth = cyclotomic 20 ℤ := by
  apply mul_right_cancel₀ (cyclotomic_ne_zero 4 ℤ)
  rw [show 20 = 4 * 5 by rfl, ← cyclotomic_expand_eq_cyclotomic_mul
    (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 4)]
  rw [show cyclotomic 4 ℤ = (1:ℤ[X]) + X ^ 2 by
    rw [show 4 = 2 ^ (1 + 1) by rfl, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ]]
  simp [twentieth]
  ring

def root20 : O := (zeta_spec 20 ℚ K).toInteger

lemma primitive : IsPrimitiveRoot root20 20 :=
  (zeta_spec 20 ℚ K).toInteger_isPrimitiveRoot

set_option maxHeartbeats 800000 in
lemma root_minpoly : minpoly ℤ root20 = twentieth := by
  rw [twentieth_eq, ← RingOfIntegers.minpoly_coe root20]
  change minpoly ℤ (zeta 20 ℚ K) = cyclotomic 20 ℤ
  exact (cyclotomic_eq_minpoly (zeta_spec 20 ℚ K) (by decide)).symm

lemma root_equation :
    root20^8 - root20^6 + root20^4 - root20^2 + 1 = 0 := by
  have h := minpoly.aeval ℤ root20
  rw [root_minpoly] at h
  simpa only [twentieth, map_add, map_sub, map_pow, aeval_X, map_one] using h

def periodBasis : PowerBasis ℤ O := (zeta_spec 20 ℚ K).integralPowerBasis

lemma periodBasis_gen : periodBasis.gen = root20 :=
  (zeta_spec 20 ℚ K).integralPowerBasis_gen

def quotientEquiv : (ℤ[X] ⧸ Ideal.span ({twentieth} : Set ℤ[X])) ≃+* O := by
  have h : minpoly ℤ periodBasis.gen = twentieth := by
    rw [periodBasis_gen, root_minpoly]
  exact (AdjoinRoot.equiv' twentieth periodBasis
    (by rw [h, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (by rw [← h]; exact minpoly.aeval ℤ periodBasis.gen)).toRingEquiv

private lemma cube_ann : Polynomial.aeval (root20 ^ 3) (minpoly ℤ periodBasis.gen) = 0 := by
  rw [periodBasis_gen, root_minpoly]
  simp only [twentieth, map_add, map_sub, map_pow, Polynomial.aeval_X, map_one]
  linear_combination
    (root20^16 + root20^14 - root20^10 - root20^8 - root20^6 + root20^2 + 1) * root_equation

def periodRotate : O →+* O :=
  (periodBasis.lift (root20 ^ 3) cube_ann).toRingHom

lemma periodRotate_root : periodRotate root20 = root20 ^ 3 := by
  have h := periodBasis.lift_gen (root20 ^ 3) cube_ann
  rw [periodBasis_gen] at h
  exact h

end
end Twenty
