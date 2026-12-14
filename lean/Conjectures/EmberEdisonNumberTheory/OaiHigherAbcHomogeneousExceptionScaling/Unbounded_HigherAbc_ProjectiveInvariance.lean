import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc

open MvPolynomial
variable {n : ℕ}

theorem hom_eval_scale {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d)
    (f g : MvPolynomial σ R →+* S)
    (t : S) (hC : ∀ r, f (C r) = g (C r))
    (hX : ∀ i, f (X i) = t * g (X i)) :
    f p = t ^ d * g p := by
  classical
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [monomial_eq, map_mul, map_mul, hC]
  simp only [Finsupp.prod, map_prod, map_pow, hX, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hp (mem_support_iff.mp he)]
  rw [Finsupp.weight_apply]
  simp only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  rw [mul_left_comm]

lemma aeval_scale {ι R : Type} [CommRing R] [Algebra ℚ R] {P : MvPolynomial ι ℚ} {d : ℕ}
    (hp : P.IsHomogeneous d) (x : ι → R) (t : R) :
    aeval (t • x) P = t ^ d * aeval x P :=
  hom_eval_scale hp (aeval _).toRingHom (aeval _).toRingHom t
    (by simp) (by simp)

lemma avoid_smul_iff {E : Type} [Field E] [CharZero E] {P : MvPolynomial (Fin n) ℚ} {d : ℕ}
    (hp : P.IsHomogeneous d) (a : Fin (n + 1) → E) {t : E} (ht : t ≠ 0) :
    aeval ((t • a) ∘ Fin.castSucc) P ≠ 0 ↔ aeval (a ∘ Fin.castSucc) P ≠ 0 := by
  change aeval (t • (a ∘ Fin.castSucc)) P ≠ 0 ↔ _
  rw [aeval_scale hp, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ ht)]

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc
