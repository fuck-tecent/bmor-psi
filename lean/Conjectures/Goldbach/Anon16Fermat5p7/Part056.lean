import Mathlib.Tactic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Basic

namespace F57Half
open Polynomial
abbrev F := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩



theorem noNorm11 (A B : F[X]) (c : F) (ha : A.natDegree ≤ 5)
    (hn : A ≠ 0 ∨ B ≠ 0)
    (he : A^2 - X^7 * B^2 = C c * (X-1)^11) : False := by
  have hc : c ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, sub_eq_zero] at he
    by_cases hb : B = 0
    · rw [hb, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
      exact pow_ne_zero _ (hn.resolve_right (not_not.mpr hb)) he
    have hx := congrArg natDegree he
    rw [natDegree_pow, natDegree_mul (pow_ne_zero 7 X_ne_zero) (pow_ne_zero 2 hb),
        natDegree_pow, natDegree_pow, natDegree_X] at hx
    omega
  let a := A.eval 0
  have hua : a^2 = -c := by
    have ht := congrArg (eval 0) he
    simpa [a, show (-1:F)^11 = -1 by decide] using ht
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hua
    exact (neg_ne_zero.mpr hc) hua.symm
  let D : F[X] := C a * (X-1)^18
  have hfrob : (X-1 : F[X])^25 = X^25 - 1 := by
    simpa using (sub_pow_char_pow (X : F[X]) 1 2)
  have hd : D^2 = C (-c) * ((X-1)^11 * (X^25 - 1)) := by
    dsimp [D]
    rw [mul_pow, ← map_pow, hua, ← hfrob, ← pow_add, ← pow_mul]
  have hdiv : X^7 ∣ (A-D)*(A+D) := by
    refine ⟨B^2 + C c * (X-1)^11 * X^18, ?_⟩
    rw [show (A-D)*(A+D) = A^2-D^2 by ring, hd, map_neg]
    linear_combination he
  have hcop : IsCoprime (X^7 : F[X]) (A+D) := by
    apply IsCoprime.pow_left
    apply prime_X.coprime_iff_not_dvd.mpr
    intro h
    have ht := eval_eq_zero_of_dvd_of_eval_eq_zero h (x := 0) (by simp)
    have h2 : (2 : F) ≠ 0 := by decide
    apply mul_ne_zero h2 ha0
    simpa [D, a, two_mul, show (-1:F)^18 = 1 by decide] using ht
  have hh : X^7 ∣ A-D := hcop.dvd_of_dvd_mul_right hdiv
  have hs := X_pow_dvd_iff.mp hh 6 (by decide)
  have hchoose : (↑(Nat.choose 18 6) : F) = 4 := by decide
  have hcoeff : ((X-1 : F[X])^18).coeff 6 = 4 := by
    rw [show (X-1 : F[X]) = X + C (-1) by simp [sub_eq_add_neg],
        coeff_X_add_C_pow, hchoose]
    decide
  rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < 6)] at hs
  dsimp only [D] at hs
  rw [coeff_C_mul, hcoeff, zero_sub, neg_eq_zero] at hs
  exact (mul_ne_zero ha0 (by decide : (4 : F) ≠ 0)) hs

end F57Half
