import Mathlib

/-!
DL 块 F2b-(iii-b)：尖点情形的多项式引理。
P(0) = 1，deg P ≤ p，P 的 X^{p−1} 系数为 0，P^{p+1} = Q^p（p ≥ 2，特征 0）⇒ P = 1，且 Q 为常数。
-/

namespace DLCusp

open Polynomial

theorem cusp_poly {L : Type} [Field L] [CharZero L] {p : ℕ} (hp : 2 ≤ p) {P Q : L[X]}
    (hP0 : P.coeff 0 = 1) (hdeg : P.natDegree ≤ p) (hcoef : P.coeff (p - 1) = 0)
    (hrel : P ^ (p + 1) = Q ^ p) : P = 1 ∧ Q.natDegree = 0 := by
  classical
  -- 在 RatFunc 里取 c 使 P = c^p
  have hcop : Nat.Coprime (p + 1) p := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]; exact Nat.coprime_one_right p
  have hrel' : (algebraMap L[X] (RatFunc L) P) ^ (p + 1) = (algebraMap L[X] (RatFunc L) Q) ^ p := by
    rw [← map_pow, ← map_pow, hrel]
  obtain ⟨c, hcP, hcQ⟩ := (pow_eq_pow_iff_of_coprime hcop).1 hrel'
  -- c 在 L[X] 上整，所以是多项式
  have hint : IsIntegral L[X] c := by
    refine ⟨X ^ p - C P, ?_, ?_⟩
    · exact monic_X_pow_sub_C _ (by omega)
    · rw [eval₂_sub, eval₂_X_pow, eval₂_C, ← hcP, sub_self]
  obtain ⟨c', hc'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := L[X]) (K := RatFunc L)).1 hint
  have hPc : P = c' ^ p := by
    apply IsFractionRing.injective L[X] (RatFunc L)
    rw [map_pow, hc', hcP]
  have hQc : Q = c' ^ (p + 1) := by
    apply IsFractionRing.injective L[X] (RatFunc L)
    rw [map_pow, hc', hcQ]
  -- deg c' ≤ 1
  have hc0 : c' ≠ 0 := by
    rintro rfl
    rw [hPc, zero_pow (by omega)] at hP0
    simp at hP0
  have hdc : c'.natDegree ≤ 1 := by
    have := hdeg
    rw [hPc, natDegree_pow] at this
    by_contra h
    push_neg at h
    nlinarith
  -- c' = C a + C b * X
  have hcform : c' = C (c'.coeff 0) + C (c'.coeff 1) * X := by
    rw [add_comm]; exact eq_X_add_C_of_natDegree_le_one hdc
  set a := c'.coeff 0
  set b := c'.coeff 1
  have ha : a ^ p = 1 := by
    rw [← hP0, hPc, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
  have ha0 : a ≠ 0 := by
    rintro h
    rw [h, zero_pow (by omega)] at ha
    exact zero_ne_one ha
  have hb : b = 0 := by
    by_contra hb
    have hfac : c' = C b * (X + C (a / b)) := by
      rw [mul_add, ← C_mul, mul_div_cancel₀ a hb, hcform]; ring
    have := hcoef
    rw [hPc, hfac, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow] at this
    have hpc : ((p.choose (p - 1)) : L) ≠ 0 := by
      rw [Nat.choose_symm (by omega), Nat.choose_one_right]; exact_mod_cast (by omega : p ≠ 0)
    have : b ^ p * ((a / b) ^ (p - (p - 1)) * (p.choose (p - 1) : L)) = 0 := this
    rcases mul_eq_zero.1 this with h | h
    · exact hb (pow_eq_zero_iff (by omega) |>.1 h)
    · rcases mul_eq_zero.1 h with h | h
      · exact ha0 (by
          have := pow_eq_zero_iff (n := p - (p - 1)) (by omega) |>.1 h
          rwa [div_eq_zero_iff, or_iff_left hb] at this)
      · exact hpc h
  have hcC : c' = C a := by rw [hcform, hb, map_zero, zero_mul, add_zero]
  refine ⟨?_, ?_⟩
  · rw [hPc, hcC, ← C_pow, ha, map_one]
  · rw [hQc, hcC, ← C_pow]; exact natDegree_C _

end DLCusp
