import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring

namespace F511Local

set_option maxHeartbeats 1000000 in
private theorem eleventh : ∀ v : ZMod 23, v = 0 ∨ v^11 = 1 ∨ v^11 = -1 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem obstruction : ∀ u : ZMod 23, (u^5 + (1-u)^5 ≠ 0) ∧
    (u^5 + (1-u)^5 ≠ 5^5) ∧ (u^5 + (1-u)^5 ≠ -(5^5)) := by
  decide +kernel

private theorem exclude (u v : ZMod 23) : u^5 + (1-u)^5 ≠ 5^5 * v^11 := by
  obtain ⟨h0, h1, h2⟩ := obstruction u
  rcases eleventh v with e|e|e
  · simpa only [e, zero_pow (by decide : (11:ℕ) ≠ 0), mul_zero] using h0
  · simpa only [e, mul_one] using h1
  · simpa only [e, mul_neg, mul_one] using h2

private theorem dvd23_aux (x y z a : ZMod 23) (hs : 5*(x+y) = a^11)
    (he : x^5 + y^5 = z^11) : a = 0 := by
  by_contra ha
  have e1 : a^11 * a^11 = 1 := by
    rcases eleventh a with e|e|e
    · exact False.elim (ha e)
    · rw [e, one_mul]
    · rw [e, neg_mul_neg, one_mul]
  apply exclude (5*a^11*x) (a^5*z)
  have hy : 1 - 5*a^11*x = 5*a^11*y := by
    apply sub_eq_iff_eq_add.mpr
    calc
      1 = a^11 * (5*(x+y)) := by rw [hs, e1]
      _ = _ := by ring
  rw [hy]
  calc
    _ = 5^5 * a^55 * (x^5 + y^5) := by ring
    _ = _ := by rw [he]; ring

theorem dvd23 {x y z a : ℤ} (hs : 5*(x+y) = a^11) (he : x^5+y^5 = z^11) :
    (23 : ℤ) ∣ a ∧ (23 : ℤ)^11 ∣ x+y ∧ (23 : ℤ) ∣ z := by
  have hs' : 5*((x : ZMod 23) + y) = (a : ZMod 23)^11 := by
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_pow] using congrArg (fun n : ℤ => (n : ZMod 23)) hs
  have he' : (x : ZMod 23)^5 + y^5 = (z : ZMod 23)^11 := by
    simpa only [Int.cast_add, Int.cast_pow] using congrArg (fun n : ℤ => (n : ZMod 23)) he
  have ha : (23 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 23).mp (dvd23_aux _ _ _ _ hs' he')
  have p : Prime (23 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 23)
  have hs23 : (23 : ℤ)^11 ∣ x+y := by
    have hc : IsCoprime (23 : ℤ) 5 := ⟨2,-9, by decide⟩
    apply hc.pow_left.dvd_of_dvd_mul_left
    rw [hs]
    exact pow_dvd_pow_of_dvd ha _
  refine ⟨ha, hs23, p.dvd_of_dvd_pow (n:=11) ?_⟩
  rw [← he, show x^5+y^5 = (x+y)*(x^4-x^3*y+x^2*y^2-x*y^3+y^4) by ring]
  exact dvd_mul_of_dvd_left ((dvd_pow_self (23 : ℤ) (by decide : 11 ≠ 0)).trans hs23) _

end F511Local
