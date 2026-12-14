import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local unit-class calculation for the quadratic descent on the ramified branch.
The ambient ring has characteristic four. The polynomial for t is the real
cyclotomic polynomial for conductor eleven. The proof also works with a
nonreduced coefficient ring satisfying the displayed conditions. -/

namespace F511Delta

variable {R : Type*} [CommRing R] (t : R)

def beta := t^4+3*t^3+2*t^2+t+1
def u := t + 1
def v := t - 1

theorem beta_spec
    (hf : (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1) = 0) (h4 : (4:R) = 0) :
    (t-2)*beta t=5 := by
  unfold beta
  linear_combination (1) * hf + (-t - 2) * h4

set_option maxHeartbeats 800000 in
theorem deltaTwo
    (hf : (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1) = 0) (h4 : (4:R) = 0) :
    (2 - beta t)^31 = (2*t + 3) := by
  have e3 : (2 - beta t)^3 = (3*t^3 + 2*t^2 + t + 1) := by
    unfold beta
    linear_combination (-t^7 - 8*t^6 - 29*t^5 - 72*t^4 - 146*t^3 - 261*t^2 - 452*t - 764) * hf + (-324*t^4 - 871*t^3 - 170*t^2 + 685*t + 191) * h4
  have e7 : (2 - beta t)^7 = (t^3 + 3*t^2 + t) := by
    rw [show (7 : ℕ) = 3 * 2 + 1 by decide, pow_succ, pow_mul, e3]
    unfold beta
    linear_combination (-9*t^5 - 30*t^4 - 70*t^3 - 150*t^2 - 251*t - 495) * hf + (-184*t^4 - 554*t^3 - 146*t^2 + 434*t + 124) * h4
  have e15 : (2 - beta t)^15 = (t^4 + 3*t^3 + 3*t^2 + 2*t + 1) := by
    rw [show (15 : ℕ) = 7 * 2 + 1 by decide, pow_succ, pow_mul, e7]
    unfold beta
    linear_combination (-t^5 - 8*t^4 - 27*t^3 - 60*t^2 - 115*t - 201) * hf + (-87*t^4 - 235*t^3 - 50*t^2 + 179*t + 50) * h4
  have e31 : (2 - beta t)^31 = (2*t + 3) := by
    rw [show (31 : ℕ) = 15 * 2 + 1 by decide, pow_succ, pow_mul, e15]
    unfold beta
    linear_combination (-t^7 - 8*t^6 - 31*t^5 - 84*t^4 - 185*t^3 - 359*t^2 - 649*t - 1130) * hf + (-483*t^4 - 1302*t^3 - 270*t^2 + 1010*t + 282) * h4
  exact e31

set_option maxHeartbeats 800000 in
theorem deltaFive
    (hf : (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1) = 0) (h4 : (4:R) = 0) :
    (5 - beta t)^31 = (2*t^4 + 2*t^3 + 3) := by
  have e3 : (5 - beta t)^3 = (3*t^2 + t + 3) := by
    unfold beta
    linear_combination (-t^7 - 8*t^6 - 29*t^5 - 72*t^4 - 137*t^3 - 216*t^2 - 344*t - 539) * hf + (-234*t^4 - 625*t^3 - 114*t^2 + 478*t + 150) * h4
  have e7 : (5 - beta t)^7 = (2*t^3 + t^2 + 2*t) := by
    rw [show (7 : ℕ) = 3 * 2 + 1 by decide, pow_succ, pow_mul, e3]
    unfold beta
    linear_combination (-9*t^3 - 24*t^2 - 67*t - 140) * hf + (-52*t^4 - 179*t^3 - 36*t^2 + 125*t + 44) * h4
  have e15 : (5 - beta t)^15 = (t^4 + 3*t^3 + 2*t^2) := by
    rw [show (15 : ℕ) = 7 * 2 + 1 by decide, pow_succ, pow_mul, e7]
    unfold beta
    linear_combination (-4*t^5 - 12*t^4 - 33*t^3 - 70*t^2 - 108*t - 244) * hf + (-66*t^4 - 262*t^3 - 81*t^2 + 210*t + 61) * h4
  have e31 : (5 - beta t)^31 = (2*t^4 + 2*t^3 + 3) := by
    rw [show (31 : ℕ) = 15 * 2 + 1 by decide, pow_succ, pow_mul, e15]
    unfold beta
    linear_combination (-t^7 - 8*t^6 - 29*t^5 - 70*t^4 - 135*t^3 - 232*t^2 - 391*t - 659) * hf + (-278*t^4 - 745*t^3 - 143*t^2 + 592*t + 164) * h4
  exact e31

set_option maxHeartbeats 800000 in
theorem deltaU
    (hf : (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1) = 0) (h4 : (4:R) = 0) :
    (u t)^31 = (2*t^4 + 2*t^3 + 3) := by
  have e3 : (u t)^3 = (t^3 + 3*t^2 + 3*t + 1) := by
    unfold u
    linear_combination (0) * hf + (0) * h4
  have e7 : (u t)^7 = (3*t^4 + 2*t^3 + 3*t^2 + 2) := by
    rw [show (7 : ℕ) = 3 * 2 + 1 by decide, pow_succ, pow_mul, e3]
    unfold u
    linear_combination (t^2 + 6*t + 19) * hf + (10*t^4 + 31*t^3 + 14*t^2 - 14*t - 5) * h4
  have e15 : (u t)^15 = (3*t^4 + 3*t^3 + 2*t^2 + 1) := by
    rw [show (15 : ℕ) = 7 * 2 + 1 by decide, pow_succ, pow_mul, e7]
    unfold u
    linear_combination (9*t^4 + 12*t^3 + 58*t^2 + 51*t + 223) * hf + (34*t^4 + 219*t^3 + 117*t^2 - 179*t - 55) * h4
  have e31 : (u t)^31 = (2*t^4 + 2*t^3 + 3) := by
    rw [show (31 : ℕ) = 15 * 2 + 1 by decide, pow_succ, pow_mul, e15]
    unfold u
    linear_combination (9*t^4 + 18*t^3 + 57*t^2 + 75*t + 202) * hf + (55*t^4 + 213*t^3 + 82*t^2 - 170*t - 51) * h4
  exact e31

set_option maxHeartbeats 800000 in
theorem deltaV
    (hf : (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1) = 0) (h4 : (4:R) = 0) :
    (v t)^31 = (2*t^3 + 2*t + 3) := by
  have e3 : (v t)^3 = (t^3 + t^2 + 3*t + 3) := by
    unfold v
    linear_combination (0) * hf + (-t^2 - 1) * h4
  have e7 : (v t)^7 = (3*t^4 + t^2 + 2) := by
    rw [show (7 : ℕ) = 3 * 2 + 1 by decide, pow_succ, pow_mul, e3]
    unfold v
    linear_combination (t^2 + 9) * hf + (-t^4 + 9*t^3 + 7*t^2 - 9*t - 5) * h4
  have e15 : (v t)^15 = (t^4 + t^3 + 2*t^2 + 2*t + 1) := by
    rw [show (15 : ℕ) = 7 * 2 + 1 by decide, pow_succ, pow_mul, e7]
    unfold v
    linear_combination (9*t^4 - 18*t^3 + 60*t^2 - 111*t + 283) * hf + (-129*t^4 + 160*t^3 + 279*t^2 - 184*t - 72) * h4
  have e31 : (v t)^31 = (2*t^3 + 2*t + 3) := by
    rw [show (31 : ℕ) = 15 * 2 + 1 by decide, pow_succ, pow_mul, e15]
    unfold v
    linear_combination (t^4 + 7*t^2 - t + 28) * hf + (-3*t^4 + 21*t^3 + 19*t^2 - 22*t - 8) * h4
  exact e31

theorem deltaPair
    (hf : (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1) = 0) (h4 : (4:R) = 0) :
    (2 - beta t)^31 * (5 - beta t)^31 = (2*t^4 + 2*t^3 + 2*t + 1) := by
  rw [deltaTwo t hf h4, deltaFive t hf h4]
  linear_combination (4) * hf + (t^4 + 5*t^3 + 3*t^2 - 2*t + 1) * h4

theorem deltaUV
    (hf : (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1) = 0) (h4 : (4:R) = 0) :
    (u t * v t)^31 = (2*t^4 + 2*t + 1) := by
  rw [mul_pow, deltaU t hf h4, deltaV t hf h4]
  linear_combination (4*t^2 + 20) * hf + (20*t^3 + 14*t^2 - 14*t - 3) * h4

set_option maxHeartbeats 1400000 in
theorem class_intersection
    (hf : (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1) = 0) (h4 : (4:R) = 0) (h2 : (2:R) ≠ 0)
    {d : R} (hl : d = 1 ∨ d = (5 - beta t)^31 ∨ d = (2 - beta t)^31 ∨
      d = (2 - beta t)^31 * (5 - beta t)^31)
    (hg : d = 1 ∨ d = (u t)^31 ∨ d = (v t)^31 ∨ d = (u t * v t)^31) :
    d = 1 ∨ d = (5 - beta t)^31 := by
  rcases hl with h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · rw [deltaTwo t hf h4] at h
    rw [deltaU t hf h4, deltaV t hf h4, deltaUV t hf h4] at hg
    rw [h] at hg
    exfalso
    apply h2
    rcases hg with e|e|e|e
    · linear_combination (-2) * hf + (-2*t^3 - 2*t^2 + t + 1) * h4 + (t^4 + t) * e
    · linear_combination (2*t^3 + 8*t - 2) * hf + (8*t^4 + 4*t^3 - 8*t^2 - t + 1) * h4 + (t^4 + t + 1) * e
    · linear_combination (2*t - 2) * hf + (3*t^4 - 3*t^2 + t + 1) * h4 + (t^3 + t + 1) * e
    · linear_combination (2*t^2 + 8) * hf + (6*t^3 + 5*t^2 - 6*t - 2) * h4 + (t^3 + t^2 + 1) * e
  · rw [deltaPair t hf h4] at h
    rw [deltaU t hf h4, deltaV t hf h4, deltaUV t hf h4] at hg
    rw [h] at hg
    exfalso
    apply h2
    rcases hg with e|e|e|e
    · linear_combination (-2*t^3 - 8*t - 2) * hf + (-7*t^4 - 8*t^3 + 4*t^2 + 3*t + 1) * h4 + (t^4 + t + 1) * e
    · linear_combination (-2) * hf + (t^4 - 2*t^3 - 2*t^2 + 2*t + 1) * h4 + (t^4 + t) * e
    · linear_combination (-2*t^2 - 8) * hf + (-6*t^3 - 5*t^2 + 6*t + 3) * h4 + (t^3 + t^2 + 1) * e
    · linear_combination (2 - 2*t) * hf + (-3*t^4 + 3*t^2 - t) * h4 + (t^3 + t + 1) * e

theorem local_independent
    (hf : (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1) = 0) (h4 : (4:R) = 0) (h2 : (2:R) ≠ 0) :
    (2 - beta t)^31 ≠ 1 ∧ (5 - beta t)^31 ≠ 1 ∧ (2 - beta t)^31 * (5 - beta t)^31 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deltaTwo t hf h4]
    intro e
    apply h2
    linear_combination (-2) * hf + (-2*t^3 - 2*t^2 + t + 1) * h4 + (t^4 + t) * e
  · rw [deltaFive t hf h4]
    intro e
    apply h2
    linear_combination (-2*t^3 - 2*t^2 - 10*t - 6) * hf + (-9*t^4 - 12*t^3 + 3*t^2 + 7*t + 2) * h4 + (t^4 + t^3 + t^2) * e
  · rw [deltaPair t hf h4]
    intro e
    apply h2
    linear_combination (-2*t^3 - 8*t - 2) * hf + (-7*t^4 - 8*t^3 + 4*t^2 + 3*t + 1) * h4 + (t^4 + t + 1) * e

theorem global_independent
    (hf : (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1) = 0) (h4 : (4:R) = 0) (h2 : (2:R) ≠ 0) :
    (u t)^31 ≠ 1 ∧ (v t)^31 ≠ 1 ∧ (u t * v t)^31 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deltaU t hf h4]
    intro e
    apply h2
    linear_combination (-2*t^3 - 2*t^2 - 10*t - 6) * hf + (-9*t^4 - 12*t^3 + 3*t^2 + 7*t + 2) * h4 + (t^4 + t^3 + t^2) * e
  · rw [deltaV t hf h4]
    intro e
    apply h2
    linear_combination (2 - 2*t) * hf + (-3*t^4 + 3*t^2 - t) * h4 + (t^3) * e
  · rw [deltaUV t hf h4]
    intro e
    apply h2
    linear_combination (-2) * hf + (-2*t^3 - 2*t^2 + t + 1) * h4 + (t + 1) * e

theorem explicit_units
    (hf : t^5+t^4-4*t^3-3*t^2+3*t+1 = 0) :
    u t * (t^4-4*t^2+t+2) = 1 ∧ v t * (t^4+2*t^3-2*t^2-5*t-2) = 1 ∧
    t*(-t^4-t^3+4*t^2+3*t-3) = 1 ∧ (t^2-2)*(t^4-3*t^2+t) = 1 := by
  unfold u v
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hf
  · linear_combination hf
  · linear_combination -hf
  · linear_combination (t-1)*hf

end F511Delta
