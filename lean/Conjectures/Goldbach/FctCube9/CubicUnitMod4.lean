import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace FctCube9.Rational

def sqC (r s t : ℤ) := r^2 + 12*s*t - 18*t^2
def sqD (r s t : ℤ) := 2*r*s + 6*t^2
def sqE (r s t : ℤ) := s^2 + 2*r*t - 6*s*t + 9*t^2

theorem cubic_mod4_check : ∀ r s t : ZMod 4,
    let c := r^2 + 12*s*t - 18*t^2
    let d := 2*r*s + 6*t^2
    let e := s^2 + 2*r*t - 6*s*t + 9*t^2
    3*c - 5*d + 6*e = 0 →
    (-5*c + 6*d = 0 ∧ c - 5*e = 0) ∨ c - 5*e = 2 := by decide

theorem cubic_coefficient_obstruction (r s t U w d : ℤ)
    (hd : d % 2 = 1) (hUW : U % 2 = 1 ∨ w % 2 = 1)
    (hc : -5*sqC r s t + 6*sqD r s t = U-3*d*w^2)
    (ha : 3*sqC r s t - 5*sqD r s t + 6*sqE r s t = 0)
    (hb : sqC r s t - 5*sqE r s t = d*w^2) : False := by
  have zz (x : ℤ) : ((x : ZMod 4).val : ℤ) = x % 4 := by
    rw [ZMod.val_intCast]; omega
  have castA := congrArg (fun x : ℤ => (x : ZMod 4)) ha
  have castB := congrArg (fun x : ℤ => (x : ZMod 4)) hb
  have castC := congrArg (fun x : ℤ => (x : ZMod 4)) hc
  simp only [sqC, sqD, sqE] at castA castB castC
  push_cast at castA castB castC
  have h := cubic_mod4_check (r : ZMod 4) (s : ZMod 4) (t : ZMod 4) castA
  simp only [castB, castC] at h
  have parity : ∀ D W V : ZMod 4,
      D.val % 2 = 1 → (V.val % 2 = 1 ∨ W.val % 2 = 1) →
      ¬ ((V - 3*D*W^2 = 0 ∧ D*W^2 = 0) ∨ D*W^2 = 2) := by decide
  exact parity d w U (by have hh := zz d; omega)
    (by have hw := zz w; have hu := zz U; omega) h

theorem cubic_unit_square_expansion {R : Type*} [CommRing R] (a : R)
    (ha : a^3 + 3*a^2 - 6 = 0) (r s t : ℤ) :
    (a^2 + 3*a - 5) * ((r : R) + (s : R)*a + (t : R)*a^2)^2 =
    ((-5*sqC r s t + 6*sqD r s t : ℤ) : R) +
    ((3*sqC r s t - 5*sqD r s t + 6*sqE r s t : ℤ) : R)*a +
    ((sqC r s t - 5*sqE r s t : ℤ) : R)*a^2 := by
  simp only [sqC, sqD, sqE]
  push_cast
  linear_combination
    ((t:R)^2*a^3 + 2*(s:R)*(t:R)*a^2 +
      ((s:R)^2 + 2*(r:R)*(t:R) - 5*(t:R)^2)*a +
      2*(r:R)*(s:R) - 10*(s:R)*(t:R) + 21*(t:R)^2) * ha

def CoeffUnique {R : Type*} [CommRing R] (a : R) : Prop :=
  ∀ r s t r' s' t' : ℤ, (r:R)+(s:R)*a+(t:R)*a^2 =
    (r':R)+(s':R)*a+(t':R)*a^2 → r=r' ∧ s=s' ∧ t=t'

theorem no_cubic_unit_twist {R : Type*} [CommRing R] (a : R)
    (ha : a^3 + 3*a^2 - 6 = 0) (hu : CoeffUnique a) (U w d : ℤ)
    (hd : d % 2 = 1) (hw : U % 2 = 1 ∨ w % 2 = 1) (r s t : ℤ) :
    (a^2+3*a-5) * ((r:R)+(s:R)*a+(t:R)*a^2)^2 ≠
      (U:R)-(d:R)*(w:R)^2*(3-a^2) := by
  intro e
  rw [cubic_unit_square_expansion a ha r s t] at e
  have eg : (U:R)-(d:R)*(w:R)^2*(3-a^2) =
      ((U-3*d*w^2 : ℤ) : R) + ((0:ℤ):R)*a + ((d*w^2:ℤ):R)*a^2 := by
    push_cast; ring
  obtain ⟨hc,ha',hb⟩ := hu _ _ _ _ _ _ (e.trans eg)
  exact cubic_coefficient_obstruction r s t U w d hd hw hc ha' hb




end FctCube9.Rational
