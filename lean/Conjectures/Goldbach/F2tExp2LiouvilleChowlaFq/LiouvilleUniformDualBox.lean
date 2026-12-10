import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleUniformDual
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFibreQuotient

namespace LiouvilleUniformDualBox

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part29a Char2Chowla.Part29b
open LiouvilleUniformDual LiouvilleMaskedPeriod LiouvilleFibreQuotient
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def shiftInput (F v : K[X]) (x : K[X] × K[X]) : K[X] :=
  F + X*frobNormMapK x + v

/-- Contains both the square-divisor congruence and the possible Möbius zero at X. -/
noncomputable def guard (d G F v : K[X]) (x : K[X] × K[X]) : ℤ :=
  if d ∣ shiftInput F v x ∧ ¬(X ∣ G /ₘ d ∧ X*d ∣ shiftInput F v x) then 1 else 0

theorem abs_guard (d G F v : K[X]) (x : K[X] × K[X]) : |guard d G F v x| ≤ 1 := by
  unfold guard
  split_ifs <;> decide

theorem guard_periodic {d R : K[X]} (hdR : d ∣ R) (G F v : K[X]) :
    periodic R (guard d G F v) := by
  intro x a b
  obtain ⟨e,rfl⟩ := hdR
  let inc := X*d*(d*e^2*frobNormMapK (a,b))
  have he : shiftInput F v (x.1+d*e*a, x.2+d*e*b) = shiftInput F v x + inc := by
    unfold shiftInput
    change F+X*frobNormMapK (x+(d*e*a,d*e*b))+v = _
    rw [frobNormMapK_add]
    dsimp [inc,frobNormMapK]
    ring
  have hXd : X*d ∣ inc := dvd_mul_right _ _
  have hD : d ∣ inc := (dvd_mul_left d X).trans hXd
  unfold guard
  simp only [he, dvd_add_left hXd, dvd_add_left hD]

noncomputable def maskedOriginal (d G F v : K[X]) (x : K[X] × K[X]) : ℤ :=
  if d ∣ shiftInput F v x then
    muK ((G /ₘ d)^2 + X*(shiftInput F v x /ₘ d)^2) else 0

/-- The same sharp T-dual coordinate works for every short divisor, even when their
X-adic valuations disagree. -/
theorem pullback {d G F v : K[X]} (hd : d.Monic) (hG : d ∣ G) {c : K} (hc : c ≠ 0)
    (x : K[X] × K[X]) :
    let e := effective d G
    let y := tdualAffineK (sqrtK c⁻¹) false (tdualCaffK c F false) x
    maskedOriginal d G F v x =
      -(guard d G F v x) *
        maskedMu ((C c⁻¹*G) /ₘ e) e (tdualShiftK c false v) y := by
  intro e y
  have he : frobNormMapK y + tdualShiftK c false v = C c⁻¹*X*shiftInput F v x := by
    exact frobNormMapK_tdualAffineK_add_shift c F v false x
  unfold maskedOriginal guard maskedMu
  rw [he]
  by_cases hdY : d ∣ shiftInput F v x
  · have heY := (effective_dvd_scaled hd hG hdY c⁻¹).1
    have hx : X*d ∣ shiftInput F v x ↔ X ∣ shiftInput F v x /ₘ d := by
      obtain ⟨a,ha⟩ := hdY
      rw [ha, mul_divByMonic_cancel_left _ hd, mul_comm X d, mul_dvd_mul_iff_left hd.ne_zero]
    rw [ite_eq_left hdY, ite_eq_left heY, uniform_sharp hd hG hdY (inv_ne_zero hc)]
    by_cases h : X ∣ G /ₘ d ∧ X ∣ shiftInput F v x /ₘ d
    · simp [h, hx, hdY]
    · simp [h, hx, hdY,e]
  · simp [hdY]

end LiouvilleUniformDualBox
