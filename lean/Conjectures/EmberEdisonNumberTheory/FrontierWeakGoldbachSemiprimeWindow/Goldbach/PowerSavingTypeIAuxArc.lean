import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.PowerSavingDefs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingTypeIAuxArc (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.TypeI

open Finset
open scoped Classical

noncomputable section

theorem shell_exponent_pos (p : PSExponents) : 0 < a p - p.s := by
  have hm := p.margin
  unfold rangeGap at hm
  unfold a c
  linarith [p.c_lt]

private theorem B₀_le_sqrt (p : PSExponents) {X : ℕ} (hx : 1 ≤ x X) :
    B₀ X p ≤ Real.sqrt (x X) := by
  rw [B₀, Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le hx
  unfold a c
  linarith [p.c_pos, p.s_pos]

private def liftedNum (d : ArcData) : ℤ :=
  (d.num : ℤ) + (d.q : ℤ) * d.shift

private theorem liftedNum_div (d : ArcData) (hq : 0 < (d.q : ℝ)) :
    (liftedNum d : ℝ) / d.q = (d.num : ℝ) / d.q + d.shift := by
  unfold liftedNum
  push_cast
  rw [add_div]
  field_simp

private theorem den_dvd_of_cross_eq (d d' : ArcData) (hc : d.num.Coprime d.q)
    (he : liftedNum d * (d'.q : ℤ) = liftedNum d' * (d.q : ℤ)) : d.q ∣ d'.q := by
  have hcop : IsCoprime (d.num : ℤ) (d.q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  have hcop' : IsCoprime (liftedNum d) (d.q : ℤ) := hcop.add_mul_left_left d.shift
  have hdvd : (d.q : ℤ) ∣ liftedNum d * (d'.q : ℤ) := by
    rw [he, mul_comm]
    exact dvd_mul_right _ _
  exact Int.natCast_dvd_natCast.mp (hcop'.symm.dvd_of_dvd_mul_left hdvd)

private theorem mul_error_le {q order : ℕ} {β : ℝ} (hq : 0 < (q : ℝ))
    (hβ : |β| ≤ 1 / (((order : ℝ) + 1) * q)) :
    (q : ℝ) * |β| ≤ 1 / ((order : ℝ) + 1) := by
  calc
    _ ≤ (q : ℝ) * (1 / (((order : ℝ) + 1) * q)) :=
      mul_le_mul_of_nonneg_left hβ hq.le
    _ = _ := by field_simp

end
end Goldbach.TypeI
