import Conjectures.Goldbach.Anon03Single.AsIRoughCore
import Conjectures.Goldbach.Anon03Single.AsITrunc
import Conjectures.Goldbach.Anon03Single.AsISmoothTail
import Conjectures.Goldbach.Anon03Single.AsIPrefix
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuShortMajorAux
import Conjectures.Goldbach.Ogp03IntervalOne.Smooth
import Conjectures.Goldbach.Ogp03IntervalOne.Support
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsIRoughD.
Raise the cutoff for the smooth part.
-/

/-!
Apply the floor comparison at U = W². The smooth integers contribute at
most Cut plus the smooth tail. The remaining error uses the uniform
Möbius estimate between W and U. The lower bound on X uses the scales in
Goldbach-Proofs contributors, Apache-2.0, CuShortMajorAux.lean.
-/

open Filter Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
open ASingle.TI
namespace Ogp

private lemma rough_scales {ε A : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
    10 ≤ L ∧ ∀ X : ℕ, (H:ℝ) * Real.exp (-(L^(3/5:ℝ))) ≤ X → X ≤ H →
      1 ≤ Wall X ∧ Real.exp (L/100) ≤ (Wall X:ℝ) ∧
      L^(A+3) ≤ (Wall X:ℝ) ∧ Cut ε H ≤ Wall X ∧ Wall X * Wall X ≤ H := by
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop (show 0 < ε/16 by positivity)).comp ht
  filter_upwards [CU.ShortMajor.eventually_limits he (A+3) 1,ht.eventually_ge_atTop 100,
    ht'.eventually_ge_atTop 100,eventually_ge_atTop 1] with H hl hL heps hH
  intro L
  have h100 : 100 ≤ L := hL
  have hL0 : 0 < L := by linarith
  refine ⟨by linarith,?_⟩
  intro X hx hxH
  have hH0 : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hX0 : 0 < (X:ℝ) := lt_of_lt_of_le (by positivity) hx
  have hX1 : 1 ≤ (X:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp hX0)
  have hlow : Real.exp (L/100) ≤ (X:ℝ)^(1/40:ℝ) :=
    (hl.x_lower (X := (X:ℝ)) (by rw [Real.exp_log hH0]; exact hx)).trans
      (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hwall : Real.exp (L/100) ≤ (Wall X:ℝ) := hlow.trans (Nat.le_ceil _)
  have h2 : 2 ≤ Real.exp (L/100) := by linarith [Real.add_one_le_exp (L/100)]
  have hW : 1 ≤ Wall X := by exact_mod_cast (show (1:ℝ) ≤ Wall X by linarith)
  refine ⟨hW,hwall,hl.column.trans hwall,?_,?_⟩
  · have hc : 100 ≤ L^(ε/16) := heps
    have hm := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hL0.le (1-ε/16))
    rw [← Real.rpow_add hL0,sub_add_cancel,Real.rpow_one] at hm
    have hc' : L^(1-ε/16) ≤ L/100 := by linarith only [hm]
    exact_mod_cast ((Nat.floor_le (Real.exp_nonneg _)).trans
      (Real.exp_le_exp.mpr hc')).trans hwall
  · have h2x := h2.trans hlow
    have hw : (Wall X:ℝ) ≤ (X:ℝ)^(1/40:ℝ) * (X:ℝ)^(1/40:ℝ) := by
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (X:ℝ)^(1/40:ℝ))).le.trans ?_
      nlinarith only [h2x]
    have hsq : (Wall X:ℝ) * Wall X ≤ (X:ℝ) := by
      refine (mul_self_le_mul_self (by positivity) hw).trans ?_
      rw [← Real.rpow_add hX0,← Real.rpow_add hX0]
      exact (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1/40:ℝ)+1/40+
        (1/40+1/40) ≤ 1)).trans_eq (Real.rpow_one _)
    exact (show Wall X * Wall X ≤ X by exact_mod_cast hsq).trans hxH

private lemma rough_decay_bound {A L U W r : ℝ} (hL : 10 ≤ L) (hU : 0 < U)
    (hW : L^(A+3) ≤ W) (heq : U = W * W)
    (hr : U * r ≤ W + (W + U / L^(A+3)) + 2 * U * (2*L) / L^(A+3)) :
    r ≤ 1 / L^A := by
  have hL0 : 0 < L := by linarith
  have hD : 0 < L^(A+3) := by positivity
  have hW0 := hD.trans_le hW
  have hw : W ≤ U / L^(A+3) :=
    (le_div_iff₀ hD).mpr ((mul_le_mul_of_nonneg_left hW hW0.le).trans_eq heq.symm)
  have hf : 3 + 4*L ≤ L^3 := by
    have hsq : 10*L ≤ L*L := by gcongr
    nlinarith only [hL,hsq,mul_le_mul_of_nonneg_right hsq hL0.le]
  refine le_of_mul_le_mul_left (hr.trans ?_) hU
  calc
    _ ≤ U / L^(A+3) + (U / L^(A+3) + U / L^(A+3)) + 2 * U * (2*L) / L^(A+3) := by
      gcongr
    _ = U / L^(A+3) * (3 + 4*L) := by ring
    _ ≤ U / L^(A+3) * L^3 := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = U * (1 / L^A) := by
      rw [Real.rpow_add hL0,show L^(3:ℝ) = L^3 by norm_cast]
      field_simp

lemma roughD_decay (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) {ε A : ℝ}
    (he : 0 < ε) (he1 : ε < 1) (hA : 0 < A) :
    ∀ᶠ H : ℕ in Filter.atTop, ∀ X h : ℕ, 1 ≤ h → h ≤ bigZ ε H →
      (H:ℝ) * Real.exp (-((Real.log H)^(3/5:ℝ))) ≤ X → X ≤ H →
      |roughD (bigZ ε H) (Wall X) h| ≤ 1/(Real.log H)^A := by
  have hA' : 0 < A+3 := by positivity
  filter_upwards [rough_scales (A := A) he, rough_prefix hGRH he he1 hA',
    smooth_tail he he1 hA'] with H hscale hp hs X h hh hhz hx hxH
  let W := Wall X
  let U := W * W
  let L := Real.log (H:ℝ)
  have hL : 10 ≤ L := hscale.1
  obtain ⟨hW,hLow,hDW,hCut,hUH⟩ := hscale.2 X hx hxH
  have hWU : W ≤ U := Nat.le_mul_of_pos_right _ hW
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr (hW.trans hWU)
  have hLg : Lg U ≤ 2*L := by
    have hl : Real.log U ≤ L := Real.log_le_log hU (Nat.cast_le.mpr hUH)
    unfold Lg
    linarith only [hL,hl]
  have hD : 0 < L^(A+3) := Real.rpow_pos_of_pos (by linarith) _
  have htr := rough_trunc (z := bigZ ε H) hW hWU hD (fun Y hw hu =>
    hp Y (hLow.trans (Nat.cast_le.mpr hw)) (hu.trans hUH))
  have hf := (rough_full_bound (bigZ ε H) U (Cut ε H)).trans
    (add_le_add (Nat.cast_le.mpr hCut) (hs U))
  rw [roughD_one hh hhz]
  apply rough_decay_bound hL hU hDW (Nat.cast_mul W W)
  refine htr.trans (add_le_add (add_le_add le_rfl hf) ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLg (by positivity)) hD.le

end Ogp
end
