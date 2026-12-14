import Conjectures.Goldbach.Anon03Single.AsIFunds
import Conjectures.Goldbach.Ogp03IntervalOne.Scale
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsIFundQ.
Raise the cutoff for the smooth part.
-/

open Filter

open ASingle.TI
namespace Ogp

/-- The thirty-three factors of the final product may each use one
thirty-third of the logarithmic budget. -/
private lemma geom_product {X S W R : ℕ} (hX : 0 < (X : ℝ))
    (hs : (S : ℝ) ≤ Real.exp (Real.log X / 33))
    (hw : (W : ℝ) ≤ Real.exp (Real.log X / 33))
    (hr : (R : ℝ) ≤ Real.exp (Real.log X / 33)) :
    (S * S * W * W) ^ 8 * R ≤ X := by
  let y := Real.exp (Real.log X / 33)
  have hq : (S:ℝ) * S * W * W ≤ y * y * y * y := by
    dsimp only [y]
    gcongr
  have h : ((S:ℝ) * S * W * W) ^ 8 * R ≤ X := by
    calc
      _ ≤ (y * y * y * y) ^ 8 * y :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hq _) hr (by positivity) (by positivity)
      _ = y ^ 33 := by ring
      _ = (X : ℝ) := by
        dsimp only [y]
        rw [← Real.exp_nat_mul, show (↑(33:ℕ):ℝ) * (Real.log X / 33) = Real.log X by
          norm_num; ring, Real.exp_log hX]
  exact_mod_cast h

private lemma geom_wall {X : ℕ} (hX : 0 < (X:ℝ)) (hx : 1000 ≤ Real.log X) :
    (Wall X:ℝ) ≤ Real.exp (Real.log X / 33) := by
  have h₁ : 1 ≤ Real.exp (Real.log X * (1/40)) :=
    Real.one_le_exp_iff.mpr (by linarith)
  have h₂ : 2 ≤ Real.exp (Real.log X / 33 - Real.log X * (1/40)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith
  unfold Wall
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (X:ℝ)^(1/40:ℝ))).le.trans ?_
  rw [Real.rpow_def_of_pos hX]
  calc
    _ ≤ Real.exp (Real.log X * (1/40)) * 2 := by linarith
    _ ≤ Real.exp (Real.log X * (1/40)) *
        Real.exp (Real.log X / 33 - Real.log X * (1/40)) :=
      mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma geom {ε B A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
      let Q := topQ ε H X
      let S := Cut ε H
      let W := Wall X
      let R := cutoff A H
      1 ≤ X ∧ 1 ≤ S ∧ 1 ≤ W ∧ bigZ ε H ≤ Q ∧ S ≤ X ∧ W ≤ X ∧ Q ≤ X ∧
      ((S*W : ℕ):ℝ) ≤ (X:ℝ)/R ∧ (Q:ℝ)^8 ≤ (X:ℝ)/R := by
  have hlog : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < ε / 16)).comp hlog
  have hcut := (isLittleO_rpow_exp_pos_mul_atTop (epsD A)
    (by norm_num : (0:ℝ) < 1/100)).bound one_pos
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop (2000+B),
    hpow.eventually_ge_atTop 100, hlog.eventually hcut] with H hH hL hP hR
  intro X h hv
  let L := Real.log H
  have hL' : 2000 ≤ L := by linarith only [hL,hB]
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hS : L ^ (1 - ε/16) ≤ L / 100 := by
    have hm := mul_le_mul_of_nonneg_left (show 100 ≤ L ^ (ε/16) from hP)
      (Real.rpow_nonneg hL0.le (1 - ε/16))
    rw [← Real.rpow_add hL0, sub_add_cancel, Real.rpow_one] at hm
    linarith
  have hHX : Real.exp (L / 2) ≤ X := by
    have ht := (Real.rpow_le_rpow_of_exponent_le hL1
      (show (3/5:ℝ) ≤ 1 - ε/16 by linarith)).trans hS
    refine le_trans (b := Real.exp (L - L ^ (3/5:ℝ))) (Real.exp_le_exp.mpr (by linarith)) ?_
    rw [sub_eq_add_neg, Real.exp_add, show Real.exp L = H from Real.exp_log (Nat.cast_pos.mpr hH)]
    exact hv.2.2.2.1
  have hx : 0 < (X:ℝ) := (Real.exp_pos _).trans_le hHX
  have hx' : 1 ≤ X := Nat.cast_pos.mp hx
  have hlx : L / 2 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hHX
  have hb : L / 100 ≤ Real.log X / 33 := by linarith
  have hs : 1 ≤ Cut ε H := by
    apply Nat.le_floor
    rw [Nat.cast_one, Real.one_le_exp_iff]
    exact Real.rpow_nonneg hL0.le _
  have hw : 1 ≤ Wall X := by
    have ht := (Real.one_le_rpow (show (1:ℝ) ≤ X by exact_mod_cast hx')
      (by norm_num : (0:ℝ) ≤ 1/40)).trans (Nat.le_ceil _)
    exact_mod_cast ht
  have hr : 1 ≤ cutoff A H := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow hL1 (by unfold epsD; positivity)
  have hz : bigZ ε H ≤ Cut ε H :=
    Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
  have hs' : (Cut ε H : ℝ) ≤ Real.exp (Real.log X / 33) :=
    (Nat.floor_le (Real.exp_nonneg _)).trans (Real.exp_le_exp.mpr (hS.trans hb))
  have hr' : (cutoff A H : ℝ) ≤ Real.exp (Real.log X / 33) := by
    have hR' : L ^ (epsD A) ≤ Real.exp (1/100 * L) := by
      refine (le_abs_self _).trans ?_
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul] using hR
    exact (Nat.floor_le (Real.rpow_nonneg hL0.le _)).trans
      (hR'.trans (Real.exp_le_exp.mpr (by linarith)))
  have hprod : topQ ε H X ^ 8 * cutoff A H ≤ X :=
    geom_product hx hs' (geom_wall hx (by linarith)) hr'
  have hq : Cut ε H * Wall X ≤ topQ ε H X :=
    (Nat.le_pow (by decide : 0 < (2:ℕ))).trans_eq (by unfold topQ; ring)
  have hsq := (Nat.le_mul_of_pos_right (Cut ε H) hw).trans hq
  have hwq := (Nat.le_mul_of_pos_left (Wall X) hs).trans hq
  have hqx : topQ ε H X ≤ X := (Nat.le_pow (by decide : 0 < (8:ℕ))).trans
    ((Nat.le_mul_of_pos_right _ hr).trans hprod)
  have hfin : (topQ ε H X:ℝ)^8 ≤ (X:ℝ) / cutoff A H := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hr)]
    exact_mod_cast hprod
  exact ⟨hx', hs, hw, hz.trans hsq, hsq.trans hqx, hwq.trans hqx, hqx,
    le_trans (by exact_mod_cast hq.trans (Nat.le_pow (by decide : 0 < (8:ℕ)))) hfin, hfin⟩

end Ogp
