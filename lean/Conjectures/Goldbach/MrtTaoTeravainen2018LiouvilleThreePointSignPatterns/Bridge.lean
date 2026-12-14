import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.Core
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.EntropyFunctionalEq
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.U3InverseBohr
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelU3
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransference
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceBase
import Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms

/-!
# Bridge Module for Tao-Teravainen (2018) Three-Point Liouville Sign Patterns

Wires the four upstream and sibling ingredients into the `CutSmallTransference` interface:
- `gtNuLinearForms4_proved : GtNuLinearForms4Prop`
- `u3InverseBohrSharp_proved : U3InverseBohrSharpProp`
- `lambdaQU3Small_proved : LambdaQU3SmallProp`
- `twoPointChowla_proved : TwoPointChowlaStmt`
and proves the master reduction `three_point_sign_patterns_of_orthog`.
-/

namespace MrtTt2018

open scoped BigOperators

noncomputable section

private lemma exists_shift_sharp_of_bohrCutoff {P : ℕ} [NeZero P]
    (S : Finset (ZMod P)) {ρ κ c₁ : ℝ} (hρκ : 0 ≤ ρ * κ)
    (f : ZMod P → ℂ) (φ : ZMod P → ℝ) (h : ZMod P)
    (hcorr : c₁ ≤ ‖(P : ℂ)⁻¹ * ∑ x : ZMod P,
      f x * (bohrCutoff S ρ κ (x - h) : ℂ) * eR (φ (x - h))‖) :
    ∃ y ∈ BohrSet S (ρ * κ),
      c₁ ≤ ‖(P : ℂ)⁻¹ * ∑ z ∈ BohrSet S ρ, f (z + (h - y)) * eR (φ (z - y))‖ := by
  set Bκ : Finset (ZMod P) := BohrSet S (ρ * κ)
  have hBκ_ne : Bκ.Nonempty := ⟨0, zero_mem_bohrSet S hρκ⟩
  have hBκ_pos : (0 : ℝ) < (Bκ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBκ_ne)
  let term : ZMod P → ℂ := fun y =>
    (P : ℂ)⁻¹ * ∑ z ∈ BohrSet S ρ, f (z + (h - y)) * eR (φ (z - y))
  have hrew :
      (P : ℂ)⁻¹ * ∑ x : ZMod P, f x * (bohrCutoff S ρ κ (x - h) : ℂ) * eR (φ (x - h)) =
      (Bκ.card : ℂ)⁻¹ * ∑ y ∈ Bκ, term y := by
    have hshift1 :
        ∑ x : ZMod P, f x * (bohrCutoff S ρ κ (x - h) : ℂ) * eR (φ (x - h)) =
        ∑ u : ZMod P, f (u + h) * (bohrCutoff S ρ κ u : ℂ) * eR (φ u) := by
      rw [← sum_add_right_zmod
        (fun x => f x * (bohrCutoff S ρ κ (x - h) : ℂ) * eR (φ (x - h))) h]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [add_sub_cancel_right]
    rw [hshift1]
    have hexp :
        ∑ u : ZMod P, f (u + h) * (bohrCutoff S ρ κ u : ℂ) * eR (φ u) =
        (Bκ.card : ℂ)⁻¹ * ∑ y ∈ Bκ, ∑ u : ZMod P,
          (if u + y ∈ BohrSet S ρ then (1 : ℂ) else 0) * (f (u + h) * eR (φ u)) := by
      have hpt : ∀ u : ZMod P,
          f (u + h) * (bohrCutoff S ρ κ u : ℂ) * eR (φ u) =
          (Bκ.card : ℂ)⁻¹ * ∑ y ∈ Bκ,
            (if u + y ∈ BohrSet S ρ then (1 : ℂ) else 0) * (f (u + h) * eR (φ u)) := by
        intro u
        unfold bohrCutoff
        change f (u + h) * (((Bκ.card : ℝ)⁻¹ *
            ∑ y ∈ Bκ, if u + y ∈ BohrSet S ρ then (1 : ℝ) else 0 : ℝ) : ℂ) * eR (φ u) = _
        rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
        have hcast : ∀ y ∈ Bκ,
            ((if u + y ∈ BohrSet S ρ then (1 : ℝ) else 0 : ℝ) : ℂ) =
            (if u + y ∈ BohrSet S ρ then (1 : ℂ) else 0) := fun y _ => by
          by_cases hy : u + y ∈ BohrSet S ρ
          · rw [ite_eq_left hy, ite_eq_left hy, Complex.ofReal_one]
          · rw [ite_eq_right hy, ite_eq_right hy, Complex.ofReal_zero]
        rw [Finset.sum_congr rfl hcast]
        have hfac :
            f (u + h) * ((Bκ.card : ℂ)⁻¹ * ∑ y ∈ Bκ,
              if u + y ∈ BohrSet S ρ then (1 : ℂ) else 0) * eR (φ u) =
            (Bκ.card : ℂ)⁻¹ * ((∑ y ∈ Bκ,
              if u + y ∈ BohrSet S ρ then (1 : ℂ) else 0) * (f (u + h) * eR (φ u))) := by ring
        rw [hfac, Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun u _ => hpt u), ← Finset.mul_sum, Finset.sum_comm]
    rw [hexp, ← mul_assoc, mul_comm (P : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [term]
    congr 1
    rw [← sum_sub_right_zmod
      (fun u => (if u + y ∈ BohrSet S ρ then (1 : ℂ) else 0) * (f (u + h) * eR (φ u))) y]
    have hsub : ∀ z : ZMod P,
        (if z - y + y ∈ BohrSet S ρ then (1 : ℂ) else 0) * (f (z - y + h) * eR (φ (z - y))) =
        if z ∈ BohrSet S ρ then f (z + (h - y)) * eR (φ (z - y)) else 0 := fun z => by
      rw [sub_add_cancel, show z - y + h = z + (h - y) by ring]
      by_cases hz : z ∈ BohrSet S ρ
      · rw [ite_eq_left hz, ite_eq_left hz, one_mul]
      · rw [ite_eq_right hz, ite_eq_right hz, zero_mul]
    rw [Finset.sum_congr rfl (fun z _ => hsub z), ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun z : ZMod P => z ∈ BohrSet S ρ) = BohrSet S ρ := by
      ext z
      rw [Finset.mem_filter]
      exact ⟨fun hz => hz.2, fun hz => ⟨Finset.mem_univ z, hz⟩⟩
    rw [hfilt]
  obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image Bκ (fun w => ‖term w‖) hBκ_ne
  refine ⟨y, hy, ?_⟩
  rw [hrew, norm_mul, norm_inv, Complex.norm_natCast] at hcorr
  have hsum_le : ‖∑ w ∈ Bκ, term w‖ ≤ (Bκ.card : ℝ) * ‖term y‖ := by
    calc ‖∑ w ∈ Bκ, term w‖
        ≤ ∑ w ∈ Bκ, ‖term w‖ := norm_sum_le Bκ term
      _ ≤ ∑ _w ∈ Bκ, ‖term y‖ := Finset.sum_le_sum fun w hw => hymax w hw
      _ = (Bκ.card : ℝ) * ‖term y‖ := by rw [Finset.sum_const, nsmul_eq_mul]
  have havg : (Bκ.card : ℝ)⁻¹ * ‖∑ w ∈ Bκ, term w‖ ≤ ‖term y‖ := by
    calc (Bκ.card : ℝ)⁻¹ * ‖∑ w ∈ Bκ, term w‖
        ≤ (Bκ.card : ℝ)⁻¹ * ((Bκ.card : ℝ) * ‖term y‖) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hBκ_pos.le)
      _ = ‖term y‖ := inv_mul_cancel_left₀ hBκ_pos.ne' _
  exact hcorr.trans havg

private lemma bohr_sharp_to_smooth_diff_le {P : ℕ} [NeZero P]
    (S : Finset (ZMod P)) {ρ r : ℝ} (hreg : IsRegularBohr S ρ)
    (hr_pos : 0 < r) (hr_half : r ≤ 1 / 2) (h100 : 100 * (S.card : ℝ) * r ≤ 1)
    (g : ZMod P → ℂ) (hg : ∀ z, ‖g z‖ ≤ 1) :
    ‖(P : ℂ)⁻¹ * (∑ z ∈ BohrSet S ρ, g z) -
     (P : ℂ)⁻¹ * (∑ z : ZMod P, (bohrCutoff S ρ r z : ℂ) * g z)‖ ≤
      200 * (S.card : ℝ) * r := by
  have hρ_pos : 0 < ρ := hreg.1
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hreg_p := hreg.2 r (by rwa [abs_of_pos hr_pos]) (by rwa [abs_of_pos hr_pos])
  have hreg_m := hreg.2 (-r) (by rwa [abs_neg, abs_of_pos hr_pos])
    (by rwa [abs_neg, abs_of_pos hr_pos])
  rw [abs_of_pos hr_pos] at hreg_p
  rw [abs_neg, abs_of_pos hr_pos, show ρ * (1 + -r) = ρ * (1 - r) by ring] at hreg_m
  have hB_le : ((BohrSet S ρ).card : ℝ) ≤ (P : ℝ) := by
    have h1 : (BohrSet S ρ).card ≤ (Finset.univ : Finset (ZMod P)).card := Finset.card_le_univ _
    rw [Finset.card_univ, ZMod.card] at h1
    exact_mod_cast h1
  have hshell :
      ((BohrSet S (ρ * (1 + r))).card : ℝ) - ((BohrSet S (ρ * (1 - r))).card : ℝ) ≤
        (200 * (S.card : ℝ) * r) * (P : ℝ) := by
    have hdiff :
        ((BohrSet S (ρ * (1 + r))).card : ℝ) - ((BohrSet S (ρ * (1 - r))).card : ℝ) ≤
          200 * (S.card : ℝ) * r * ((BohrSet S ρ).card : ℝ) := by
      linarith [(abs_le.mp hreg_p).2, (abs_le.mp hreg_m).1]
    exact hdiff.trans (mul_le_mul_of_nonneg_left hB_le (by positivity))
  have hrew :
      (P : ℂ)⁻¹ * (∑ z ∈ BohrSet S ρ, g z) -
      (P : ℂ)⁻¹ * (∑ z : ZMod P, (bohrCutoff S ρ r z : ℂ) * g z) =
      (P : ℂ)⁻¹ * ∑ z : ZMod P,
        g z * (((if z ∈ BohrSet S ρ then (1 : ℝ) else 0) - bohrCutoff S ρ r z : ℝ) : ℂ) := by
    rw [← mul_sub]
    have hfB : Finset.univ.filter (fun z : ZMod P => z ∈ BohrSet S ρ) = BohrSet S ρ := by
      ext z
      rw [Finset.mem_filter]
      exact ⟨fun hz => hz.2, fun hz => ⟨Finset.mem_univ z, hz⟩⟩
    conv_lhs => rw [← hfB]
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ BohrSet S ρ
    · rw [ite_eq_left hz, ite_eq_left hz, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    · rw [ite_eq_right hz, ite_eq_right hz, Complex.ofReal_sub, Complex.ofReal_zero]
      ring
  rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
  have hpt : ∀ z : ZMod P,
      ‖g z * (((if z ∈ BohrSet S ρ then (1 : ℝ) else 0) - bohrCutoff S ρ r z : ℝ) : ℂ)‖ ≤
      if z ∈ BohrSet S (ρ * (1 + r)) \ BohrSet S (ρ * (1 - r)) then (1 : ℝ) else 0 := by
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbc0 := bohrCutoff_nonneg S ρ r z
    have hbc1 := bohrCutoff_le_one S (mul_pos hρ_pos hr_pos).le z
    by_cases hmem : z ∈ BohrSet S (ρ * (1 + r)) \ BohrSet S (ρ * (1 - r))
    · rw [ite_eq_left hmem]
      have habs : |(if z ∈ BohrSet S ρ then (1 : ℝ) else 0) - bohrCutoff S ρ r z| ≤ 1 := by
        by_cases hz : z ∈ BohrSet S ρ
        · rw [ite_eq_left hz, abs_le]; constructor <;> linarith
        · rw [ite_eq_right hz, abs_le]; constructor <;> linarith
      exact (mul_le_mul (hg z) habs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · rw [ite_eq_right hmem]
      have hz0 : (if z ∈ BohrSet S ρ then (1 : ℝ) else 0) - bohrCutoff S ρ r z = 0 := by
        by_cases hin : z ∈ BohrSet S (ρ * (1 - r))
        · have hin' : z ∈ BohrSet S ρ := bohrSet_mono S (by nlinarith) hin
          rw [ite_eq_left hin', bohrCutoff_eq_one_of_mem S (mul_pos hρ_pos hr_pos).le hin, sub_self]
        · have hout : z ∉ BohrSet S (ρ * (1 + r)) := fun h => hmem (Finset.mem_sdiff.mpr ⟨h, hin⟩)
          have hout' : z ∉ BohrSet S ρ := fun h => hout (bohrSet_mono S (by nlinarith) h)
          rw [ite_eq_right hout', bohrCutoff_eq_zero_of_not_mem S hout, sub_self]
      rw [hz0, abs_zero, mul_zero]
  have hsub : BohrSet S (ρ * (1 - r)) ⊆ BohrSet S (ρ * (1 + r)) := bohrSet_mono S (by nlinarith)
  calc (P : ℝ)⁻¹ * ‖∑ z : ZMod P, _‖
      ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P,
          if z ∈ BohrSet S (ρ * (1 + r)) \ BohrSet S (ρ * (1 - r)) then (1 : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => hpt z)) (by positivity)
    _ = (P : ℝ)⁻¹ * (((BohrSet S (ρ * (1 + r))).card : ℝ) -
          ((BohrSet S (ρ * (1 - r))).card : ℝ)) := by
        rw [← Finset.sum_filter]
        have hfS : Finset.univ.filter (fun z : ZMod P =>
            z ∈ BohrSet S (ρ * (1 + r)) \ BohrSet S (ρ * (1 - r))) =
            BohrSet S (ρ * (1 + r)) \ BohrSet S (ρ * (1 - r)) := by
          ext z
          rw [Finset.mem_filter]
          exact ⟨fun hz => hz.2, fun hz => ⟨Finset.mem_univ z, hz⟩⟩
        rw [hfS, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    _ ≤ (P : ℝ)⁻¹ * ((200 * (S.card : ℝ) * r) * (P : ℝ)) :=
        mul_le_mul_of_nonneg_left hshell (by positivity)
    _ = 200 * (S.card : ℝ) * r := by field_simp [hPpos.ne']

private lemma bohrCutoff_sum_eq_double_sum {P : ℕ} [NeZero P]
    (S : Finset (ZMod P)) {ρ ρ' : ℝ} (hρ : 0 < ρ) (g : ZMod P → ℂ) :
    (P : ℂ)⁻¹ * ∑ z : ZMod P, (bohrCutoff S ρ (ρ' / ρ) z : ℂ) * g z =
    ((BohrSet S ρ').card : ℂ)⁻¹ * ∑ v ∈ BohrSet S ρ,
      (P : ℂ)⁻¹ * ∑ u ∈ BohrSet S ρ', g (u + v) := by
  have hmul_r : ρ * (ρ' / ρ) = ρ' := mul_div_cancel₀ ρ' hρ.ne'
  set B' : Finset (ZMod P) := BohrSet S ρ'
  have hexp :
      ∑ z : ZMod P, (bohrCutoff S ρ (ρ' / ρ) z : ℂ) * g z =
      (B'.card : ℂ)⁻¹ * ∑ w ∈ B', ∑ z : ZMod P,
        (if z + w ∈ BohrSet S ρ then (1 : ℂ) else 0) * g z := by
    have hpt : ∀ z : ZMod P,
        (bohrCutoff S ρ (ρ' / ρ) z : ℂ) * g z =
        (B'.card : ℂ)⁻¹ * ∑ w ∈ B', (if z + w ∈ BohrSet S ρ then (1 : ℂ) else 0) * g z := by
      intro z
      unfold bohrCutoff
      rw [hmul_r]
      change (((B'.card : ℝ)⁻¹ *
          ∑ w ∈ B', if z + w ∈ BohrSet S ρ then (1 : ℝ) else 0 : ℝ) : ℂ) * g z = _
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
      have hcast : ∀ w ∈ B',
          ((if z + w ∈ BohrSet S ρ then (1 : ℝ) else 0 : ℝ) : ℂ) =
          (if z + w ∈ BohrSet S ρ then (1 : ℂ) else 0) := fun w _ => by
        by_cases hw : z + w ∈ BohrSet S ρ
        · rw [ite_eq_left hw, ite_eq_left hw, Complex.ofReal_one]
        · rw [ite_eq_right hw, ite_eq_right hw, Complex.ofReal_zero]
      rw [Finset.sum_congr rfl hcast, mul_assoc, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun z _ => hpt z), ← Finset.mul_sum, Finset.sum_comm]
  rw [hexp, ← mul_assoc, mul_comm (P : ℂ)⁻¹, mul_assoc]
  congr 1
  have hinner : ∀ w ∈ B',
      ∑ z : ZMod P, (if z + w ∈ BohrSet S ρ then (1 : ℂ) else 0) * g z =
      ∑ v ∈ BohrSet S ρ, g (v - w) := fun w _ => by
    rw [← sum_sub_right_zmod
      (fun z => (if z + w ∈ BohrSet S ρ then (1 : ℂ) else 0) * g z) w]
    have hsub : ∀ v : ZMod P,
        (if v - w + w ∈ BohrSet S ρ then (1 : ℂ) else 0) * g (v - w) =
        if v ∈ BohrSet S ρ then g (v - w) else 0 := fun v => by
      rw [sub_add_cancel]
      by_cases hv : v ∈ BohrSet S ρ
      · rw [ite_eq_left hv, ite_eq_left hv, one_mul]
      · rw [ite_eq_right hv, ite_eq_right hv, zero_mul]
    rw [Finset.sum_congr rfl (fun v _ => hsub v), ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun v : ZMod P => v ∈ BohrSet S ρ) = BohrSet S ρ := by
      ext v
      rw [Finset.mem_filter]
      exact ⟨fun hv => hv.2, fun hv => ⟨Finset.mem_univ v, hv⟩⟩
    rw [hfilt]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  refine Finset.sum_nbij (fun w : ZMod P => -w)
    (fun _ hw => neg_mem_bohrSet hw)
    (fun _ _ _ _ h => neg_inj.mp h)
    (fun u hu => ⟨-u, neg_mem_bohrSet hu, neg_neg u⟩)
    (fun w _ => ?_)
  rw [show v - w = -w + v by ring]

private lemma isLocQuad_translate {P : ℕ} [NeZero P]
    (S : Finset (ZMod P)) {ρ ρ' δs : ℝ} (hδ : 64 * ρ' + δs ≤ 64 * ρ)
    {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ) {s : ZMod P} (hs : s ∈ BohrSet S δs) :
    IsLocQuad S ρ' (fun u => φ (u + s)) := by
  intro u h₁ h₂ h₃ hu
  have hcd : cubeDiff3 (fun z => φ (z + s)) u h₁ h₂ h₃ = cubeDiff3 φ (u + s) h₁ h₂ h₃ := by
    unfold cubeDiff3
    dsimp only
    rw [show u + h₁ + h₂ + h₃ + s = u + s + h₁ + h₂ + h₃ by ring,
      show u + h₁ + h₂ + s = u + s + h₁ + h₂ by ring,
      show u + h₁ + h₃ + s = u + s + h₁ + h₃ by ring,
      show u + h₂ + h₃ + s = u + s + h₂ + h₃ by ring,
      show u + h₁ + s = u + s + h₁ by ring,
      show u + h₂ + s = u + s + h₂ by ring,
      show u + h₃ + s = u + s + h₃ by ring]
  rw [hcd]
  refine hφ (u + s) h₁ h₂ h₃ fun ω₁ ω₂ ω₃ => ?_
  have hm := bohrSet_mono S hδ (add_mem_bohrSet (hu ω₁ ω₂ ω₃) hs)
  rwa [show u + (if ω₁ then h₁ else 0) + (if ω₂ then h₂ else 0) + (if ω₃ then h₃ else 0) + s =
    (u + s) + (if ω₁ then h₁ else 0) + (if ω₂ then h₂ else 0) + (if ω₃ then h₃ else 0) by ring]
    at hm

/-- Bridge 1: 4-linear forms condition for the Selberg majorant from `GreenTao.gtNu_linear_forms`. -/
theorem gtNuLinearForms4_proved : GtNuLinearForms4Prop :=
  GreenTao.gtNu_linear_forms 4 (by omega)

/-- Bridge 2: Sharp regular-Bohr U3 inverse theorem from `U3InverseBohr.u3_inverse_bohr`. -/
theorem u3InverseBohrSharp_proved : U3InverseBohrSharpProp := by
  intro δ hδ
  obtain ⟨d, ρ₀, c₁, hρ₀, hc₁, hInv⟩ := u3_inverse_bohr δ hδ
  set η₀ : ℝ := min (1 / (400 * ((d : ℝ) + 1))) (c₁ / (800 * ((d : ℝ) + 1)))
  have hη₀ : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_le400 : η₀ ≤ 1 / 400 :=
    (min_le_left _ _).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  set ρ_min : ℝ := η₀ * ρ₀ / 2
  have hρ_min : 0 < ρ_min := by dsimp only [ρ_min]; positivity
  set c : ℝ := (c₁ / 2) / (6 / η₀) ^ d
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨d, ρ_min, c, 3, hρ_min, hc_pos, ?_⟩
  intro P _ hPp hP3 f hf hu3
  obtain ⟨S, ρ, φ, h, hSd, hρ_lo, hρ_hi, hreg, hφ, hcorr0⟩ := hInv P hPp hP3 f hf hu3
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ₀ hρ_lo
  set κ : ℝ := 1 / (200 * ((S.card : ℝ) + 1))
  have hκ_pos : 0 < κ := by positivity
  have hκ_le : κ ≤ 1 / 200 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) S.card])
  obtain ⟨y, hy, hcorr1⟩ :=
    exists_shift_sharp_of_bohrCutoff S (mul_pos hρ_pos hκ_pos).le f φ h hcorr0
  obtain ⟨ρ', hρ'_mem, hreg'⟩ := exists_regular_bohr S (mul_pos hη₀ hρ_pos)
  set r : ℝ := ρ' / ρ
  have hρ'_lo : ρ_min ≤ ρ' :=
    le_trans (by dsimp only [ρ_min]; nlinarith [hη₀, hρ_lo]) hρ'_mem.1
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ_min hρ'_lo
  have hρ'_hi : ρ' ≤ 1 / 50 := by
    have hmul := mul_le_mul hη₀_le400 hρ_hi hρ_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 400)
    linarith [hρ'_mem.2]
  have hr_lo : η₀ / 2 ≤ r := by
    dsimp only [r]; rw [le_div_iff₀ hρ_pos]; linarith [hρ'_mem.1]
  have hr_hi : r ≤ η₀ := by
    dsimp only [r]; rw [div_le_iff₀ hρ_pos]; exact hρ'_mem.2
  have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hr_lo
  have hr_half : r ≤ 1 / 2 := by linarith [hr_hi.trans hη₀_le400]
  have hr_le1 : r ≤ 1 := by linarith
  have hSdR : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hSd
  have h100r : 100 * (S.card : ℝ) * r ≤ 1 := by
    have h1 : r * (400 * ((d : ℝ) + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (hr_hi.trans (min_le_left _ _))
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  have h200r : 200 * (S.card : ℝ) * r ≤ c₁ / 2 := by
    have h1 : r * (800 * ((d : ℝ) + 1)) ≤ c₁ :=
      (le_div_iff₀ (by positivity)).mp (hr_hi.trans (min_le_right _ _))
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  let g : ZMod P → ℂ := fun z => f (z + (h - y)) * eR (φ (z - y))
  have hg_b : ∀ z, ‖g z‖ ≤ 1 := fun z => by
    dsimp only [g]; rw [norm_mul, norm_eR, mul_one]; exact hf _
  have hcorr1' : c₁ ≤ ‖(P : ℂ)⁻¹ * ∑ z ∈ BohrSet S ρ, g z‖ := hcorr1
  have hdiff := bohr_sharp_to_smooth_diff_le S hreg hr_pos hr_half h100r g hg_b
  have hsmooth_ge : c₁ / 2 ≤ ‖(P : ℂ)⁻¹ * ∑ z : ZMod P, (bohrCutoff S ρ r z : ℂ) * g z‖ := by
    have htri := norm_sub_norm_le
      ((P : ℂ)⁻¹ * ∑ z ∈ BohrSet S ρ, g z)
      ((P : ℂ)⁻¹ * ∑ z : ZMod P, (bohrCutoff S ρ r z : ℂ) * g z)
    linarith [hcorr1', hdiff, h200r, htri]
  dsimp only [r] at hsmooth_ge
  rw [bohrCutoff_sum_eq_double_sum S hρ_pos g] at hsmooth_ge
  let inner : ZMod P → ℂ := fun v => (P : ℂ)⁻¹ * ∑ u ∈ BohrSet S ρ', g (u + v)
  have hBρ_ne : (BohrSet S ρ).Nonempty := ⟨0, zero_mem_bohrSet S hρ_pos.le⟩
  obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image (BohrSet S ρ) (fun v => ‖inner v‖) hBρ_ne
  have hB'_pos : (0 : ℝ) < ((BohrSet S ρ').card : ℝ) :=
    Nat.cast_pos.mpr (bohrSet_card_pos S hρ'_pos.le)
  have hratio : ((BohrSet S ρ).card : ℝ) / ((BohrSet S ρ').card : ℝ) ≤ (6 / η₀) ^ d := by
    have hsc := bohrSet_card_scale_inv S hρ_pos hr_pos hr_le1
    rw [show ρ * r = ρ' by dsimp only [r]; exact mul_div_cancel₀ ρ' hρ_pos.ne'] at hsc
    have h3r : 3 / r ≤ 6 / η₀ := by
      rw [div_le_div_iff₀ hr_pos hη₀]; linarith [hr_lo]
    have h6_ge1 : (1 : ℝ) ≤ 6 / η₀ := (one_le_div hη₀).mpr (by linarith)
    have hpow : (3 / r) ^ S.card ≤ (6 / η₀) ^ d :=
      (pow_le_pow_left₀ (by positivity) h3r S.card).trans (pow_le_pow_right₀ h6_ge1 hSd)
    rw [div_le_iff₀ hB'_pos]
    exact hsc.trans (mul_le_mul_of_nonneg_right hpow hB'_pos.le)
  have hv_ge : c ≤ ‖inner v‖ := by
    change c₁ / 2 ≤ ‖((BohrSet S ρ').card : ℂ)⁻¹ * ∑ w ∈ BohrSet S ρ, inner w‖ at hsmooth_ge
    rw [norm_mul, norm_inv, Complex.norm_natCast] at hsmooth_ge
    have hsum_le : ‖∑ w ∈ BohrSet S ρ, inner w‖ ≤ ((BohrSet S ρ).card : ℝ) * ‖inner v‖ := by
      calc ‖∑ w ∈ BohrSet S ρ, inner w‖
          ≤ ∑ w ∈ BohrSet S ρ, ‖inner w‖ := norm_sum_le (BohrSet S ρ) inner
        _ ≤ ∑ _w ∈ BohrSet S ρ, ‖inner v‖ := Finset.sum_le_sum fun w hw => hvmax w hw
        _ = ((BohrSet S ρ).card : ℝ) * ‖inner v‖ := by rw [Finset.sum_const, nsmul_eq_mul]
    have havg : c₁ / 2 ≤ (((BohrSet S ρ).card : ℝ) / ((BohrSet S ρ').card : ℝ)) * ‖inner v‖ := by
      calc c₁ / 2
          ≤ ((BohrSet S ρ').card : ℝ)⁻¹ * ‖∑ w ∈ BohrSet S ρ, inner w‖ := hsmooth_ge
        _ ≤ ((BohrSet S ρ').card : ℝ)⁻¹ * (((BohrSet S ρ).card : ℝ) * ‖inner v‖) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hB'_pos.le)
        _ = (((BohrSet S ρ).card : ℝ) / ((BohrSet S ρ').card : ℝ)) * ‖inner v‖ := by
            rw [div_eq_inv_mul]; ring
    have hbound : c₁ / 2 ≤ (6 / η₀) ^ d * ‖inner v‖ :=
      havg.trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
    dsimp only [c]
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact hbound
  have hs_mem : v - y ∈ BohrSet S (ρ + ρ * κ) := sub_mem_bohrSet hv hy
  have hδ_le : 64 * ρ' + (ρ + ρ * κ) ≤ 64 * ρ := by
    have h1 : ρ' ≤ (1 / 400 : ℝ) * ρ := hρ'_mem.2.trans (mul_le_mul_of_nonneg_right hη₀_le400 hρ_pos.le)
    have h2 : ρ * κ ≤ ρ * (1 / 200) := mul_le_mul_of_nonneg_left hκ_le hρ_pos.le
    linarith
  have hφ' : IsLocQuad S ρ' (fun u => φ (u + (v - y))) :=
    isLocQuad_translate S hδ_le hφ hs_mem
  refine ⟨S, ρ', fun u => φ (u + (v - y)), v + (h - y), hSd, hρ'_lo, hρ'_hi, hreg', hφ', ?_⟩
  dsimp only
  have hinner_eq : inner v =
      (P : ℂ)⁻¹ * ∑ u ∈ BohrSet S ρ', f (u + (v + (h - y))) * eR (φ (u + (v - y))) :=
    congrArg ((P : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun u _ => by
      dsimp only [g]
      rw [show u + v + (h - y) = u + (v + (h - y)) by ring,
        show u + v - y = u + (v - y) by ring])
  rw [← hinner_eq]
  exact hv_ge

/-- Bridge 3: U3 Gowers smallness of the rough model from `GrhRoughModelU3.lambdaQ_U3_gowers_small`. -/
theorem lambdaQU3Small_proved : LambdaQU3SmallProp :=
  lambdaQ_U3_gowers_small

/-- Bridge 4: Logarithmically averaged two-point Chowla from `Tao2016LogAveragedTwoPointChowla`. -/
theorem twoPointChowla_proved : TwoPointChowlaStmt :=
  Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla

/-- Master reduction: orthogonality of `Λ - Λ_Q` to regular Bohr-localized locally quadratic
phases implies exact `1 / 8` logarithmic equidistribution of all eight three-point Liouville
sign patterns. -/
theorem three_point_sign_patterns_of_orthog
    (hOrthog : LambdaSubLambdaQOrthogProp) :
    ThreePointSignPatternsStmt :=
  three_point_sign_patterns_of_logAvg3
    twoPointChowla_proved
    (logAvg3_small_of_comparison
      (comparison3_of_inputs_sharp
        gtNuLinearForms4_proved
        u3InverseBohrSharp_proved
        lambdaQU3Small_proved
        hOrthog)
      dyadicPrimeSupply_proved)

end

end MrtTt2018
