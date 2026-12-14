import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchPrimeScale
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchClose
import Conjectures.Goldbach.KcOmegaNestedSieveBound.InputProgressions

namespace KcNestedSieve

open Finset Filter CaiChenMertens
open scoped BigOperators Topology Classical

noncomputable section

def switchedMassCoeff : ℝ := 13 / (3993 * theta)

lemma switch_defect_small (b : ℤ) :
    ∀ᶠ X : ℕ in atTop,
      9 * ((((X : ℝ) ^ wideLow - 1)⁻¹) * (pan_V_full (pan_z (switchN X)))⁻¹) ≤
        (1 / 40) * singular b / Real.log (switchN X : ℝ) := by
  let c := 8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) pan_C2_pos) (Real.exp_pos _)
  have hS := singular_pos b
  have hV : ∀ᶠ X : ℕ in atTop, c / 2 ≤ pan_V_full (pan_z (switchN X)) * Real.log (switchN X : ℝ) :=
    ((pan_V_full_z_mul_logN_tendsto.comp tendsto_switchN).eventually
      (lt_mem_nhds (show c / 2 < c by linarith))).mono fun _ h => h.le
  have hz := (tendsto_rpow_atTop wideLow_pos).comp tendsto_natCast_atTop_atTop
  have hsmall := (log_power_over_power_tendsto 2 wideLow_pos).const_mul (144 / c)
  filter_upwards [hV, hz.eventually_ge_atTop 2, switch_log_comparison,
    hsmall.eventually (gt_mem_nhds (show (144 / c) * 0 < (1 / 40) * singular b by
      rw [mul_zero]
      exact mul_pos (by norm_num) hS))]
    with X hV hZ hlog hsmall
  let Z := (X : ℝ) ^ wideLow
  let L := Real.log (switchN X : ℝ)
  let V := pan_V_full (pan_z (switchN X))
  change 2 ≤ Z at hZ
  change c / 2 ≤ V * L at hV
  have hLp : 0 < L := by unfold L; linarith only [hlog.1, hlog.2.1]
  have hVp : 0 < V := pan_V_full_pos _
  have hZp : 0 < Z := by linarith
  have hZ' : 0 < Z - 1 := by linarith
  have hVI : V⁻¹ ≤ 2 * L / c := by
    rw [← one_div, div_le_div_iff₀ hVp hc]
    rw [one_mul]
    linarith only [hV]
  have hZI : (Z - 1)⁻¹ ≤ 2 / Z := by
    rw [← one_div, div_le_div_iff₀ hZ' hZp]
    linarith only [hZ]
  apply (le_div_iff₀ hLp).mpr
  calc
    _ ≤ (9 * ((2 / Z) * (2 * L / c))) * L := by gcongr
    _ = (36 / c) * (L ^ 2 / Z) := by ring
    _ ≤ (144 / c) * (Real.log (X : ℝ) ^ 2 / Z) := by
      have hL₀ := pow_le_pow_left₀ hLp.le hlog.2.2 2
      rw [mul_pow] at hL₀
      have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL₀ hZp.le)
        (show 0 ≤ 36 / c by positivity)
      exact h.trans_eq (by ring)
    _ ≤ _ := hsmall.le

private lemma switch_remainders {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B) :
    ∀ᶠ X : ℕ in atTop,
      ((switchBoxes X).card : ℝ) * (C * (switchN X : ℝ) *
        Real.log (switchN X : ℝ) ^ (-(40 : ℝ))) + (X : ℝ) * switchWidth X ≤
          B * ((X : ℝ) / Real.log (X : ℝ) ^ 2) := by
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [switch_box_scale, switch_log_comparison,
    ht.eventually_ge_atTop ((120 * C + 1) / B)] with X hbox hlog hbudget
  let L := Real.log (switchN X : ℝ)
  let l := Real.log (X : ℝ)
  have hl : 1 ≤ l := hlog.1
  have hL : 1 ≤ L := hl.trans hlog.2.1
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlp : 0 < l := zero_lt_one.trans_le hl
  have hN : (switchN X : ℝ) = 20 * (X : ℝ) := by push_cast; rfl
  have hpow : 1 ≤ L ^ (21 : ℕ) := one_le_pow₀ hL
  have hscale : (4 * L ^ (21 : ℕ) + 2) / L ^ (40 : ℕ) ≤ 6 / l ^ (19 : ℕ) := by
    calc
      _ ≤ (6 * L ^ (21 : ℕ)) / L ^ (40 : ℕ) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 6 / L ^ (19 : ℕ) := by rw [show (40 : ℕ) = 21 + 19 by norm_num, pow_add]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (pow_pos hlp _)
        (pow_le_pow_left₀ hlp.le hlog.2.1 _)
  have hW : switchWidth X ≤ 1 / l ^ (19 : ℕ) := by
    change L ^ (-(20 : ℝ)) ≤ _
    rw [Real.rpow_neg hLp.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hlp _)
      ((pow_le_pow_left₀ hlp.le hlog.2.1 _).trans (pow_le_pow_right₀ hL (by omega)))
  have hC' : 0 ≤ C * (20 * (X : ℝ)) := by positivity
  calc
    _ ≤ (C * (20 * (X : ℝ))) * ((4 * L ^ (21 : ℕ) + 2) / L ^ (40 : ℕ)) +
      (X : ℝ) * (1 / l ^ (19 : ℕ)) := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))
      change _ * (C * (switchN X : ℝ) * L ^ (-(40 : ℝ))) ≤ _
      rw [hN, Real.rpow_neg hLp.le, show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      have hcard : ((switchBoxes X).card : ℝ) ≤ 4 * L ^ (21 : ℕ) + 2 := hbox.2.2
      have hR : 0 ≤ C * (20 * (X : ℝ)) * (L ^ (40 : ℕ))⁻¹ :=
        mul_nonneg hC' (inv_nonneg.mpr (pow_nonneg hLp.le _))
      exact (mul_le_mul_of_nonneg_right hcard hR).trans_eq (by ring)
    _ ≤ (C * (20 * (X : ℝ))) * (6 / l ^ (19 : ℕ)) + (X : ℝ) * (1 / l ^ (19 : ℕ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hscale hC') le_rfl
    _ = ((120 * C + 1) / l ^ (17 : ℕ)) * ((X : ℝ) / l ^ 2) := by
      rw [show l ^ (19 : ℕ) = l ^ (17 : ℕ) * l ^ (2 : ℕ) from pow_add l 17 2]
      field_simp [hlp.ne']
      <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (div_le_iff₀ (pow_pos hlp _)).mpr
      have hb : 120 * C + 1 ≤ l * B := (div_le_iff₀ hB).mp hbudget
      rw [mul_comm B]
      exact hb.trans (mul_le_mul_of_nonneg_right
        (show l ≤ l ^ (17 : ℕ) from le_self_pow₀ hl (by decide)) hB.le)

theorem switched_prime_count_bound (b : ℤ) (hb : b ≠ 0) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, valid b d →
      switchScore X (fun n => (shiftedInput b d n).Prime) ≤
        (21 / 5) * switchedMassCoeff * singular b * rho d * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  obtain ⟨C, hC, hUpper⟩ := rectangle_prime_upper
  let B := (1 / 20 : ℝ) * singular b * switchedMassCoeff
  have hS := singular_pos b
  have hM : 0 < switchedMassCoeff := by norm_num [switchedMassCoeff, theta]
  have hB : 0 < B := by unfold B; positivity
  have hz := (tendsto_rpow_atTop wideLow_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_switchN.eventually hUpper, switch_box_scale, switch_log_comparison,
    switch_defect_small b, switch_remainders hC.le hB, box_mass_bound, switching_prime_scale b,
    wideBand_eventually_contains, wide_band_reciprocal, hz.eventually_ge_atTop 2] with
      X hUpper hBox hlog hDef hRem hMass hScale hWide hRec hZ
  intro d hd
  let L := Real.log (X : ℝ)
  let ℓ := Real.log (switchN X : ℝ)
  let Z := (X : ℝ) ^ wideLow
  let z := pan_z (switchN X)
  let Q := switchBoxes X
  let P (n : ℕ) : Prop := (shiftedInput b d n).Prime
  let G := ((41 / 10 : ℝ) + 1 / 40) * singular b * rho d
  change 2 ≤ Z at hZ
  have hL : 0 < L := by unfold L; linarith only [hlog.1]
  have hℓ : 0 < ℓ := hL.trans_le hlog.2.1
  have hρ := rho_one_le d
  have hρ₀ := rho_nonneg d
  have hG : 0 ≤ G := by unfold G; positivity
  have hW (j : ℕ) (hj : j ∈ Q) :
      ∑ a ∈ switchPairs X j, @ite ℝ (P (a.1 * a.2)) (Classical.propDecidable _) 1 0 ≤
        boxMass X j * (G / L) + C * (switchN X : ℝ) * ℓ ^ (-(40 : ℝ)) := by
    have hbox := (hBox.2.1 j hj).1
    have hout := hUpper b d (switchM X j) (switchL X j) (switchU X j) 9 hd.1 Z
      (by linarith : 1 < Z) (switchAlphaBox X j) hb hd.2.1 hbox
      (fun m hm => switchAlpha_zero hm) (switchAlpha_nonneg _ _ _) (switchAlpha_abs_le _ _ _)
      (by
        intro n hn hPos
        obtain ⟨a, ha, rfl⟩ := rectangle_support X j n hn hPos
        exact ⟨(hScale j hj a ha).2.1, (hScale j hj a ha).2.2.1⟩)
    have hEq : (∑ a ∈ switchPairs X j, @ite ℝ (P (a.1 * a.2)) (Classical.propDecidable _) 1 0) =
        rectangle_prime_mass b d z (switchM X j) (switchL X j) (switchU X j) (switchAlphaBox X j) := by
      let F (n : ℕ) := if (z : ℤ) ≤ b + (d : ℤ) * (n : ℤ) ∧ P n then (1 : ℝ) else 0
      calc
        _ = ∑ a ∈ switchPairs X j, F (a.1 * a.2) := by
          refine sum_congr rfl fun a ha => ?_
          have h : (z : ℤ) ≤ b + (d : ℤ) * ((a.1 * a.2 : ℕ) : ℤ) :=
            (hScale j hj a ha).2.2.2 d hd.1
          unfold F
          by_cases hp : P (a.1 * a.2)
          · rw [if_pos hp, if_pos ⟨h, hp⟩]
          · rw [if_neg hp, if_neg (fun h' => hp h'.2)]
        _ = _ := by
          rw [← switch_rectangle_sum]
          unfold rectangle_prime_mass
          rw [sum_filter]
          refine sum_congr rfl fun n _ => ?_
          unfold F P shiftedInput
          split_ifs <;> ring
    rw [hEq]
    refine hout.trans (add_le_add ?_ le_rfl)
    have hT : 0 ≤ (1 / 40 : ℝ) * singular b / ℓ :=
      div_nonneg (mul_nonneg (by norm_num) hS.le) hℓ.le
    have hE : 9 * ((Z - 1)⁻¹ * (pan_V_full z)⁻¹) ≤ (1 / 40 * singular b / ℓ) * rho d :=
      hDef.trans (le_mul_of_one_le_right hT hρ)
    have hVS : (41 / 10 : ℝ) * singular b * rho d / ℓ +
        9 * ((Z - 1)⁻¹ * (pan_V_full z)⁻¹) ≤ G / L := by
      calc
        _ ≤ (41 / 10 : ℝ) * singular b * rho d / ℓ + (1 / 40 * singular b / ℓ) * rho d := by
          exact add_le_add le_rfl hE
        _ = G / ℓ := by unfold G; ring
        _ ≤ _ := div_le_div_of_nonneg_left hG hL hlog.2.1
    exact mul_le_mul_of_nonneg_left hVS (by
      change 0 ≤ boxMass X j
      rw [boxMass_eq_card]
      positivity)
  have hRec' : (∑ p ∈ band (X : ℝ), 1 / (p : ℝ)) ≤ 1 := by
    have hsub : band (X : ℝ) ⊆ wideBand X := by
      intro p hp
      obtain ⟨hpr, hlo, hhi⟩ := mem_band_prime hp
      refine mem_primeBin_iff.mpr ⟨hpr, hWide.1.le.trans (le_trans ?_ hlo),
        hhi.trans ((by have := Real.rpow_nonneg (Nat.cast_nonneg X) (theta * (4/11))
                       rw [zUpper_eq (Nat.cast_nonneg X)]
                       linarith : zUpper (X : ℝ) ≤ 2 * zUpper (X : ℝ)).trans_lt hWide.2)⟩
      have h : 0 ≤ zLower (X : ℝ) := by unfold zLower sieveLevel; positivity
      linarith
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (hRec.trans (by norm_num))
  have hwidth := fun j hj => (hBox.2.1 j hj).1.width
  have hcount := (switchScore_le_boxes X P hBox.1 hwidth).trans (add_le_add
    (sum_le_sum hW) (switch_close_bound X P hRec'))
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at hcount
  have hmass' := mul_le_mul_of_nonneg_right hMass (div_nonneg hG hL.le)
  have hBound : switchScore X P ≤
      (switchedMassCoeff * (X : ℝ) / L) * (G / L) + B * ((X : ℝ) / L ^ 2) := by
    calc
      _ ≤ _ := hcount
      _ = (∑ j ∈ Q, boxMass X j) * (G / L) +
          ((Q.card : ℝ) * (C * (switchN X : ℝ) * ℓ ^ (-(40 : ℝ))) +
             (X : ℝ) * switchWidth X) := add_assoc ..
      _ ≤ _ := add_le_add hmass' hRem
  have hcal : (switchedMassCoeff * (X : ℝ) / L) * (G / L) +
      B * ((X : ℝ) / L ^ 2) ≤
      (21 / 5) * switchedMassCoeff * singular b * rho d * (X : ℝ) / L ^ 2 := by
    let H := switchedMassCoeff * singular b
    have hH : 0 ≤ H := mul_nonneg hM.le hS.le
    have hX : 0 ≤ (X : ℝ) / L ^ 2 := by positivity
    calc
      _ = (((41 / 10 : ℝ) + 1 / 40) * (H * rho d) + (1 / 20) * H) * ((X : ℝ) / L ^ 2) := by
        unfold G B H
        rw [pow_two]
        ring
      _ ≤ (((41 / 10 : ℝ) + 1 / 40) * (H * rho d) + (1 / 20) * (H * rho d)) * ((X : ℝ) / L ^ 2) :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right hH hρ) (by norm_num))) hX
      _ ≤ ((21 / 5 : ℝ) * (H * rho d)) * ((X : ℝ) / L ^ 2) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
          (mul_nonneg hH hρ₀)) hX
      _ = _ := by unfold H; ring
  exact hBound.trans hcal

end
end KcNestedSieve
