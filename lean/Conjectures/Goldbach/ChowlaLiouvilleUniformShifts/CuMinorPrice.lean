import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuMinorGrid

-- Adapted from Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation,
-- ChowlaMinor, public revision 7753c16cdc34464a4a1f5045e19d1ca793d57175.
-- The analytic size X is kept separate from the nonzero shift h.

open Finset Complex ChowlaMinor
open scoped BigOperators Classical

namespace CU.MinorGrid

noncomputable section

private lemma qnf_eps (l : GoldbachMod8bComp.Mod8bDynCfg) (G : GoldbachMod8bComp.Mod8bGrid) (ε x_ag δ0 : ℝ)
    {pMax : ℕ} {C_rem C_br E0 A_pos sup_f lamMin : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hL2 : 2 ≤ l.L) (hE0 : 0 ≤ E0) (hApos : 0 ≤ A_pos) (_hsup_nn : 0 ≤ sup_f)
    (hCrem : 0 < C_rem) (hCbr : 0 < C_br) (hδ : 0 < δ0) (hLA1 : 1 ≤ l.L ^ l.A0)
    (hY1 : 1 ≤ l.Y) (hD1 : 1 ≤ l.D) (hVlo : ∀ i : Fin l.k, (1 / 8 : ℝ) ≤ l.P.V i)
    (hG : G = gridOf x_ag δ0) (hx16 : 16 ≤ x_ag)
    (hL_exp : l.L ≤ Real.exp (l.L ^ (ε / 32)))
    (hJ1 : (l.J_aux + 1 : ℝ) ≤ 2 * l.L ^ (ε / 32))
    (hR_le : (l.R : ℝ) ≤ l.L ^ (1 / 2 - ε / 16))
    (hDY_le : l.D * l.Y ≤ Real.exp (7 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)))
    (hq1c_le : ((GoldbachMod8bComp.q1c l : ℕ) : ℝ) ≤ Real.exp (9 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)))
    (hpMax_le : (pMax : ℝ) ≤ Real.exp (2 * l.L ^ (1 / 2 - ε / 8)))
    (hPcard_le : ((∏ i : Fin l.k, (l.P.pool i).card : ℕ) : ℝ) ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)))
    (hsup2_LA3 : 2 * sup_f ^ 2 * (1 + 88 * l.L ^ l.A0 * (l.L ^ l.A0) ^ 2) ≤ Real.exp (l.L ^ (1 - ε / 8)))
    (hsub_env : (100 * (l.k : ℝ) + 40 * (E0 + 4) + 20 * (max l.A0 0 + 2) + 400) * l.L ^ (1 - 5 * ε / 32) ≤ l.L ^ (1 - ε / 8))
    (hconst_env : ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * (1 + l.L ^ A_pos) * l.L ≤ Real.exp (l.L ^ (1 - ε / 8)))
    (hBad_le : 270 * (2 * (((l.J_aux + 1) ^ l.k : ℕ) : ℝ) * (⌊l.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * l.Y ^ (-(7 / 10 : ℝ)) +
        (2 ^ l.k : ℝ) * 200 * (((l.J_aux + 1) ^ l.k : ℕ) : ℝ) ^ 2 * Real.exp (-(5 / 28 : ℝ) * lamMin)) ≤
        (1 / 8 : ℝ) * l.L ^ (-A_pos - 1) / (2 * sup_f ^ 2 * (1 + 88 * l.L ^ l.A0 * (l.L ^ l.A0) ^ 2) + 1))
    (hxag_beat : Real.exp (20 * l.L ^ (1 - ε / 8)) ≤ x_ag ^ (δ0 / 1000)) :
    let c := δ0 / 100; let h1 := x_ag ^ (-(c / 5)); let h3 := x_ag ^ (-(c / 10))
    let Dmax : ℕ := ⌊8 * l.D * l.Y⌋₊ + 1; let Lmax : ℕ := ⌊l.Y ^ (1 / 5 : ℝ)⌋₊
    let Pcard : ℕ := ∏ i : Fin l.k, (l.P.pool i).card
    let BndMax : ℕ := 4 * ((l.J_aux + 1) ^ l.k * Lmax * (⌈((Lmax * Dmax : ℕ) : ℝ)⌉₊ + 2) +
        2 ^ l.k * ((l.J_aux + 1) ^ l.k * Pcard) ^ 2 * Pcard * (⌈((Dmax * pMax ^ l.k : ℕ) : ℝ)⌉₊ + 2))
    let BadMeas : ℝ := 2 * (((l.J_aux + 1) ^ l.k : ℕ) : ℝ) * (Lmax : ℝ) * l.Y ^ (-(7 / 10 : ℝ)) +
        (2 ^ l.k : ℝ) * 200 * (((l.J_aux + 1) ^ l.k : ℕ) : ℝ) ^ 2 * Real.exp (-(5 / 28 : ℝ) * lamMin)
    let Smax_rem : ℝ := 2 * l.D * (4 * l.Y) ^ 2
    let W1max : ℕ := 16 + ⌊10 * l.D * l.Y⌋₊ + 1
    let Wbd : ℕ := GoldbachMod8bComp.q1c l
    let dMax : ℕ := pMax ^ (l.k * l.J_aux)
    let BndG : ℕ := 4 * ((l.J_aux + 1) ^ l.k * Lmax * (⌈((Lmax * dMax : ℕ) : ℝ) * 4096⌉₊ + 2) +
        2 ^ l.k * ((l.J_aux + 1) ^ l.k * Pcard) ^ 2 * Pcard * (⌈((dMax * pMax ^ l.k : ℕ) : ℝ) * 4096⌉₊ + 2))
    let Smax_br : ℝ := (pMax : ℝ) ^ ((2 * l.R + 1) * l.k * (l.J_aux + 1))
    let Wtot : ℝ := ((((2 * Wbd + 1 : ℕ) : ℝ) ^ 2 * (Pcard : ℝ) ^ (l.J_aux + 1)) ^ (2 * l.R + 1)) *
        (l.κ_J * (1 / l.V_tot) ^ (2 * l.R)) * ((1 + 8 * (l.L ^ l.A0) ^ 3) ^ (2 * l.R))
    10 * l.D * l.Y / (G.N3 : ℝ) ≤ 1 / 16 ∧
    (Wbd : ℝ) / (G.N3 : ℝ) ≤ 1 / 64 ∧
    2 * sup_f ^ 2 * (1 + 88 * l.L ^ l.A0 * (l.L ^ l.A0) ^ 2) *
      (270 * BadMeas + 810 * ((BndMax : ℝ) / (G.N3 : ℝ)) +
        8 * C_rem * l.κ_J * (1 / l.V_tot) * (Pcard : ℝ) ^ (l.J_aux + 2) * ((2 * W1max + 1 : ℕ) : ℝ) *
          ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * Smax_rem ^ 3 * (Smax_rem ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10)))) ≤
      (1 / 4 : ℝ) * l.L ^ (-A_pos - 1) ∧
    Wtot * (30 * ((2 * l.R + 1 : ℝ) * (11000 * (Wbd : ℝ) * (1 / (G.N1 : ℝ) + 1 / (G.N2 : ℝ) + 1 / (G.N3 : ℝ)) +
          (BndG : ℝ) / (G.N3 : ℝ))) +
        8 * C_br * ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * Smax_br ^ 3 * (Smax_br ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10)))) ≤
      1 * l.L ^ (-(2 * (l.R : ℝ)) * (E0 + 4)) := by
  intro c h1 h3 Dmax Lmax Pcard BndMax BadMeas Smax_rem W1max Wbd dMax BndG Smax_br Wtot
  have v := qmk_eps l G ε x_ag δ0 (pMax := pMax) (C_rem := C_rem) (C_br := C_br) (E0 := E0) (A_pos := A_pos)
    hε0 hε1 hL2 hE0 hApos hCrem hCbr hδ hLA1 hY1 hD1 hVlo hG hx16
    hL_exp hJ1 hR_le hDY_le hq1c_le hpMax_le hPcard_le hsub_env hconst_env hxag_beat
  have ug := gridOf_props hx16 hδ; rw [← hG] at ug
  rcases ug with ⟨_, _, _, _, hsumN, hNprod_h, hNprod_x⟩
  have hLpos : 0 < l.L := by linarith only [hL2]
  set E : ℝ := Real.exp (l.L ^ (1 - ε / 8))
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEpos : 0 < E := Real.exp_pos _
  have hrem : 2 * sup_f ^ 2 * (1 + 88 * l.L ^ l.A0 * (l.L ^ l.A0) ^ 2) *
      (270 * BadMeas + 810 * ((BndMax : ℝ) / (G.N3 : ℝ)) +
        8 * C_rem * l.κ_J * (1 / l.V_tot) * (Pcard : ℝ) ^ (l.J_aux + 2) * ((2 * W1max + 1 : ℕ) : ℝ) *
          ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * Smax_rem ^ 3 * (Smax_rem ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10)))) ≤
      (1 / 4 : ℝ) * l.L ^ (-A_pos - 1) := by
    set Pref := 2 * sup_f ^ 2 * (1 + 88 * l.L ^ l.A0 * (l.L ^ l.A0) ^ 2)
    have hPref_nn : 0 ≤ Pref := by positivity
    have hy : Pref * (270 * BadMeas) ≤ (1 / 8 : ℝ) * l.L ^ (-A_pos - 1) :=
      calc Pref * (270 * BadMeas) ≤ (Pref + 1) * ((1 / 8 : ℝ) * l.L ^ (-A_pos - 1) / (Pref + 1)) :=
            mul_le_mul (by linarith only) hBad_le (by positivity) (by linarith only [hPref_nn])
        _ = (1 / 8 : ℝ) * l.L ^ (-A_pos - 1) := by field_simp [(by linarith only [hPref_nn] : Pref + 1 ≠ 0)]
    have hz : 810 * ((BndMax : ℝ) / (G.N3 : ℝ)) ≤ 81000 * (E ^ 12)⁻¹ := by
      rw [div_eq_mul_inv, ← one_div]
      calc 810 * ((BndMax : ℝ) * (1 / (G.N3 : ℝ))) ≤ 810 * ((100 * E ^ 8) * (E ^ 20)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul v.hBndMax_E v.h1_N3_le (by positivity) (by positivity)) (by norm_num)
        _ = 81000 * (E ^ 12)⁻¹ := by field_simp [hEpos.ne']; ring
    have he : ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * (Smax_rem ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10))) ≤ 160000 * E ^ 4 * (E ^ 20)⁻¹ := by
      rw [mul_add]
      have hA : ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * (Smax_rem ^ 2 * x_ag ^ (-c)) ≤ 153 * 1024 * E ^ 4 * (E ^ 20)⁻¹ := by
        have k1 : Smax_rem ^ 2 ≤ 1024 * E ^ 4 := (pow_le_pow_left₀ (by positivity) v.hSrem_E 2).trans_eq (by ring)
        calc _ ≤ (153 * x_ag ^ (c / 2)) * (1024 * E ^ 4 * x_ag ^ (-c)) :=
              mul_le_mul hNprod_x (mul_le_mul_of_nonneg_right k1 (by positivity)) (by positivity) (by positivity)
          _ = 153 * 1024 * E ^ 4 * (x_ag ^ (c / 2) * x_ag ^ (-c)) := by ring
          _ ≤ 153 * 1024 * E ^ 4 * (E ^ 20)⁻¹ := mul_le_mul_of_nonneg_left v.hx_inv_half (by positivity)
      have hB : ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * (h1 ^ 2 * h3 * x_ag ^ (-(c / 10))) ≤ 153 * E ^ 4 * (E ^ 20)⁻¹ := by
        have hE4 : 1 ≤ E ^ 4 := one_le_pow₀ hE1
        calc _ = (((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * (h1 ^ 2 * h3)) * x_ag ^ (-(c / 10)) := by ring
          _ ≤ 153 * (E ^ 20)⁻¹ := mul_le_mul hNprod_h v.hx_inv10 (by positivity) (by norm_num)
          _ ≤ 153 * E ^ 4 * (E ^ 20)⁻¹ := by nlinarith only [hE4, inv_nonneg.mpr (pow_nonneg hEpos.le 20)]
      have hnn : 0 ≤ E ^ 4 * (E ^ 20)⁻¹ := by positivity
      linarith only [hA, hB, hnn]
    have hj0 : 8 * C_rem * l.κ_J * (1 / l.V_tot) * (Pcard : ℝ) ^ (l.J_aux + 2) * ((2 * W1max + 1 : ℕ) : ℝ) *
        ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * Smax_rem ^ 3 * (Smax_rem ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10))) ≤
        3 * ((10 : ℝ) ^ (12 : ℕ)) * C_rem * (E ^ 6)⁻¹ := by
      have hS3 : Smax_rem ^ 3 ≤ 32768 * E ^ 6 := (pow_le_pow_left₀ (by positivity) v.hSrem_E 3).trans_eq (by ring)
      calc _ = (8 * C_rem * l.κ_J * (1 / l.V_tot) * (Pcard : ℝ) ^ (l.J_aux + 2) * ((2 * W1max + 1 : ℕ) : ℝ) * Smax_rem ^ 3) *
              (((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * (Smax_rem ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10)))) := by ring
        _ ≤ (8 * C_rem * E * E * E * (55 * E) * (32768 * E ^ 6)) * (160000 * E ^ 4 * (E ^ 20)⁻¹) :=
            mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left v.hκ_E (by positivity))
              v.hVinv_E (by have := l.V_tot_pos; positivity) (by positivity)) v.hPcard_J2 (by positivity) (by positivity))
              v.hW1_E (Nat.cast_nonneg _) (by positivity)) hS3 (by positivity) (by positivity)) he (by positivity) (by positivity)
        _ = (8 * 55 * 32768 * 160000 : ℝ) * C_rem * (E ^ 6)⁻¹ := by field_simp [hEpos.ne']
        _ ≤ 3 * ((10 : ℝ) ^ (12 : ℕ)) * C_rem * (E ^ 6)⁻¹ := by
            have : 0 ≤ C_rem * (E ^ 6)⁻¹ := by positivity
            nlinarith only [this]
    have hinv12 : (E ^ 12)⁻¹ ≤ (E ^ 6)⁻¹ := inv_anti₀ (pow_pos hEpos 6) (pow_le_pow_right₀ hE1 (by norm_num))
    have hl : Pref * (810 * ((BndMax : ℝ) / (G.N3 : ℝ)) +
        8 * C_rem * l.κ_J * (1 / l.V_tot) * (Pcard : ℝ) ^ (l.J_aux + 2) * ((2 * W1max + 1 : ℕ) : ℝ) *
          ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * Smax_rem ^ 3 * (Smax_rem ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10)))) ≤
        (1 / 8 : ℝ) * l.L ^ (-A_pos - 1) := by
      have hp : 810 * ((BndMax : ℝ) / (G.N3 : ℝ)) +
          8 * C_rem * l.κ_J * (1 / l.V_tot) * (Pcard : ℝ) ^ (l.J_aux + 2) * ((2 * W1max + 1 : ℕ) : ℝ) *
            ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * Smax_rem ^ 3 * (Smax_rem ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10))) ≤
          3 * ((10 : ℝ) ^ (12 : ℕ)) * (1 + C_rem) * (E ^ 6)⁻¹ := by
        have : 0 ≤ (E ^ 6)⁻¹ := by positivity
        nlinarith only [hz, hj0, hinv12, this]
      have hw : l.L ^ (A_pos + 1) ≤ (1 + l.L ^ A_pos) * l.L := by rw [Real.rpow_add hLpos, Real.rpow_one]; nlinarith only [hLpos]
      have h9 : 24 * ((10 : ℝ) ^ (12 : ℕ)) * (1 + C_rem) * l.L ^ (A_pos + 1) ≤ E ^ 5 := by
        have hj : 0 ≤ l.L ^ A_pos := Real.rpow_nonneg hLpos.le A_pos
        have ja : 24 * ((10 : ℝ) ^ (12 : ℕ)) * (1 + C_rem) * l.L ^ (A_pos + 1) ≤
            24 * (((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * (1 + l.L ^ A_pos) * l.L) := by
          have v1 : (1 + C_rem) * l.L ^ (A_pos + 1) ≤ (1 + C_rem + C_br) * ((1 + l.L ^ A_pos) * l.L) :=
            mul_le_mul (by linarith only [hCbr]) hw (by positivity) (by linarith only [hCrem, hCbr])
          have ho : 0 ≤ (1 + C_rem + C_br) * ((1 + l.L ^ A_pos) * l.L) := by positivity
          nlinarith only [v1, ho]
        have h24 : (24 : ℝ) ≤ E ^ 4 := by
          have uv : (1 : ℝ) ≤ (1 + C_rem + C_br) * (1 + l.L ^ A_pos) := by nlinarith only [hCrem, hCbr, hj]
          have uf : (24 : ℝ) ≤ E := (by nlinarith only [uv, hL2, show (24 : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ) by norm_num] : (24 : ℝ) ≤ _).trans hconst_env
          exact uf.trans (le_self_pow₀ hE1 (by norm_num))
        calc _ ≤ 24 * E := ja.trans (mul_le_mul_of_nonneg_left hconst_env (by norm_num))
          _ ≤ E ^ 4 * E := mul_le_mul_of_nonneg_right h24 hEpos.le
          _ = E ^ 5 := by ring
      calc Pref * _ ≤ E * (3 * ((10 : ℝ) ^ (12 : ℕ)) * (1 + C_rem) * (E ^ 6)⁻¹) :=
            mul_le_mul hsup2_LA3 hp (by have := l.κ_J_pos; have := l.V_tot_pos; positivity) hEpos.le
        _ = 3 * ((10 : ℝ) ^ (12 : ℕ)) * (1 + C_rem) / E ^ 5 := by field_simp [hEpos.ne']
        _ ≤ (1 / 8 : ℝ) * l.L ^ (-A_pos - 1) := by
            rw [show -A_pos - 1 = -(A_pos + 1) by ring, Real.rpow_neg hLpos.le, ← div_eq_mul_inv,
              div_le_div_iff₀ (pow_pos hEpos 5) (by positivity)]
            linarith only [h9]
    calc Pref * (270 * BadMeas + 810 * ((BndMax : ℝ) / (G.N3 : ℝ)) + _)
        = Pref * (270 * BadMeas) + Pref * (810 * ((BndMax : ℝ) / (G.N3 : ℝ)) + _) := by ring
      _ ≤ (1 / 8 : ℝ) * l.L ^ (-A_pos - 1) + (1 / 8 : ℝ) * l.L ^ (-A_pos - 1) := add_le_add hy hl
      _ = (1 / 4 : ℝ) * l.L ^ (-A_pos - 1) := by ring
  have hbr : Wtot * (30 * ((2 * l.R + 1 : ℝ) * (11000 * (Wbd : ℝ) * (1 / (G.N1 : ℝ) + 1 / (G.N2 : ℝ) + 1 / (G.N3 : ℝ)) +
        (BndG : ℝ) / (G.N3 : ℝ))) +
      8 * C_br * ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * Smax_br ^ 3 * (Smax_br ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10)))) ≤
      1 * l.L ^ (-(2 * (l.R : ℝ)) * (E0 + 4)) := by
    have hvu : 30 * ((2 * l.R + 1 : ℝ) * (11000 * (Wbd : ℝ) * (1 / (G.N1 : ℝ) + 1 / (G.N2 : ℝ) + 1 / (G.N3 : ℝ)) +
        (BndG : ℝ) / (G.N3 : ℝ))) ≤ 4 * ((10 : ℝ) ^ (7 : ℕ)) * (E ^ 11)⁻¹ := by
      have h2R : (2 * (l.R : ℝ) + 1) ≤ 3 * E := by linarith only [v.hR_E, hE1]
      have hj1 : 11000 * (Wbd : ℝ) * (1 / (G.N1 : ℝ) + 1 / (G.N2 : ℝ) + 1 / (G.N3 : ℝ)) ≤ 33000 * E ^ 8 * (E ^ 20)⁻¹ := by
        have hE8 : E ≤ E ^ 8 := le_self_pow₀ hE1 (by norm_num)
        calc _ ≤ 11000 * E * (3 * (E ^ 20)⁻¹) :=
              mul_le_mul (by linarith only [v.hWbd_E]) (hsumN.trans (mul_le_mul_of_nonneg_left v.hx_inv10 (by norm_num)))
                (by positivity) (by positivity)
          _ = 33000 * E * (E ^ 20)⁻¹ := by ring
          _ ≤ 33000 * E ^ 8 * (E ^ 20)⁻¹ := by nlinarith only [hE8, inv_nonneg.mpr (pow_nonneg hEpos.le 20)]
      have hvc : (BndG : ℝ) / (G.N3 : ℝ) ≤ 400000 * E ^ 8 * (E ^ 20)⁻¹ := by
        rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul v.hBndG_E v.h1_N3_le (by positivity) (by positivity)
      calc _ ≤ 30 * ((3 * E) * (433000 * E ^ 8 * (E ^ 20)⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h2R (by linarith only [hj1, hvc]) (by positivity) (by positivity)) (by norm_num)
        _ = 38970000 * (E ^ 11)⁻¹ := by field_simp [hEpos.ne']; ring
        _ ≤ 4 * ((10 : ℝ) ^ (7 : ℕ)) * (E ^ 11)⁻¹ := by
            have : 0 ≤ (E ^ 11)⁻¹ := by positivity
            nlinarith only [this]
    have hvw : 8 * C_br * ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * Smax_br ^ 3 *
        (Smax_br ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10))) ≤ 3000 * C_br * (E ^ 15)⁻¹ := by
      have hk0 : ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * (Smax_br ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10))) ≤ 306 * E ^ 2 * (E ^ 20)⁻¹ := by
        rw [mul_add]
        have hA : ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * (Smax_br ^ 2 * x_ag ^ (-c)) ≤ 153 * E ^ 2 * (E ^ 20)⁻¹ :=
          calc _ ≤ (153 * x_ag ^ (c / 2)) * (E ^ 2 * x_ag ^ (-c)) :=
                mul_le_mul hNprod_x (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v.hSmax_br_E 2) (by positivity))
                  (by positivity) (by positivity)
            _ = 153 * E ^ 2 * (x_ag ^ (c / 2) * x_ag ^ (-c)) := by ring
            _ ≤ 153 * E ^ 2 * (E ^ 20)⁻¹ := mul_le_mul_of_nonneg_left v.hx_inv_half (by positivity)
        have hB : ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * (h1 ^ 2 * h3 * x_ag ^ (-(c / 10))) ≤ 153 * E ^ 2 * (E ^ 20)⁻¹ := by
          have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE1
          calc _ = (((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * (h1 ^ 2 * h3)) * x_ag ^ (-(c / 10)) := by ring
            _ ≤ 153 * (E ^ 20)⁻¹ := mul_le_mul hNprod_h v.hx_inv10 (by positivity) (by norm_num)
            _ ≤ 153 * E ^ 2 * (E ^ 20)⁻¹ := by nlinarith only [hE2, inv_nonneg.mpr (pow_nonneg hEpos.le 20)]
        linarith only [hA, hB]
      calc _ = (8 * C_br * Smax_br ^ 3) * (((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * (Smax_br ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10)))) := by ring
        _ ≤ (8 * C_br * E ^ 3) * (306 * E ^ 2 * (E ^ 20)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v.hSmax_br_E 3) (by positivity)) hk0 (by positivity) (by positivity)
        _ = 2448 * C_br * (E ^ 15)⁻¹ := by field_simp [hEpos.ne']; ring
        _ ≤ 3000 * C_br * (E ^ 15)⁻¹ := by
            have : 0 ≤ C_br * (E ^ 15)⁻¹ := by positivity
            nlinarith only [this]
    have hinv15 : (E ^ 15)⁻¹ ≤ (E ^ 11)⁻¹ := inv_anti₀ (pow_pos hEpos 11) (pow_le_pow_right₀ hE1 (by norm_num))
    have hsum_err : 30 * ((2 * l.R + 1 : ℝ) * (11000 * (Wbd : ℝ) * (1 / (G.N1 : ℝ) + 1 / (G.N2 : ℝ) + 1 / (G.N3 : ℝ)) +
        (BndG : ℝ) / (G.N3 : ℝ))) +
        8 * C_br * ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * Smax_br ^ 3 * (Smax_br ^ 2 * x_ag ^ (-c) + h1 ^ 2 * h3 * x_ag ^ (-(c / 10))) ≤
        4 * ((10 : ℝ) ^ (7 : ℕ)) * (1 + C_br) * (E ^ 11)⁻¹ := by
      have hnn : 0 ≤ (E ^ 11)⁻¹ := by positivity
      have hcb : 0 ≤ C_br := hCbr.le
      nlinarith only [hvu, hvw, hinv15, hnn, hcb]
    have hu : 4 * ((10 : ℝ) ^ (7 : ℕ)) * (1 + C_br) ≤ E ^ 6 := by
      have hj : 0 ≤ l.L ^ A_pos := Real.rpow_nonneg hLpos.le A_pos
      have ja : 4 * ((10 : ℝ) ^ (7 : ℕ)) * (1 + C_br) ≤ E := by
        have hA : (1 : ℝ) ≤ (1 + l.L ^ A_pos) * l.L := by nlinarith only [hj, hL2]
        have ji : 1 + C_br ≤ (1 + C_rem + C_br) * (1 + l.L ^ A_pos) * l.L := by nlinarith only [hCrem, hCbr, hA]
        have jb : 4 * ((10 : ℝ) ^ (7 : ℕ)) ≤ ((10 : ℝ) ^ (13 : ℕ)) := by norm_num
        exact (by nlinarith only [ji, jb, hCbr] : 4 * ((10 : ℝ) ^ (7 : ℕ)) * (1 + C_br) ≤ _).trans hconst_env
      exact ja.trans (le_self_pow₀ hE1 (by norm_num))
    rw [one_mul, show -(2 * (l.R : ℝ)) * (E0 + 4) = -((2 * (l.R : ℝ)) * (E0 + 4)) by ring, Real.rpow_neg hLpos.le, ← one_div]
    calc Wtot * _ ≤ E ^ 4 * (4 * ((10 : ℝ) ^ (7 : ℕ)) * (1 + C_br) * (E ^ 11)⁻¹) := mul_le_mul v.hWtot_E hsum_err (by positivity) (by positivity)
      _ = 4 * ((10 : ℝ) ^ (7 : ℕ)) * (1 + C_br) / E ^ 7 := by field_simp [hEpos.ne']
      _ ≤ E ^ 6 / E ^ 7 := div_le_div_of_nonneg_right hu (by positivity)
      _ = 1 / E := by field_simp [hEpos.ne']
      _ ≤ 1 / l.L ^ ((2 * (l.R : ℝ)) * (E0 + 4)) := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _) v.hL2RE_le
  exact ⟨v.h10DY_N3, v.hWbd_N3, hrem, hbr⟩

/-- Unified `ε`-parametric asymptotic hypothesis bundle (every inequality holds for all sufficiently large `L`). -/
structure MinorSec6Asym (k : ℕ)
    (ε δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br C_hat L : ℝ) : Prop where
  hL100 : 100 ≤ L
  hLγ2 : 2 ≤ L ^ (ε / 32)
  hLα4 : 4 ≤ L ^ (ε / 8)
  hLρ32 : 32 ≤ L ^ (1 / 2 - ε / 16)
  hY_big : 16 * L ^ (5 * A0) + 4 ≤ Real.exp (5 * L ^ (ε / 8))
  hZ_cut : 5 * Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) + 2 ≤ Real.exp (L ^ (1 / 2 - ε / 16))
  hY_log : 8 * (k : ℝ) * L ^ (1 / 2 - ε / 8) ≤ L
  hY_MN : (k : ℝ) * L ^ (1 / 2 - ε / 8) + (A_pos + 5) * Real.log L ≤ L / 16
  hD_cnt : (4 * (k : ℝ) + 4) * L ^ (1 / 2 - 3 * ε / 32) ≤ L
  hR_DY : 56 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) ≤ L ^ (1 / 2 - ε / 16)
  hR_α : 4 * L ^ (ε / 8) ≤ L ^ (1 / 2 - ε / 16)
  hM0_le : 2 * (k : ℝ) * L ^ (1 / 2 - ε / 16) ≤ L ^ (1 / 2 - ε / 32)
  hnB_le : 4 * (k : ℝ) * L ^ (1 / 2 - ε / 16) ≤ L
  hWbd_pref : 82032 * L ^ (1 / 2 - ε / 16) ≤ Real.exp (2 * L ^ (1 / 2 - 3 * ε / 32))
  hsmall_q : 8 * L ^ (2 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (ε / 8))
  hsup_le : max C_alpha 1 * L ^ C_beta ≤ L ^ (2 * C_exp)
  hCrude : (768 : ℝ) ^ k * 1513 * L ^ ((1 / 2 - ε / 32) * (k : ℝ) + 3 * A0) ≤ L ^ c_crude
  hU1 : 18 * ((10 : ℝ) ^ (18 : ℕ)) * (8 : ℝ) ^ k * C_hat * L ^ (1 : ℝ) ≤ L ^ (2 : ℝ)
  hU2 : 6 * (k : ℝ) * 8 * 1513 * L ^ (3 * A0 + E0 + 5) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8))
  hR1a : (2 * 9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 17 * (24 : ℝ) ^ k * 17 * (8 : ℝ) ^ k) *
      L ^ ((1 / 2 - ε / 32) + 2 * (E0 + 5)) ≤ L ^ ((k : ℝ) * (ε / 32))
  hR1b : (2 * 9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 17 * (24 : ℝ) ^ k * 17 * (8 : ℝ) ^ k) *
      L ^ ((1 / 2 - ε / 32) * (k : ℝ) + 2 * (E0 + 5)) ≤ Real.exp ((1 / 8 : ℝ) * L ^ (ε / 8))
  hM1 : (9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 1496 * (24 : ℝ) ^ k * 69696 * (8 : ℝ) ^ k * 3) *
      L ^ ((1 / 2 - ε / 32) * (k : ℝ) + 6 * A0 + 2 * (E0 + 5)) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8))
  hκ_dom : (32 / ε) * (2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) * L ^ (ε / 16) ≤ L ^ (ε / 8)
  hL_exp : L ^ (1 : ℝ) ≤ Real.exp (L ^ (ε / 32))
  hsup2_LA3 : 2 * (max C_alpha 1) ^ 2 * 89 * L ^ (2 * C_beta + 3 * A0) ≤ Real.exp (L ^ (1 - ε / 8))
  hsub_env : (100 * (k : ℝ) + 40 * (E0 + 4) + 20 * (max A0 0 + 2) + 400) * L ^ (1 - 5 * ε / 32) ≤ L ^ (1 - ε / 8)
  hconst_env : 2 * ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * L ^ (A_pos + 1) ≤ Real.exp (L ^ (1 - ε / 8))
  hBad_le : 8 * 270 * (4 * (2 : ℝ) ^ k + 200 * (8 : ℝ) ^ k) * (178 * (max C_alpha 1) ^ 2 + 1) *
      L ^ (2 * (k : ℝ) * (ε / 32) + 2 * C_beta + 3 * A0 + A_pos + 1) ≤ Real.exp ((1 / 12 : ℝ) * L ^ (ε / 8))
  hxag_beat : (40000 / δ0) * L ^ (1 - ε / 8) ≤ L ^ (1 : ℝ)
  hRecon : (1 + (k : ℝ)) ^ 2 * (1 + (max C_alpha 1) ^ 2) * ((10 : ℝ) ^ (10 : ℕ)) *
      L ^ (2 * C_beta + 3 * A0 + 6 + A_pos) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8))

lemma qne_eps {k : ℕ}
    {ε δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br C_hat : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ0) (_hCb : 0 ≤ C_beta) (hApos : 0 ≤ A_pos)
    (hCexp : C_beta < 2 * C_exp) (hE0 : 0 ≤ E0) (hA0 : 0 ≤ A0)
    (hcrude : (1 / 2 - ε / 32) * (k : ℝ) + 3 * A0 < c_crude)
    (hR1a_exp : (1 / 2 - ε / 32) + 2 * (E0 + 5) < (k : ℝ) * (ε / 32))
    (hCrem : 0 < C_rem) (hCbr : 0 < C_br) (hChat : 0 ≤ C_hat) :
    ∃ L0 : ℝ, 100 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L →
      MinorSec6Asym k ε δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br C_hat L := by
  have hc_nn : 0 ≤ c_crude := le_trans (by
    have : 0 ≤ 1 / 2 - ε / 32 := by linarith
    positivity) hcrude.le
  obtain ⟨L1, _, h1⟩ := exp_rpow_beats_poly_min (C := 20) (α := 5 * A0) (c := 5) (β := ε / 8) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨L2, _, h2⟩ := poly_beats_poly_min (C := 2 * (k : ℝ) + 10) (α1 := 1 / 2 - ε / 8) (α2 := 1 / 2 - ε / 16) (by positivity) (by linarith)
  obtain ⟨L3, _, h3⟩ := poly_beats_poly_min (C := 8 * (k : ℝ)) (α1 := 1 / 2 - ε / 8) (α2 := 1) (by positivity) (by linarith)
  obtain ⟨L4, _, h4⟩ := poly_beats_poly_min (C := 32 * ((k : ℝ) + A_pos + 6)) (α1 := 1 / 2) (α2 := 1) (by positivity) (by norm_num)
  obtain ⟨L5, _, h5⟩ := poly_beats_poly_min (C := 4 * (k : ℝ) + 4) (α1 := 1 / 2 - 3 * ε / 32) (α2 := 1) (by positivity) (by linarith)
  obtain ⟨L6, _, h6⟩ := poly_beats_poly_min (C := 56 * (k : ℝ)) (α1 := 1 / 2 - 3 * ε / 32) (α2 := 1 / 2 - ε / 16) (by positivity) (by linarith)
  obtain ⟨L7, _, h7⟩ := poly_beats_poly_min (C := 4) (α1 := ε / 8) (α2 := 1 / 2 - ε / 16) (by norm_num) (by linarith)
  obtain ⟨L8, _, h8⟩ := poly_beats_poly_min (C := 2 * (k : ℝ)) (α1 := 1 / 2 - ε / 16) (α2 := 1 / 2 - ε / 32) (by positivity) (by linarith)
  obtain ⟨L9, _, h9⟩ := poly_beats_poly_min (C := 4 * (k : ℝ)) (α1 := 1 / 2 - ε / 16) (α2 := 1) (by positivity) (by linarith)
  obtain ⟨L10, _, h10⟩ := exp_rpow_beats_poly_min (C := 82032) (α := 1 / 2 - ε / 16) (c := 2) (β := 1 / 2 - 3 * ε / 32) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨L11, _, h11⟩ := exp_rpow_beats_poly_min (C := 8) (α := 2) (c := 1 / 4) (β := ε / 8) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨L12, _, h12⟩ := poly_beats_poly_min (C := max C_alpha 1) (α1 := C_beta) (α2 := 2 * C_exp) (by positivity) hCexp
  obtain ⟨L13, _, h13⟩ := poly_beats_poly_min (C := (768 : ℝ) ^ k * 1513) (α1 := (1 / 2 - ε / 32) * (k : ℝ) + 3 * A0) (α2 := c_crude) (by positivity) hcrude
  obtain ⟨L14, _, h14⟩ := poly_beats_poly_min (C := 18 * ((10 : ℝ) ^ (18 : ℕ)) * (8 : ℝ) ^ k * C_hat) (α1 := 1) (α2 := 2) (by positivity) (by norm_num)
  obtain ⟨L15, _, h15⟩ := exp_rpow_beats_poly_min (C := 6 * (k : ℝ) * 8 * 1513) (α := 3 * A0 + E0 + 5) (c := 1 / 2) (β := ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L16, _, h16⟩ := poly_beats_poly_min (C := 2 * 9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 17 * (24 : ℝ) ^ k * 17 * (8 : ℝ) ^ k)
    (α1 := (1 / 2 - ε / 32) + 2 * (E0 + 5)) (α2 := (k : ℝ) * (ε / 32)) (by positivity) hR1a_exp
  obtain ⟨L17, _, h17⟩ := exp_rpow_beats_poly_min (C := 2 * 9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 17 * (24 : ℝ) ^ k * 17 * (8 : ℝ) ^ k)
    (α := (1 / 2 - ε / 32) * (k : ℝ) + 2 * (E0 + 5)) (c := 1 / 8) (β := ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L18, _, h18⟩ := exp_rpow_beats_poly_min (C := 9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 1496 * (24 : ℝ) ^ k * 69696 * (8 : ℝ) ^ k * 3)
    (α := (1 / 2 - ε / 32) * (k : ℝ) + 6 * A0 + 2 * (E0 + 5)) (c := 1 / 2) (β := ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L19, _, h19⟩ := poly_beats_poly_min (C := (32 / ε) * (2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))))
    (α1 := ε / 16) (α2 := ε / 8) (by positivity) (by linarith)
  obtain ⟨L20, _, h20⟩ := exp_rpow_beats_poly_min (C := 1) (α := 1) (c := 1) (β := ε / 32) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨L21, _, h21⟩ := exp_rpow_beats_poly_min (C := 2 * (max C_alpha 1) ^ 2 * 89) (α := 2 * C_beta + 3 * A0) (c := 1) (β := 1 - ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L22, _, h22⟩ := poly_beats_poly_min (C := 100 * (k : ℝ) + 40 * (E0 + 4) + 20 * (max A0 0 + 2) + 400)
    (α1 := 1 - 5 * ε / 32) (α2 := 1 - ε / 8) (by positivity) (by linarith)
  obtain ⟨L23, _, h23⟩ := exp_rpow_beats_poly_min (C := 2 * ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br)) (α := A_pos + 1) (c := 1) (β := 1 - ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L24, _, h24⟩ := exp_rpow_beats_poly_min (C := 8 * 270 * (4 * (2 : ℝ) ^ k + 200 * (8 : ℝ) ^ k) * (178 * (max C_alpha 1) ^ 2 + 1))
    (α := 2 * (k : ℝ) * (ε / 32) + 2 * C_beta + 3 * A0 + A_pos + 1) (c := 1 / 12) (β := ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L25, _, h25⟩ := poly_beats_poly_min (C := 40000 / δ0) (α1 := 1 - ε / 8) (α2 := 1) (by positivity) (by linarith)
  obtain ⟨L26, _, h26⟩ := exp_rpow_beats_poly_min (C := (1 + (k : ℝ)) ^ 2 * (1 + (max C_alpha 1) ^ 2) * ((10 : ℝ) ^ (10 : ℕ)))
    (α := 2 * C_beta + 3 * A0 + 6 + A_pos) (c := 1 / 2) (β := ε / 8) (by positivity) (by norm_num) (by linarith)
  let Bpow : ℝ := max (max 100 ((2 : ℝ) ^ (32 / ε))) (max ((4 : ℝ) ^ (8 / ε)) ((32 : ℝ) ^ (1 / (1 / 2 - ε / 16))))
  let B0 : ℝ := max (max (max L1 L2) (max L3 L4)) (max (max L5 L6) (max L7 L8))
  let B1 : ℝ := max (max (max L9 L10) (max L11 L12)) (max (max L13 L14) (max L15 L16))
  let B2 : ℝ := max (max (max L17 L18) (max L19 L20)) (max (max L21 L22) (max (max L23 L24) (max L25 L26)))
  let L0 : ℝ := max (max Bpow B0) (max B1 B2)
  have h100_le : 100 ≤ L0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨L0, h100_le, fun L hL => ?_⟩
  have hBp : Bpow ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hB0 : B0 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hB1 : B1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hB2 : B2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL100 : 100 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hBp
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hLγ2 : 2 ≤ L ^ (ε / 32) := by
    have hle : (2 : ℝ) ^ (32 / ε) ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hBp
    have hpow := Real.rpow_le_rpow (by positivity) hle (show 0 ≤ ε / 32 by linarith)
    rw [← Real.rpow_mul (by norm_num), show (32 / ε) * (ε / 32) = 1 by field_simp [hε0.ne'], Real.rpow_one] at hpow
    exact hpow
  have hLα4 : 4 ≤ L ^ (ε / 8) := by
    have hle : (4 : ℝ) ^ (8 / ε) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hBp
    have hpow := Real.rpow_le_rpow (by positivity) hle (show 0 ≤ ε / 8 by linarith)
    rw [← Real.rpow_mul (by norm_num), show (8 / ε) * (ε / 8) = 1 by field_simp [hε0.ne'], Real.rpow_one] at hpow
    exact hpow
  have hLρ32 : 32 ≤ L ^ (1 / 2 - ε / 16) := by
    have hle : (32 : ℝ) ^ (1 / (1 / 2 - ε / 16)) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hBp
    have hpow := Real.rpow_le_rpow (by positivity) hle (show 0 ≤ 1 / 2 - ε / 16 by linarith)
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith : (1 / 2 - ε / 16 : ℝ) ≠ 0), Real.rpow_one] at hpow
    exact hpow
  have hY_big : 16 * L ^ (5 * A0) + 4 ≤ Real.exp (5 * L ^ (ε / 8)) := by
    have h1L := h1 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB0)
    have hge1 : 1 ≤ L ^ (5 * A0) := Real.one_le_rpow hL1 (by linarith)
    linarith only [h1L, hge1]
  have hZ_cut : 5 * Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) + 2 ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := by
    have h2L := h2 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB0)
    have hge1 : (1 : ℝ) ≤ L ^ (1 / 2 - ε / 8) := Real.one_le_rpow hL1 (by linarith)
    have hexp7 : (7 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [h2]) 2
      have h3 : (7 : ℝ) ≤ Real.exp 2 := by
        have h1' : (2.7 : ℝ) ≤ Real.exp 1 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
          simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith
        have := pow_le_pow_left₀ (by norm_num) h1' 2
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      exact h3
    have h7exp : 5 * Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) + 2 ≤ Real.exp (2 + (k : ℝ) * L ^ (1 / 2 - ε / 8)) := by
      have hge1' : 1 ≤ Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) := Real.one_le_exp (by positivity)
      rw [Real.exp_add]
      nlinarith only [hexp7, hge1']
    exact h7exp.trans (Real.exp_le_exp.mpr (by nlinarith only [h2L, hge1, Nat.cast_nonneg (α := ℝ) k]))
  have hY_MN : (k : ℝ) * L ^ (1 / 2 - ε / 8) + (A_pos + 5) * Real.log L ≤ L / 16 := by
    have h4L := h4 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB0)
    rw [Real.rpow_one] at h4L
    have hβ_half : L ^ (1 / 2 - ε / 8) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hlog_half : Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by
      have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 2 : ℝ))
      rw [Real.log_rpow hLpos] at hl; linarith
    have h1 : (k : ℝ) * L ^ (1 / 2 - ε / 8) ≤ (k : ℝ) * L ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hβ_half (Nat.cast_nonneg _)
    have h2 : (A_pos + 5) * Real.log L ≤ 2 * (A_pos + 5) * L ^ (1 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_half (by linarith : 0 ≤ A_pos + 5); linarith
    have hnn : 0 ≤ L ^ (1 / 2 : ℝ) := by positivity
    nlinarith only [h1, h2, h4L, hnn, hApos, Nat.cast_nonneg (α := ℝ) k]
  exact
    { hL100 := hL100, hLγ2 := hLγ2, hLα4 := hLα4, hLρ32 := hLρ32, hY_big := hY_big, hZ_cut := hZ_cut,
      hY_log := by simpa only [Real.rpow_one] using h3 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB0),
      hY_MN := hY_MN,
      hD_cnt := by simpa only [Real.rpow_one] using h5 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB0),
      hR_DY := h6 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB0),
      hR_α := h7 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB0),
      hM0_le := h8 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB0),
      hnB_le := by simpa only [Real.rpow_one] using h9 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1),
      hWbd_pref := h10 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1),
      hsmall_q := h11 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1),
      hsup_le := h12 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1),
      hCrude := h13 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1),
      hU1 := h14 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1),
      hU2 := h15 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1),
      hR1a := h16 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1),
      hR1b := h17 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2),
      hM1 := h18 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2),
      hκ_dom := h19 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2),
      hL_exp := by simpa only [one_mul] using h20 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2),
      hsup2_LA3 := by simpa only [one_mul] using h21 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB2),
      hsub_env := h22 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB2),
      hconst_env := by simpa only [one_mul] using h23 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB2)),
      hBad_le := h24 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB2)),
      hxag_beat := h25 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB2)),
      hRecon := h26 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB2)) }

private lemma qoj_eps (i : GoldbachMod8bComp.Mod8bDynCfg)
    {ε δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br lamMin : ℝ}
    (hε0 : 0 < ε) (h0 : MinorSec6Asym i.k ε δ0 C_alpha C_beta A_pos C_exp E0 i.A0 c_crude C_rem C_br i.b.C_hat i.L)
    (hCb : 0 ≤ C_beta) (hA0 : 0 ≤ i.A0)
    (hJ1 : (i.J_aux + 1 : ℝ) ≤ 2 * i.L ^ (ε / 32))
    (hYlo : (1 / 4 : ℝ) * Real.exp (5 * i.L ^ (ε / 8)) ≤ i.Y)
    (hlam : (1 / 2 : ℝ) * i.L ^ (ε / 8) ≤ lamMin) :
    let sup_f : ℝ := max C_alpha 1 * i.L ^ C_beta
    270 * (2 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) * (⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) +
      (2 ^ i.k : ℝ) * 200 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ^ 2 * Real.exp (-(5 / 28 : ℝ) * lamMin)) ≤
      (1 / 8 : ℝ) * i.L ^ (-A_pos - 1) / (2 * sup_f ^ 2 * (1 + 88 * i.L ^ i.A0 * (i.L ^ i.A0) ^ 2) + 1) := by
  intro sup_f
  have hL100 : 100 ≤ i.L := h0.hL100
  have hL1 : 1 ≤ i.L := by linarith only [hL100]
  have hLpos : 0 < i.L := by linarith only [hL100]
  have hJk : (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ≤ (2 : ℝ) ^ i.k * i.L ^ ((i.k : ℝ) * (ε / 32)) := by
    push_cast
    calc ((i.J_aux : ℝ) + 1) ^ i.k ≤ (2 * i.L ^ (ε / 32)) ^ i.k := pow_le_pow_left₀ (by positivity) hJ1 _
      _ = (2 : ℝ) ^ i.k * (i.L ^ (ε / 32)) ^ i.k := mul_pow _ _ _
      _ = (2 : ℝ) ^ i.k * i.L ^ ((i.k : ℝ) * (ε / 32)) := by
          rw [← Real.rpow_natCast (i.L ^ (ε / 32)) i.k, ← Real.rpow_mul hLpos.le]; congr 2; ring
  have hJk2 : (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) := by
    calc (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ i.k * i.L ^ ((i.k : ℝ) * (ε / 32))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJk 2
      _ = ((2 : ℝ) ^ 2) ^ i.k * (i.L ^ ((i.k : ℝ) * (ε / 32))) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm i.k 2, pow_mul]
      _ = (4 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) := by
          rw [show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.rpow_natCast (i.L ^ _), ← Real.rpow_mul hLpos.le]; congr 2; push_cast; ring
  have hJk_up : (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ≤ (2 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) :=
    hJk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by
      have : 0 ≤ (i.k : ℝ) * (ε / 32) := by positivity
      linarith)) (by positivity))
  have hYtail : (⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) ≤ 2 * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) := by
    have h1 : (⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) ≤ i.Y ^ (-(1 / 2 : ℝ)) :=
      calc _ ≤ i.Y ^ (1 / 5 : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by have := i.Y_pos; positivity)) (by have := i.Y_pos; positivity)
        _ = i.Y ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add i.Y_pos]; congr 1; norm_num
    have h2 : i.Y ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.exp (-(5 / 2 : ℝ) * i.L ^ (ε / 8)) :=
      calc i.Y ^ (-(1 / 2 : ℝ)) ≤ ((1 / 4 : ℝ) * Real.exp (5 * i.L ^ (ε / 8))) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hYlo (by norm_num)
        _ = (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.exp (5 * i.L ^ (ε / 8))) ^ (-(1 / 2 : ℝ)) :=
            Real.mul_rpow (by norm_num) (Real.exp_nonneg _)
        _ = 2 * Real.exp (-(5 / 2 : ℝ) * i.L ^ (ε / 8)) := by
            have h14 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
                show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            rw [h14, ← Real.exp_mul]; congr 2; ring
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [Real.rpow_nonneg hLpos.le (ε / 8)])) (by norm_num)))
  have hlam_exp : Real.exp (-(5 / 28 : ℝ) * lamMin) ≤ Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hlam, Real.rpow_nonneg hLpos.le (ε / 8)])
  have hbad_le : 270 * (2 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) * (⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) +
      (2 ^ i.k : ℝ) * 200 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ^ 2 * Real.exp (-(5 / 28 : ℝ) * lamMin)) ≤
      270 * (4 * (2 : ℝ) ^ i.k + 200 * (8 : ℝ) ^ i.k) * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) := by
    have hm : 2 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) * (⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) ≤
        4 * (2 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) :=
      calc _ = 2 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) * ((⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ))) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32))) * (2 * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hJk_up (by norm_num)) hYtail (by have := i.Y_pos; positivity) (by positivity)
        _ = _ := by ring
    have hn : (2 ^ i.k : ℝ) * 200 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ^ 2 * Real.exp (-(5 / 28 : ℝ) * lamMin) ≤
        200 * (8 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) :=
      calc _ ≤ (2 : ℝ) ^ i.k * 200 * ((4 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32))) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hJk2 (by positivity)) hlam_exp (by positivity) (by positivity)
        _ = 200 * ((2 : ℝ) ^ i.k * (4 : ℝ) ^ i.k) * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) := by ring
        _ = 200 * (8 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) := by rw [← mul_pow]; norm_num
    linarith only [hm, hn]
  have hden : 2 * sup_f ^ 2 * (1 + 88 * i.L ^ i.A0 * (i.L ^ i.A0) ^ 2) + 1 ≤
      (178 * (max C_alpha 1) ^ 2 + 1) * i.L ^ (2 * C_beta + 3 * i.A0) := by
    have h3A : i.L ^ i.A0 * (i.L ^ i.A0) ^ 2 = i.L ^ (3 * i.A0) := by
      rw [show i.L ^ i.A0 * (i.L ^ i.A0) ^ 2 = (i.L ^ i.A0) ^ (3 : ℕ) by ring, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    have hsup2 : sup_f ^ 2 = (max C_alpha 1) ^ 2 * i.L ^ (2 * C_beta) := by
      dsimp [sup_f]; rw [mul_pow, ← Real.rpow_natCast (i.L ^ C_beta) 2, ← Real.rpow_mul hLpos.le]; congr 2; push_cast; ring
    have h1a : 1 ≤ i.L ^ (2 * C_beta + 3 * i.A0) := Real.one_le_rpow hL1 (by linarith only [hCb, hA0])
    have h1b : 1 ≤ i.L ^ (3 * i.A0) := Real.one_le_rpow hL1 (by linarith only [hA0])
    rw [hsup2, mul_assoc 88, h3A]
    have h8 : 2 * ((max C_alpha 1) ^ 2 * i.L ^ (2 * C_beta)) * (1 + 88 * i.L ^ (3 * i.A0)) ≤
        178 * (max C_alpha 1) ^ 2 * i.L ^ (2 * C_beta + 3 * i.A0) :=
      calc _ ≤ 2 * ((max C_alpha 1) ^ 2 * i.L ^ (2 * C_beta)) * (89 * i.L ^ (3 * i.A0)) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1b]) (by positivity)
        _ = 178 * (max C_alpha 1) ^ 2 * (i.L ^ (2 * C_beta) * i.L ^ (3 * i.A0)) := by ring
        _ = 178 * (max C_alpha 1) ^ 2 * i.L ^ (2 * C_beta + 3 * i.A0) := by rw [← Real.rpow_add hLpos]
    linarith only [h8, h1a]
  have hden_pos : 0 < 2 * sup_f ^ 2 * (1 + 88 * i.L ^ i.A0 * (i.L ^ i.A0) ^ 2) + 1 := by positivity
  rw [le_div_iff₀ hden_pos]
  calc _ ≤ (270 * (4 * (2 : ℝ) ^ i.k + 200 * (8 : ℝ) ^ i.k) * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8))) *
          ((178 * (max C_alpha 1) ^ 2 + 1) * i.L ^ (2 * C_beta + 3 * i.A0)) :=
        mul_le_mul hbad_le hden hden_pos.le (by positivity)
    _ = (1 / 8 : ℝ) * i.L ^ (-A_pos - 1) *
          ((8 * 270 * (4 * (2 : ℝ) ^ i.k + 200 * (8 : ℝ) ^ i.k) * (178 * (max C_alpha 1) ^ 2 + 1) *
            i.L ^ (2 * (i.k : ℝ) * (ε / 32) + 2 * C_beta + 3 * i.A0 + A_pos + 1)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8))) := by
        have hadd : i.L ^ (-A_pos - 1) * i.L ^ (2 * (i.k : ℝ) * (ε / 32) + 2 * C_beta + 3 * i.A0 + A_pos + 1) =
            i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * i.L ^ (2 * C_beta + 3 * i.A0) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        calc _ = 270 * (4 * (2 : ℝ) ^ i.k + 200 * (8 : ℝ) ^ i.k) * (178 * (max C_alpha 1) ^ 2 + 1) *
                (i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * i.L ^ (2 * C_beta + 3 * i.A0)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) := by ring
          _ = _ := by rw [← hadd]; ring
    _ ≤ (1 / 8 : ℝ) * i.L ^ (-A_pos - 1) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ Real.exp ((1 / 12 : ℝ) * i.L ^ (ε / 8)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) :=
              mul_le_mul_of_nonneg_right h0.hBad_le (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add]; simp
    _ = (1 / 8 : ℝ) * i.L ^ (-A_pos - 1) := mul_one _

private lemma qkw_eps (l : GoldbachMod8bComp.Mod8bDynCfg) (G : GoldbachMod8bComp.Mod8bGrid) (lam : Fin l.k → ℝ)
    {M0 : ℕ} {ε δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br pMin lamMin : ℝ}
    (_hε0 : 0 < ε) (v : MinorSec6Asym l.k ε δ0 C_alpha C_beta A_pos C_exp E0 l.A0 c_crude C_rem C_br l.b.C_hat l.L)
    (hE0 : 0 ≤ E0) (hA0 : 0 ≤ l.A0) (hA0_eq : l.A0 = E0 + 7)
    (hLA1 : 1 ≤ l.L ^ l.A0) (hY1 : 1 ≤ l.Y) (hY_big : 4 * (l.L ^ l.A0) ^ 5 ≤ l.Y)
    (hYlo : (1 / 4 : ℝ) * Real.exp (5 * l.L ^ (ε / 8)) ≤ l.Y)
    (hYhi : l.Y ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)))
    (hM01 : 1 ≤ M0) (hM0_le : (M0 : ℝ) ≤ l.L ^ (1 / 2 - ε / 32))
    (hJ1_ge : l.L ^ (ε / 32) ≤ (l.J_aux + 1 : ℝ))
    (hpMin_ge : Real.exp ((1 / 2 : ℝ) * l.L ^ (ε / 8)) ≤ pMin)
    (hp_ge : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), pMin ≤ (p.1 : ℝ))
    (hVlo : ∀ i : Fin l.k, (1 / 8 : ℝ) ≤ l.P.V i)
    (hVhi : ∀ i : Fin l.k, l.P.V i ≤ 3)
    (hlam_p : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), Real.exp (lam i) ≤ (p.1 : ℝ))
    (hlam_min : ∀ i, lamMin ≤ lam i) (hlam_lo : (1 / 2 : ℝ) * l.L ^ (ε / 8) ≤ lamMin) :
    (∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l)) (GoldbachMod8bComp.q7w l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3)) ∧
    (∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l)) (GoldbachMod8bComp.q7e l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3)) ∧
    (∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l)) (GoldbachMod8bComp.q7d l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3)) := by
  have hL100 : 100 ≤ l.L := v.hL100
  have hL1 : 1 ≤ l.L := by linarith only [hL100]
  have hLpos : 0 < l.L := by linarith only [hL100]
  have hpPos : 0 < pMin := lt_of_lt_of_le (Real.exp_pos _) hpMin_ge
  have hmaxM0 : max (M0 : ℝ) 1 = (M0 : ℝ) := max_eq_left (by exact_mod_cast hM01)
  have hL3A : (l.L ^ l.A0) ^ 3 = l.L ^ (3 * l.A0) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
  have hL3A1 : 1 ≤ l.L ^ (3 * l.A0) := Real.one_le_rpow hL1 (by linarith only [hA0])
  have hU1 : (3 * ((10 : ℝ) ^ (18 : ℕ))) * (8 : ℝ) ^ l.k * l.b.C_hat * (1 + Real.log (l.Y + 1)) / l.L ^ l.A0 ≤ l.L ^ (-(E0 + 5)) / 6 := by
    have hlogY : 1 + Real.log (l.Y + 1) ≤ l.L := by
      have h1 : l.Y + 1 ≤ Real.exp (2 + 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)) := by
        have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
        calc l.Y + 1 ≤ 2 * l.Y := by linarith only [hY1]
          _ ≤ Real.exp 2 * Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)) := mul_le_mul h2 hYhi l.Y_pos.le (by positivity)
          _ = Real.exp (2 + 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)) := (Real.exp_add _ _).symm
      have h2 := Real.log_le_log (by linarith only [hY1]) h1
      rw [Real.log_exp] at h2; linarith only [h2, v.hY_log, hL100]
    have hadd : l.L ^ (-(E0 + 5)) * l.L ^ l.A0 = l.L ^ (2 : ℝ) := by rw [← Real.rpow_add hLpos, hA0_eq]; congr 1; ring
    rw [div_le_div_iff₀ (by positivity) (by norm_num), hadd]
    calc (3 * ((10 : ℝ) ^ (18 : ℕ))) * (8 : ℝ) ^ l.k * l.b.C_hat * (1 + Real.log (l.Y + 1)) * 6
        ≤ 18 * ((10 : ℝ) ^ (18 : ℕ)) * (8 : ℝ) ^ l.k * l.b.C_hat * l.L ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          have hnn : 0 ≤ 18 * ((10 : ℝ) ^ (18 : ℕ)) * (8 : ℝ) ^ l.k * l.b.C_hat := by have := l.b.hC_hat; positivity
          linarith only [mul_le_mul_of_nonneg_left hlogY hnn]
      _ ≤ l.L ^ (2 : ℝ) := v.hU1
  have hU2 : (l.k : ℝ) * (8 / pMin) * (17 + 1496 * (l.L ^ l.A0) ^ 3) ≤ l.L ^ (-(E0 + 5)) / 6 := by
    rw [hL3A, le_div_iff₀ (by norm_num), Real.rpow_neg hLpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    have hinv : 1 / pMin ≤ Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hpMin_ge
    have hadd : l.L ^ (3 * l.A0) * l.L ^ (E0 + 5) = l.L ^ (3 * l.A0 + E0 + 5) := by rw [← Real.rpow_add hLpos]; congr 1; ring
    calc (l.k : ℝ) * (8 / pMin) * (17 + 1496 * l.L ^ (3 * l.A0)) * 6 * l.L ^ (E0 + 5)
        ≤ (l.k : ℝ) * (8 * (1 / pMin)) * (1513 * l.L ^ (3 * l.A0)) * 6 * l.L ^ (E0 + 5) := by
          rw [mul_one_div]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [hL3A1]) (by positivity)) (by norm_num)) (by positivity)
      _ = (6 * (l.k : ℝ) * 8 * 1513 * l.L ^ (3 * l.A0 + E0 + 5)) * (1 / pMin) := by rw [← hadd]; ring
      _ ≤ Real.exp ((1 / 2 : ℝ) * l.L ^ (ε / 8)) * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := mul_le_mul v.hU2 hinv (by positivity) (by positivity)
      _ = 1 := by rw [← Real.exp_add]; simp
  have h16k : ((2 : ℝ) ^ (2 * l.k)) ^ 2 = (16 : ℝ) ^ l.k := by rw [← pow_mul, mul_comm (2 * l.k) 2, ← mul_assoc, pow_mul]; norm_num
  have hsqE : (l.L ^ (-(E0 + 5))) ^ 2 = l.L ^ (-(2 * (E0 + 5))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
  have hM0k : (8 * max (M0 : ℝ) 1) ^ l.k ≤ (8 : ℝ) ^ l.k * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) := by
    rw [hmaxM0, mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (M0 : ℝ) ^ l.k ≤ (l.L ^ (1 / 2 - ε / 32)) ^ l.k := pow_le_pow_left₀ (Nat.cast_nonneg _) hM0_le _
      _ = l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
  have hR1 : (24 : ℝ) ^ l.k * (17 * (8 : ℝ) ^ l.k * (M0 : ℝ) / ((l.J_aux + 1 : ℝ) ^ l.k) +
      17 * (8 * max (M0 : ℝ) 1) ^ l.k * Real.exp (-lamMin / 4)) ≤
      min 1 ((l.L ^ (-(E0 + 5)) / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 / ((24 : ℝ) ^ l.k * 17)) := by
    set T_R : ℝ := (l.L ^ (-(E0 + 5)) / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 / ((24 : ℝ) ^ l.k * 17)
    have hTR : T_R = l.L ^ (-(2 * (E0 + 5))) / (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17) := by
      dsimp [T_R]; rw [div_pow, mul_pow, h16k, hsqE, div_div]; norm_num; ring
    have hTR1 : T_R ≤ 1 := by
      rw [hTR, div_le_one (by positivity)]
      have he : l.L ^ (-(2 * (E0 + 5))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith only [hE0])
      have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
      have h24 : (1 : ℝ) ≤ (24 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
      nlinarith only [he, h16, h24]
    have hJk_lo : l.L ^ ((l.k : ℝ) * (ε / 32)) ≤ (l.J_aux + 1 : ℝ) ^ l.k :=
      calc l.L ^ ((l.k : ℝ) * (ε / 32)) = (l.L ^ (ε / 32)) ^ l.k := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; ring
        _ ≤ (l.J_aux + 1 : ℝ) ^ l.k := pow_le_pow_left₀ (by positivity) hJ1_ge _
    have hpartA : (24 : ℝ) ^ l.k * (17 * (8 : ℝ) ^ l.k * (M0 : ℝ) / ((l.J_aux + 1 : ℝ) ^ l.k)) ≤ T_R / 2 := by
      rw [hTR, div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have hadd : l.L ^ (1 / 2 - ε / 32) * l.L ^ (2 * (E0 + 5)) = l.L ^ ((1 / 2 - ε / 32) + 2 * (E0 + 5)) := by rw [← Real.rpow_add hLpos]
      calc (24 : ℝ) ^ l.k * (17 * (8 : ℝ) ^ l.k * (M0 : ℝ)) * (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * 2)
          ≤ (24 : ℝ) ^ l.k * (17 * (8 : ℝ) ^ l.k * l.L ^ (1 / 2 - ε / 32)) * (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM0_le (by positivity)) (by positivity)) (by positivity)
        _ = l.L ^ (-(2 * (E0 + 5))) * ((2 * 9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * (24 : ℝ) ^ l.k * 17 * (8 : ℝ) ^ l.k) *
              l.L ^ ((1 / 2 - ε / 32) + 2 * (E0 + 5))) := by rw [← hadd, Real.rpow_neg hLpos.le]; field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
        _ ≤ l.L ^ (-(2 * (E0 + 5))) * l.L ^ ((l.k : ℝ) * (ε / 32)) := mul_le_mul_of_nonneg_left v.hR1a (by positivity)
        _ ≤ l.L ^ (-(2 * (E0 + 5))) * (l.J_aux + 1 : ℝ) ^ l.k := mul_le_mul_of_nonneg_left hJk_lo (by positivity)
    have hpartB : (24 : ℝ) ^ l.k * (17 * (8 * max (M0 : ℝ) 1) ^ l.k * Real.exp (-lamMin / 4)) ≤ T_R / 2 := by
      rw [hTR, div_div, le_div_iff₀ (by positivity)]
      have hlam_e : Real.exp (-lamMin / 4) ≤ Real.exp (-((1 / 8 : ℝ) * l.L ^ (ε / 8))) := Real.exp_le_exp.mpr (by linarith only [hlam_lo])
      have hadd : l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) * l.L ^ (2 * (E0 + 5)) = l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 2 * (E0 + 5)) := by rw [← Real.rpow_add hLpos]
      calc (24 : ℝ) ^ l.k * (17 * (8 * max (M0 : ℝ) 1) ^ l.k * Real.exp (-lamMin / 4)) * (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * 2)
          ≤ (24 : ℝ) ^ l.k * (17 * ((8 : ℝ) ^ l.k * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ))) * Real.exp (-((1 / 8 : ℝ) * l.L ^ (ε / 8)))) *
              (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hM0k (by norm_num)) hlam_e (Real.exp_nonneg _) (by positivity)) (by positivity)) (by positivity)
        _ = l.L ^ (-(2 * (E0 + 5))) * (((2 * 9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * (24 : ℝ) ^ l.k * 17 * (8 : ℝ) ^ l.k) *
              l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 2 * (E0 + 5))) * Real.exp (-((1 / 8 : ℝ) * l.L ^ (ε / 8)))) := by
            rw [← hadd, Real.rpow_neg hLpos.le]; field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
        _ ≤ l.L ^ (-(2 * (E0 + 5))) * (Real.exp ((1 / 8 : ℝ) * l.L ^ (ε / 8)) * Real.exp (-((1 / 8 : ℝ) * l.L ^ (ε / 8)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v.hR1b (Real.exp_nonneg _)) (by positivity)
        _ = l.L ^ (-(2 * (E0 + 5))) := by rw [← Real.exp_add]; simp
    have hsum : (24 : ℝ) ^ l.k * (17 * (8 : ℝ) ^ l.k * (M0 : ℝ) / ((l.J_aux + 1 : ℝ) ^ l.k) +
        17 * (8 * max (M0 : ℝ) 1) ^ l.k * Real.exp (-lamMin / 4)) ≤ T_R := by rw [mul_add]; linarith only [hpartA, hpartB]
    exact le_min (hsum.trans hTR1) hsum
  have hM1 : (24 : ℝ) ^ l.k * 69696 * (l.L ^ l.A0) ^ 3 * (8 * max (M0 : ℝ) 1) ^ l.k * (pMin⁻¹ + l.Y ^ (-(1 / 10 : ℝ))) ≤
      min 1 ((l.L ^ (-(E0 + 5)) / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 / ((24 : ℝ) ^ l.k * 1496 * (l.L ^ l.A0) ^ 3)) := by
    set T_M : ℝ := (l.L ^ (-(E0 + 5)) / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 / ((24 : ℝ) ^ l.k * 1496 * (l.L ^ l.A0) ^ 3)
    have hTM : T_M = l.L ^ (-(2 * (E0 + 5))) / (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 1496 * l.L ^ (3 * l.A0)) := by
      dsimp [T_M]; rw [div_pow, mul_pow, h16k, hsqE, hL3A, div_div]; norm_num; ring
    have hTM1 : T_M ≤ 1 := by
      rw [hTM, div_le_one (by positivity)]
      have he : l.L ^ (-(2 * (E0 + 5))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith only [hE0])
      have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
      have h24 : (1 : ℝ) ≤ (24 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
      have hprod : (1 : ℝ) ≤ (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k := by nlinarith only [h16, h24]
      nlinarith only [he, hprod, hL3A1]
    have hsum_inv : pMin⁻¹ + l.Y ^ (-(1 / 10 : ℝ)) ≤ 3 * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := by
      have hp1 : pMin⁻¹ ≤ Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := by rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hpMin_ge
      have hY10 : l.Y ^ (-(1 / 10 : ℝ)) ≤ 2 * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := by
        have h14 : (1 / 4 : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 2 := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          calc (4 : ℝ) ^ (1 / 10 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        calc l.Y ^ (-(1 / 10 : ℝ)) ≤ ((1 / 4 : ℝ) * Real.exp (5 * l.L ^ (ε / 8))) ^ (-(1 / 10 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hYlo (by norm_num)
          _ = (1 / 4 : ℝ) ^ (-(1 / 10 : ℝ)) * (Real.exp (5 * l.L ^ (ε / 8))) ^ (-(1 / 10 : ℝ)) :=
              Real.mul_rpow (by norm_num) (Real.exp_nonneg _)
          _ = (1 / 4 : ℝ) ^ (-(1 / 10 : ℝ)) * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := by rw [← Real.exp_mul]; congr 2; ring
          _ ≤ 2 * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := mul_le_mul_of_nonneg_right h14 (Real.exp_nonneg _)
      linarith only [hp1, hY10]
    have hbd : (24 : ℝ) ^ l.k * 69696 * (l.L ^ l.A0) ^ 3 * (8 * max (M0 : ℝ) 1) ^ l.k * (pMin⁻¹ + l.Y ^ (-(1 / 10 : ℝ))) ≤ T_M := by
      rw [hTM, hL3A, le_div_iff₀ (by positivity)]
      have hadd : l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) * l.L ^ (3 * l.A0) * l.L ^ (3 * l.A0) * l.L ^ (2 * (E0 + 5)) =
          l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 6 * l.A0 + 2 * (E0 + 5)) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      calc _ ≤ (24 : ℝ) ^ l.k * 69696 * l.L ^ (3 * l.A0) * ((8 : ℝ) ^ l.k * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ))) *
              (3 * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8)))) * (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 1496 * l.L ^ (3 * l.A0)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hM0k (by positivity)) hsum_inv (by positivity) (by positivity)) (by positivity)
        _ = l.L ^ (-(2 * (E0 + 5))) * (((9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 1496 * (24 : ℝ) ^ l.k * 69696 * (8 : ℝ) ^ l.k * 3) *
              l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 6 * l.A0 + 2 * (E0 + 5))) * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8)))) := by
            rw [← hadd, Real.rpow_neg hLpos.le]; field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
        _ ≤ l.L ^ (-(2 * (E0 + 5))) * (Real.exp ((1 / 2 : ℝ) * l.L ^ (ε / 8)) * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v.hM1 (Real.exp_nonneg _)) (by positivity)
        _ = l.L ^ (-(2 * (E0 + 5))) := by rw [← Real.exp_add]; simp
    exact le_min (hbd.trans hTM1) hbd
  exact qnx_local l G lam M0 hLA1 hY_big hpPos hp_ge hVlo hVhi hlam_p hlam_min hU1 hU2 hR1 hM1

lemma qh4_eps (l : GoldbachMod8bComp.Mod8bDynCfg) (G : GoldbachMod8bComp.Mod8bGrid) (lam : Fin l.k → ℝ)
    {pMax : ℕ} {ε x_ag δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br pMin lamMin : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (o : MinorSec6Asym l.k ε δ0 C_alpha C_beta A_pos C_exp E0 l.A0 c_crude C_rem C_br l.b.C_hat l.L)
    (hδ0 : 0 < δ0) (_hδ1 : δ0 ≤ 1) (_hCa : 0 ≤ C_alpha) (hCb : 0 ≤ C_beta) (hApos : 0 ≤ A_pos)
    (hCexp : 0 ≤ C_exp) (hE0 : 0 ≤ E0) (hA0 : 0 ≤ l.A0) (hc : 0 ≤ c_crude) (hCrem : 0 < C_rem) (hCbr : 0 < C_br)
    (hE0_eq : E0 = A_pos + 4 * C_exp + 2) (hA0_eq : l.A0 = E0 + 7)
    (hG : G = gridOf x_ag δ0)
    (hx16 : 16 ≤ x_ag) (hx_exp : Real.exp (l.L / 2) ≤ x_ag)
    (hh2x : (l.h : ℝ) ≤ 2 * x_ag) (hA2 : 2 ≤ l.A_box) (hB2 : 2 ≤ l.B_box)
    (hxA : x_ag ^ δ0 ≤ l.A_box) (hxB : x_ag ^ δ0 ≤ l.B_box) (hhAB : (l.h : ℝ) < l.A_box * l.B_box)
    (hR16 : 16 ≤ l.R) (hR_le : (l.R : ℝ) ≤ l.L ^ (1 / 2 - ε / 16)) (hR_α : l.L ^ (ε / 8) ≤ (l.R : ℝ))
    (hJ1_ge : l.L ^ (ε / 32) ≤ (l.J_aux + 1 : ℝ)) (hJ1_le : (l.J_aux + 1 : ℝ) ≤ 2 * l.L ^ (ε / 32))
    (hD1 : 1 ≤ l.D) (hYlo : (1 / 4 : ℝ) * Real.exp (5 * l.L ^ (ε / 8)) ≤ l.Y)
    (hYhi : l.Y ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)))
    (hDY_le : l.D * l.Y ≤ Real.exp (7 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)))
    (hDY_rpow : (l.D * l.Y) ^ (1 / (2 * (l.R : ℝ))) ≤ 2)
    (hVlo : ∀ i : Fin l.k, (1 / 8 : ℝ) ≤ l.P.V i) (hVhi : ∀ i : Fin l.k, l.P.V i ≤ 3)
    (hpMin_ge : Real.exp ((1 / 2 : ℝ) * l.L ^ (ε / 8)) ≤ pMin)
    (hp_ge : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), pMin ≤ (p.1 : ℝ))
    (hpMax_le : (pMax : ℝ) ≤ Real.exp (2 * l.L ^ (1 / 2 - ε / 8)))
    (hp_le : ∀ i : Fin l.k, ∀ p ∈ l.P.pool i, p ≤ pMax)
    (hPcard_le : ((∏ i : Fin l.k, (l.P.pool i).card : ℕ) : ℝ) ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)))
    (hlam_nn : ∀ i, 0 ≤ lam i) (hsep : ∀ i1 i2 : Fin l.k, i1 < i2 → 8 * lam i1 ≤ lam i2)
    (hcard_lam : ∀ i, ((l.P.pool i).card : ℝ) ≤ Real.exp (2 * lam i))
    (hlam_p : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), Real.exp (lam i) ≤ (p.1 : ℝ))
    (hlam_min : ∀ i, lamMin ≤ lam i) (hlam_lo : (1 / 2 : ℝ) * l.L ^ (ε / 8) ≤ lamMin)
    (hcV_bd : ∀ v ∈ l.physGoodV, ‖l.cV v‖ ≤ max C_alpha 1 * l.L ^ C_beta)
    (hRem_thm : ∀ (G' : GoldbachMod8bComp.Mod8bGrid) (cfg' : GoldbachMod8bComp.Mod8bDynCfg) (x_ag' : ℝ) (lam' : Fin cfg'.k → ℝ)
      {lamMin' sup_f' : ℝ} {pMax' : ℕ},
      let c := δ0 / 100; let h1 := x_ag' ^ (-(c / 5)); let h3 := x_ag' ^ (-(c / 10))
      16 ≤ x_ag' → (cfg'.h : ℝ) ≤ 2 * x_ag' → 2 ≤ cfg'.A_box → 2 ≤ cfg'.B_box →
      x_ag' ^ δ0 ≤ cfg'.A_box → x_ag' ^ δ0 ≤ cfg'.B_box → (cfg'.h : ℝ) < cfg'.A_box * cfg'.B_box →
      15 / (G'.N1 : ℝ) ≤ h1 → 1 / (G'.N2 : ℝ) ≤ h1 → 1 / (G'.N3 : ℝ) ≤ h3 →
      0 ≤ sup_f' → (∀ v ∈ cfg'.physGoodV, ‖cfg'.cV v‖ ≤ sup_f') →
      1 ≤ cfg'.L ^ cfg'.A0 → 1 ≤ cfg'.Y →
      (∀ i, 0 ≤ lam' i) → (∀ i1 i2 : Fin cfg'.k, i1 < i2 → 8 * lam' i1 ≤ lam' i2) →
      (∀ i, ((cfg'.P.pool i).card : ℝ) ≤ Real.exp (2 * lam' i)) →
      (∀ i, lamMin' ≤ lam' i) → (∀ i : Fin cfg'.k, ∀ p ∈ cfg'.P.pool i, p ≤ pMax') →
      10 * cfg'.D * cfg'.Y / (G'.N3 : ℝ) ≤ 1 / 16 →
      let Dmax : ℕ := ⌊8 * cfg'.D * cfg'.Y⌋₊ + 1; let Lmax : ℕ := ⌊cfg'.Y ^ (1 / 5 : ℝ)⌋₊
      let Pcard : ℕ := ∏ i : Fin cfg'.k, (cfg'.P.pool i).card
      let BndMax : ℕ := 4 * ((cfg'.J_aux + 1) ^ cfg'.k * Lmax * (⌈((Lmax * Dmax : ℕ) : ℝ)⌉₊ + 2) +
          2 ^ cfg'.k * ((cfg'.J_aux + 1) ^ cfg'.k * Pcard) ^ 2 * Pcard * (⌈((Dmax * pMax' ^ cfg'.k : ℕ) : ℝ)⌉₊ + 2))
      let BadMeas : ℝ := 2 * (((cfg'.J_aux + 1) ^ cfg'.k : ℕ) : ℝ) * (Lmax : ℝ) * cfg'.Y ^ (-(7 / 10 : ℝ)) +
          (2 ^ cfg'.k : ℝ) * 200 * (((cfg'.J_aux + 1) ^ cfg'.k : ℕ) : ℝ) ^ 2 * Real.exp (-(5 / 28 : ℝ) * lamMin')
      let Smax : ℝ := 2 * cfg'.D * (4 * cfg'.Y) ^ 2; let W1max : ℕ := 16 + ⌊10 * cfg'.D * cfg'.Y⌋₊ + 1
      ‖GoldbachQuasiRh.q2c (fun _ : cfg'.PhysState => cfg'.κ_J) cfg'.fD
          (GoldbachQuasiRh.q0k (fun _ : cfg'.PhysState => cfg'.κ_J) cfg'.TD cfg'.fD) -
       GoldbachQuasiRh.q2c (fun _ : cfg'.PhysState => cfg'.κ_J) cfg'.fD
          (GoldbachQuasiRh.q0k (fun _ : cfg'.PhysState => cfg'.κ_J) (GoldbachMod8bComp.q5q cfg' lam') cfg'.fD)‖ /
          (cfg'.A_box * cfg'.B_box) ≤
        2 * sup_f' ^ 2 * (1 + 88 * cfg'.L ^ cfg'.A0 * (cfg'.L ^ cfg'.A0) ^ 2) *
          (270 * BadMeas + 810 * ((BndMax : ℝ) / (G'.N3 : ℝ)) +
            8 * C_rem * cfg'.κ_J * (1 / cfg'.V_tot) * (Pcard : ℝ) ^ (cfg'.J_aux + 2) * ((2 * W1max + 1 : ℕ) : ℝ) *
              ((G'.N1 * G'.N2 * G'.N3 : ℕ) : ℝ) * Smax ^ 3 * (Smax ^ 2 * x_ag' ^ (-c) + h1 ^ 2 * h3 * x_ag' ^ (-(c / 10)))))
    (hBr_thm : ∀ (G' : GoldbachMod8bComp.Mod8bGrid) (cfg' : GoldbachMod8bComp.Mod8bDynCfg) (x_ag' : ℝ) (lam' : Fin cfg'.k → ℝ)
      {M0' pMax' : ℕ},
      let c := δ0 / 100; let h1 := x_ag' ^ (-(c / 5)); let h3 := x_ag' ^ (-(c / 10))
      16 ≤ x_ag' → (cfg'.h : ℝ) ≤ 2 * x_ag' → 2 ≤ cfg'.A_box → 2 ≤ cfg'.B_box →
      x_ag' ^ δ0 ≤ cfg'.A_box → x_ag' ^ δ0 ≤ cfg'.B_box → (cfg'.h : ℝ) < cfg'.A_box * cfg'.B_box →
      15 / (G'.N1 : ℝ) ≤ h1 → 1 / (G'.N2 : ℝ) ≤ h1 → 1 / (G'.N3 : ℝ) ≤ h3 →
      2 * cfg'.R * cfg'.k ≤ M0' → 1 ≤ cfg'.L ^ cfg'.A0 → 1 ≤ cfg'.Y →
      (∀ i : Fin cfg'.k, ∀ p ∈ cfg'.P.pool i, p ≤ pMax') →
      (GoldbachMod8bComp.q1c cfg' : ℝ) / (G'.N3 : ℝ) ≤ 1 / 64 →
      let Wbd : ℕ := GoldbachMod8bComp.q1c cfg'; let Pcard : ℕ := ∏ i : Fin cfg'.k, (cfg'.P.pool i).card
      let dMax : ℕ := pMax' ^ (cfg'.k * cfg'.J_aux); let Lmax : ℕ := ⌊cfg'.Y ^ (1 / 5 : ℝ)⌋₊
      let BndG : ℕ := 4 * ((cfg'.J_aux + 1) ^ cfg'.k * Lmax * (⌈((Lmax * dMax : ℕ) : ℝ) * 4096⌉₊ + 2) +
          2 ^ cfg'.k * ((cfg'.J_aux + 1) ^ cfg'.k * Pcard) ^ 2 * Pcard * (⌈((dMax * pMax' ^ cfg'.k : ℕ) : ℝ) * 4096⌉₊ + 2))
      let Smax : ℝ := (pMax' : ℝ) ^ ((2 * cfg'.R + 1) * cfg'.k * (cfg'.J_aux + 1))
      let Wtot : ℝ := ((((2 * Wbd + 1 : ℕ) : ℝ) ^ 2 * (Pcard : ℝ) ^ (cfg'.J_aux + 1)) ^ (2 * cfg'.R + 1)) *
          (cfg'.κ_J * (1 / cfg'.V_tot) ^ (2 * cfg'.R)) * ((1 + 8 * (cfg'.L ^ cfg'.A0) ^ 3) ^ (2 * cfg'.R))
      |GoldbachMod8bComp.qbg cfg' lam' / (cfg'.D * cfg'.Y * (cfg'.M : ℝ) * (cfg'.N : ℝ)) -
        (∑ σ : Equiv.Perm (Fin (GoldbachMod8bComp.q0y cfg')),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * GoldbachMod8bComp.q6h cfg' G' lam' M0' σ).re| ≤
        Wtot * (30 * ((2 * cfg'.R + 1 : ℝ) * (11000 * (Wbd : ℝ) * (1 / (G'.N1 : ℝ) + 1 / (G'.N2 : ℝ) + 1 / (G'.N3 : ℝ)) +
            (BndG : ℝ) / (G'.N3 : ℝ))) +
          8 * C_br * ((G'.N1 * G'.N2 * G'.N3 : ℕ) : ℝ) * Smax ^ 3 * (Smax ^ 2 * x_ag' ^ (-c) + h1 ^ 2 * h3 * x_ag' ^ (-(c / 10))))) :
    ‖GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) / (l.D : ℂ)‖ ≤
      (1 / 2 : ℝ) * ((l.M * l.N : ℕ) : ℝ) * l.Y * l.L ^ (-A_pos - 1) := by
  have hL100 : 100 ≤ l.L := o.hL100
  have hL2 : 2 ≤ l.L := by linarith only [hL100]
  have hL1 : 1 ≤ l.L := by linarith only [hL100]
  have hLpos : 0 < l.L := by linarith only [hL100]
  have hLA1 : 1 ≤ l.L ^ l.A0 := Real.one_le_rpow hL1 hA0
  have hY_big : 4 * (l.L ^ l.A0) ^ 5 ≤ l.Y := by
    have h5 : (l.L ^ l.A0) ^ 5 = l.L ^ (5 * l.A0) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    rw [h5]; linarith only [hYlo, o.hY_big]
  have hY1 : 1 ≤ l.Y := by have : (1 : ℝ) ≤ (l.L ^ l.A0) ^ 5 := one_le_pow₀ hLA1; linarith only [this, hY_big]
  have hpPos : 0 < pMin := lt_of_lt_of_le (Real.exp_pos _) hpMin_ge
  set M0 : ℕ := 2 * l.R * l.k
  set lam1 : ℝ := (1 / 2 : ℝ) * l.L ^ (ε / 8)
  set Δ : ℝ := 8 / pMin
  set sup_f : ℝ := max C_alpha 1 * l.L ^ C_beta
  set C0 : ℝ := 2 * (2 * c_crude + E0 + 5)
  set κ0 : ℕ := ⌈C0 * (2 * (l.R : ℝ) * Real.log l.L) / lam1⌉₊
  have hlam1 : 0 < lam1 := by dsimp [lam1]; positivity
  have hM01 : 1 ≤ M0 := by dsimp [M0]; have := l.hk; nlinarith only [hR16, this]
  have hM0_le : (M0 : ℝ) ≤ l.L ^ (1 / 2 - ε / 32) := by
    dsimp [M0]; push_cast
    calc 2 * (l.R : ℝ) * (l.k : ℝ) ≤ 2 * l.L ^ (1 / 2 - ε / 16) * (l.k : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (by norm_num)) (Nat.cast_nonneg _)
      _ = 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 16) := by ring
      _ ≤ l.L ^ (1 / 2 - ε / 32) := o.hM0_le
  have hmaxM0 : max (M0 : ℝ) 1 = (M0 : ℝ) := max_eq_left (by exact_mod_cast hM01)
  have hnB_le : (GoldbachMod8bComp.q0y l : ℝ) ≤ l.L := by
    unfold GoldbachMod8bComp.q0y; push_cast
    have hγρ : l.L ^ (ε / 32) ≤ l.L ^ (1 / 2 - ε / 16) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h1 : (l.k : ℝ) * ((l.J_aux : ℝ) + 1) ≤ 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 16) :=
      calc _ ≤ (l.k : ℝ) * (2 * l.L ^ (ε / 32)) := mul_le_mul_of_nonneg_left hJ1_le (Nat.cast_nonneg _)
        _ ≤ (l.k : ℝ) * (2 * l.L ^ (1 / 2 - ε / 16)) := mul_le_mul_of_nonneg_left (by linarith only [hγρ]) (Nat.cast_nonneg _)
        _ = 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 16) := by ring
    have h2 : 2 * (l.R : ℝ) * (l.k : ℝ) ≤ 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 16) := by
      have := mul_le_mul_of_nonneg_left hR_le (by positivity : (0 : ℝ) ≤ 2 * (l.k : ℝ)); linarith only [this]
    linarith only [h1, h2, o.hnB_le]
  have hq1c_le : ((GoldbachMod8bComp.q1c l : ℕ) : ℝ) ≤ Real.exp (9 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) := by
    unfold GoldbachMod8bComp.q1c; push_cast
    have hfl := Nat.floor_le (by have := l.D_pos; have := l.Y_pos; positivity : (0 : ℝ) ≤ 82000 * (l.R : ℝ) * l.D * l.Y)
    have hR1 : (1 : ℝ) ≤ (l.R : ℝ) := by exact_mod_cast (by omega : 1 ≤ l.R)
    have hDY1 : 1 ≤ l.D * l.Y := by nlinarith only [hD1, hY1]
    have hk1 : (1 : ℝ) ≤ (l.k : ℝ) := by exact_mod_cast l.hk
    have hpref : 82032 * (l.R : ℝ) ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) :=
      calc 82032 * (l.R : ℝ) ≤ 82032 * l.L ^ (1 / 2 - ε / 16) := mul_le_mul_of_nonneg_left hR_le (by norm_num)
        _ ≤ Real.exp (2 * l.L ^ (1 / 2 - 3 * ε / 32)) := o.hWbd_pref
        _ ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) :=
            Real.exp_le_exp.mpr (by nlinarith only [hk1, Real.rpow_nonneg hLpos.le (1 / 2 - 3 * ε / 32)])
    calc (⌊82000 * (l.R : ℝ) * l.D * l.Y⌋₊ : ℝ) + 32 ≤ (82032 * (l.R : ℝ)) * (l.D * l.Y) := by nlinarith only [hfl, hR1, hDY1]
      _ ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) * Real.exp (7 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) :=
          mul_le_mul hpref hDY_le (by positivity) (by positivity)
      _ = Real.exp (9 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) := by rw [← Real.exp_add]; congr 1; ring
  have hsup2_LA3 : 2 * sup_f ^ 2 * (1 + 88 * l.L ^ l.A0 * (l.L ^ l.A0) ^ 2) ≤ Real.exp (l.L ^ (1 - ε / 8)) := by
    have h3A : l.L ^ l.A0 * (l.L ^ l.A0) ^ 2 = l.L ^ (3 * l.A0) := by
      rw [show l.L ^ l.A0 * (l.L ^ l.A0) ^ 2 = (l.L ^ l.A0) ^ (3 : ℕ) by ring, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    have h3A1 : 1 ≤ l.L ^ (3 * l.A0) := Real.one_le_rpow hL1 (by linarith only [hA0])
    have hsup2 : sup_f ^ 2 = (max C_alpha 1) ^ 2 * l.L ^ (2 * C_beta) := by
      dsimp [sup_f]; rw [mul_pow, ← Real.rpow_natCast (l.L ^ C_beta) 2, ← Real.rpow_mul hLpos.le]; congr 2; push_cast; ring
    rw [hsup2, mul_assoc 88, h3A]
    calc 2 * ((max C_alpha 1) ^ 2 * l.L ^ (2 * C_beta)) * (1 + 88 * l.L ^ (3 * l.A0))
        ≤ 2 * ((max C_alpha 1) ^ 2 * l.L ^ (2 * C_beta)) * (89 * l.L ^ (3 * l.A0)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h3A1]) (by positivity)
      _ = 2 * (max C_alpha 1) ^ 2 * 89 * (l.L ^ (2 * C_beta) * l.L ^ (3 * l.A0)) := by ring
      _ = 2 * (max C_alpha 1) ^ 2 * 89 * l.L ^ (2 * C_beta + 3 * l.A0) := by rw [← Real.rpow_add hLpos]
      _ ≤ Real.exp (l.L ^ (1 - ε / 8)) := o.hsup2_LA3
  have hconst_env : ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * (1 + l.L ^ A_pos) * l.L ≤ Real.exp (l.L ^ (1 - ε / 8)) := by
    have h1 : 1 ≤ l.L ^ A_pos := Real.one_le_rpow hL1 hApos
    calc _ ≤ ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * (2 * l.L ^ A_pos) * l.L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)) hLpos.le
      _ = 2 * ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * (l.L ^ A_pos * l.L ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 2 * ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * l.L ^ (A_pos + 1) := by rw [← Real.rpow_add hLpos]
      _ ≤ Real.exp (l.L ^ (1 - ε / 8)) := o.hconst_env
  have hBad_le := qoj_eps l hε0 o hCb hA0 hJ1_le hYlo hlam_lo
  have hxag_beat : Real.exp (20 * l.L ^ (1 - ε / 8)) ≤ x_ag ^ (δ0 / 1000) := by
    have h1 : 20 * l.L ^ (1 - ε / 8) ≤ (δ0 / 2000) * l.L := by
      have h := o.hxag_beat; rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hδ0] at h; linarith only [h]
    calc Real.exp (20 * l.L ^ (1 - ε / 8)) ≤ Real.exp ((l.L / 2) * (δ0 / 1000)) := Real.exp_le_exp.mpr (by linarith only [h1])
      _ = (Real.exp (l.L / 2)) ^ (δ0 / 1000) := Real.exp_mul _ _
      _ ≤ x_ag ^ (δ0 / 1000) := Real.rpow_le_rpow (Real.exp_nonneg _) hx_exp (by positivity)
  have hqnf := qnf_eps l G ε x_ag δ0 (pMax := pMax) (C_rem := C_rem) (C_br := C_br)
    (E0 := E0) (A_pos := A_pos) (sup_f := sup_f) (lamMin := lamMin)
    hε0 hε1 hL2 hE0 hApos (by dsimp [sup_f]; positivity) hCrem hCbr hδ0 hLA1 hY1 hD1 hVlo
    hG hx16 (by simpa only [Real.rpow_one] using o.hL_exp)
    hJ1_le hR_le hDY_le hq1c_le hpMax_le hPcard_le hsup2_LA3 o.hsub_env hconst_env hBad_le hxag_beat
  dsimp only at hqnf
  rcases hqnf with ⟨h10DY_N3, hWbd_N3, hRem_rhs, hBr_rhs⟩
  have hgp := gridOf_props hx16 hδ0; rw [← hG] at hgp
  rcases hgp with ⟨hN1_le, hN2_le, hN3_le, _, _, _, _⟩
  have hRem := (hRem_thm G l x_ag lam (lamMin' := lamMin) (sup_f' := sup_f) (pMax' := pMax)
    hx16 hh2x hA2 hB2 hxA hxB hhAB hN1_le hN2_le hN3_le (by dsimp [sup_f]; positivity) hcV_bd
    hLA1 hY1 hlam_nn hsep hcard_lam hlam_min hp_le h10DY_N3).trans hRem_rhs
  have hBr := (hBr_thm G l x_ag lam (M0' := M0) (pMax' := pMax)
    hx16 hh2x hA2 hB2 hxA hxB hhAB hN1_le hN2_le hN3_le le_rfl hLA1 hY1 hp_le hWbd_N3).trans hBr_rhs
  have hOp := qkw_eps l G lam (M0 := M0) hε0 o hE0 hA0 hA0_eq hLA1 hY1 hY_big
    hYlo hYhi hM01 hM0_le hJ1_ge hpMin_ge hp_ge hVlo hVhi hlam_p hlam_min hlam_lo
  have hκ : (C0 * (2 * (l.R : ℝ) * Real.log l.L)) / lam1 ≤ (κ0 : ℝ) ∧
      (1 ≤ κ0 → ((κ0 : ℝ) * (2 * Real.log (max (GoldbachMod8bComp.q0y l : ℝ) 1) +
        2 * (c_crude + (E0 + 5)) * Real.log l.L)) + Real.log (κ0 : ℝ) ≤ 2 * (l.R : ℝ) * Real.log l.L) := by
    have hlog1 : 1 ≤ Real.log l.L := by
      rw [Real.le_log_iff_exp_le hLpos]; linarith only [Real.exp_one_lt_d9, hL100]
    have hlog_rpow : Real.log l.L ≤ (16 / ε) * l.L ^ (ε / 16) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (ε / 16))
      rw [Real.log_rpow hLpos] at h1
      have h2 : 0 < ε / 16 := by linarith
      have := (le_div_iff₀' h2).mpr (by linarith : (ε / 16) * Real.log l.L ≤ l.L ^ (ε / 16))
      rwa [div_eq_mul_inv, show (ε / 16)⁻¹ = 16 / ε by field_simp [hε0.ne'], mul_comm] at this
    have hdom : (2 * (2 * c_crude + E0 + 5) * (2 * (l.R : ℝ) * Real.log l.L) / lam1 + 1) *
        ((2 + 2 * (c_crude + (E0 + 5))) * Real.log l.L + 1) ≤ 2 * (l.R : ℝ) * Real.log l.L := by
      have hj : 1 ≤ 2 * (l.R : ℝ) * Real.log l.L / lam1 := by
        rw [one_le_div hlam1]; dsimp [lam1]; nlinarith only [hR_α, hlog1, Real.rpow_nonneg hLpos.le (ε / 8)]
      have c3 : 2 * (2 * c_crude + E0 + 5) * (2 * (l.R : ℝ) * Real.log l.L) / lam1 + 1 ≤
          (2 * (2 * c_crude + E0 + 5) + 1) * (2 * (l.R : ℝ) * Real.log l.L / lam1) := by rw [mul_div_assoc]; nlinarith only [hj]
      have c4 : (2 + 2 * (c_crude + (E0 + 5))) * Real.log l.L + 1 ≤ (3 + 2 * (c_crude + (E0 + 5))) * Real.log l.L := by nlinarith only [hlog1]
      have hle1 : (2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) * Real.log l.L / lam1 ≤ 1 := by
        rw [div_le_one hlam1]; dsimp [lam1]
        have hnn : 0 ≤ (2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) := by positivity
        have d1 := mul_le_mul_of_nonneg_left hlog_rpow hnn
        have hrew : (32 / ε) * (2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) * l.L ^ (ε / 16) =
            2 * ((2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) * ((16 / ε) * l.L ^ (ε / 16))) := by ring
        linarith only [d1, o.hκ_dom, hrew]
      calc _ ≤ ((2 * (2 * c_crude + E0 + 5) + 1) * (2 * (l.R : ℝ) * Real.log l.L / lam1)) *
              ((3 + 2 * (c_crude + (E0 + 5))) * Real.log l.L) := mul_le_mul c3 c4 (by positivity) (by positivity)
        _ = (2 * (l.R : ℝ) * Real.log l.L) * ((2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) * Real.log l.L / lam1) := by ring
        _ ≤ (2 * (l.R : ℝ) * Real.log l.L) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = 2 * (l.R : ℝ) * Real.log l.L := mul_one _
    exact qng_local hL2 hE0 hc hlam1 (by omega) hnB_le hdom
  have hΔ_ge : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), GoldbachQuasiRh.q00 l.P i p.1 ≤ Δ := fun i p => by
    unfold GoldbachQuasiRh.q00; dsimp [Δ]
    have hi : (1 / 8 : ℝ) * pMin ≤ l.P.V i * ((p.1 : ℝ) + 1) :=
      mul_le_mul (hVlo i) (by linarith only [hp_ge i p]) hpPos.le (by linarith only [hVlo i])
    calc 1 / (l.P.V i * ((p.1 : ℝ) + 1)) ≤ 1 / ((1 / 8 : ℝ) * pMin) := one_div_le_one_div_of_le (by positivity) hi
      _ = 8 / pMin := by field_simp [hpPos.ne']
  have h_small_q : 1 * ((GoldbachMod8bComp.q0y l : ℝ) ^ 2) * Δ ≤ Real.exp (-(lam1 / 2)) := by
    have hΔ_le : Δ ≤ 8 * Real.exp (-lam1) := by
      dsimp [Δ, lam1]; rw [Real.exp_neg, ← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hpMin_ge
    have hsq : l.L ^ (2 : ℕ) = l.L ^ (2 : ℝ) := (Real.rpow_natCast l.L 2).symm
    calc 1 * ((GoldbachMod8bComp.q0y l : ℝ) ^ 2) * Δ
        ≤ l.L ^ 2 * (8 * Real.exp (-lam1)) := by rw [one_mul]; exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnB_le 2) hΔ_le (by dsimp [Δ]; positivity) (by positivity)
      _ = (8 * l.L ^ (2 : ℝ)) * Real.exp (-lam1) := by rw [← hsq]; ring
      _ ≤ Real.exp ((1 / 4 : ℝ) * l.L ^ (ε / 8)) * Real.exp (-lam1) := mul_le_mul_of_nonneg_right o.hsmall_q (Real.exp_nonneg _)
      _ = Real.exp (-(lam1 / 2)) := by rw [← Real.exp_add]; congr 1; dsimp [lam1]; ring
  have h_half : Real.exp (-(lam1 / 2)) ≤ 1 / 2 := by
    have hlog2 : Real.log 2 ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h1 : Real.log 2 ≤ lam1 / 2 := by dsimp [lam1]; linarith only [hlog2, o.hLα4]
    calc Real.exp (-(lam1 / 2)) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith only [h1])
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have h15 : (15 : ℝ) ≤ l.L ^ c_crude := by
    have h768 : (1 : ℝ) ≤ (768 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
    have hpow : (1 : ℝ) ≤ l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 3 * l.A0) := Real.one_le_rpow hL1 (by
      have : 0 ≤ 1 / 2 - ε / 32 := by linarith
      positivity)
    exact (by nlinarith only [h768, hpow] : (15 : ℝ) ≤ _).trans o.hCrude
  have hcrude : ((4 : ℝ) ^ l.k) * ((24 : ℝ) ^ l.k) * (8 * max (M0 : ℝ) 1) ^ l.k * (17 + 1496 * (l.L ^ l.A0) ^ 3) ≤ l.L ^ c_crude := by
    have h3A : (l.L ^ l.A0) ^ 3 = l.L ^ (3 * l.A0) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    have h3A1 : 1 ≤ l.L ^ (3 * l.A0) := Real.one_le_rpow hL1 (by linarith only [hA0])
    have hM0k : (8 * max (M0 : ℝ) 1) ^ l.k ≤ (8 : ℝ) ^ l.k * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) := by
      rw [hmaxM0, mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (M0 : ℝ) ^ l.k ≤ (l.L ^ (1 / 2 - ε / 32)) ^ l.k := pow_le_pow_left₀ (Nat.cast_nonneg _) hM0_le _
        _ = l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    have h768 : ((4 : ℝ) ^ l.k) * ((24 : ℝ) ^ l.k) * ((8 : ℝ) ^ l.k) = (768 : ℝ) ^ l.k := by rw [← mul_pow, ← mul_pow]; norm_num
    rw [h3A]
    calc ((4 : ℝ) ^ l.k) * ((24 : ℝ) ^ l.k) * (8 * max (M0 : ℝ) 1) ^ l.k * (17 + 1496 * l.L ^ (3 * l.A0))
        ≤ ((4 : ℝ) ^ l.k) * ((24 : ℝ) ^ l.k) * ((8 : ℝ) ^ l.k * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ))) * (1513 * l.L ^ (3 * l.A0)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM0k (by positivity)) (by linarith only [h3A1]) (by positivity) (by positivity)
      _ = ((4 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * (8 : ℝ) ^ l.k) * 1513 * (l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) * l.L ^ (3 * l.A0)) := by ring
      _ = (768 : ℝ) ^ l.k * 1513 * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 3 * l.A0) := by rw [h768, ← Real.rpow_add hLpos]
      _ ≤ l.L ^ c_crude := o.hCrude
  have hq0 := qh0_local l G lam M0 κ0 hE0 hCexp hc (by dsimp [Δ]; positivity) hlam1 (by dsimp [sup_f]; positivity)
    (by nlinarith only [hD1, hY1]) hR16 hLA1 hY1 hVlo hVhi hΔ_ge hcV_bd o.hsup_le hDY_rpow
    h_small_q h_half hκ.1 le_rfl hκ.2 h15 hcrude hOp.1 hOp.2.1 hOp.2.2 hBr
  have hmain : ‖GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD) / (l.D : ℂ)‖ ≤
      (1 / 4 : ℝ) * ((l.M * l.N : ℕ) : ℝ) * l.Y * l.L ^ (-A_pos - 1) := by
    have hexp : 4 * C_exp - (E0 + 4) = (-A_pos - 1) - 5 := by rw [hE0_eq]; ring
    have hL5 : (4608 : ℝ) ≤ l.L ^ (5 : ℝ) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (100 : ℝ) ^ 5 ≤ l.L ^ 5 := pow_le_pow_left₀ (by norm_num) hL100 5; norm_num at this; linarith only [this]
    have hc2 : 1152 * l.L ^ (4 * C_exp - (E0 + 4)) ≤ (1 / 4 : ℝ) * l.L ^ (-A_pos - 1) := by
      rw [hexp, sub_eq_add_neg, Real.rpow_add hLpos, Real.rpow_neg hLpos.le, ← div_eq_mul_inv,
        show 1152 * (l.L ^ (-A_pos - 1) / l.L ^ (5 : ℝ)) = (1152 / l.L ^ (5 : ℝ)) * l.L ^ (-A_pos - 1) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hLpos.le _)
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]; linarith only [hL5]
    calc _ ≤ 1152 * (l.Y * (l.M : ℝ) * (l.N : ℝ)) * l.L ^ (4 * C_exp - (E0 + 4)) := hq0
      _ = ((l.M * l.N : ℕ) : ℝ) * l.Y * (1152 * l.L ^ (4 * C_exp - (E0 + 4))) := by push_cast; ring
      _ ≤ ((l.M * l.N : ℕ) : ℝ) * l.Y * ((1 / 4 : ℝ) * l.L ^ (-A_pos - 1)) := mul_le_mul_of_nonneg_left hc2 (by have := l.Y_pos; positivity)
      _ = (1 / 4 : ℝ) * ((l.M * l.N : ℕ) : ℝ) * l.Y * l.L ^ (-A_pos - 1) := by ring
  have herr : ‖(GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) -
      GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD)) / (l.D : ℂ)‖ ≤
      (1 / 4 : ℝ) * ((l.M * l.N : ℕ) : ℝ) * l.Y * l.L ^ (-A_pos - 1) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg l.D_pos.le]
    have hAB : l.A_box * l.B_box = l.D * (((l.M * l.N : ℕ) : ℝ) * l.Y) := by
      unfold GoldbachMod8bComp.Mod8bDynCfg.A_box GoldbachMod8bComp.Mod8bDynCfg.B_box; push_cast; ring
    have ha : 0 < ((l.M * l.N : ℕ) : ℝ) * l.Y := by have := l.Y_pos; have := Nat.mul_pos l.hM l.hN; positivity
    have hrew : ‖GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) -
          GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD)‖ / l.D =
        (‖GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) -
          GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD)‖ /
          (l.A_box * l.B_box)) * (((l.M * l.N : ℕ) : ℝ) * l.Y) := by
      rw [hAB, ← div_div, div_mul_cancel₀ _ ha.ne']
    rw [hrew]
    calc _ ≤ ((1 / 4 : ℝ) * l.L ^ (-A_pos - 1)) * (((l.M * l.N : ℕ) : ℝ) * l.Y) := mul_le_mul_of_nonneg_right hRem ha.le
      _ = (1 / 4 : ℝ) * ((l.M * l.N : ℕ) : ℝ) * l.Y * l.L ^ (-A_pos - 1) := by ring
  have hsplit : GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) / (l.D : ℂ) =
      (GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) -
       GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD)) / (l.D : ℂ) +
      GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD) / (l.D : ℂ) := by ring
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith only [herr, hmain])

end
end CU.MinorGrid
