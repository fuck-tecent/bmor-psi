import Mathlib

section
/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Defs/RatPos.lean.
This version selects dependencies, reorganizes declarations and updates them for prover version 4.36.
-/

noncomputable section

namespace DualSmale

def ratPosA (x : ℝ) : ℝ :=
  8 - 3 * x ^ 2

def ratPosS (x : ℝ) : ℝ :=
  ratPosA x / 8

def ratPosLowerT (x : ℝ) : ℝ :=
  ratPosS x - 1 / 2

def ratPosUpperT (x : ℝ) : ℝ :=
  ratPosS x / x ^ 2 - 1 / 2

def ratPosW (x : ℝ) : ℝ :=
  ratPosS x / x - 1 / 2

def ratPosSigma (x : ℝ) : ℝ :=
  ((ratPosW x - ratPosLowerT x) / (ratPosW x + ratPosLowerT x)) *
    ((ratPosUpperT x ^ 2 + ratPosLowerT x * ratPosW x) /
      (ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x))

def ratPosH (x : ℝ) : ℝ :=
  (2 / (ratPosS x * x * (1 + x))) * (1 + ratPosLowerT x / (ratPosW x + 1 / 3))

def comparisonJ (t : ℝ) (z : ℂ) : ℂ :=
  z - ((t * (t + 1 / 3) : ℝ) : ℂ) / (z + (1 / 3 : ℂ))

def comparisonJReal (t w : ℝ) : ℝ :=
  w - t * (t + 1 / 3) / (w + 1 / 3)

def halfDiscU (T : ℝ) (W : ℂ) : ℂ :=
  1 / W - W / ((T : ℂ) ^ 2)

end DualSmale
end
end


section

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/RationalPositivity.lean.
This version selects dependencies, reorganizes declarations and updates them for prover version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale

private def ratPosPoly17 (y : ℝ) : ℝ :=
  7372800 +
  137625600 * y +
  1120735232 * y ^ 2 +
  5311864832 * y ^ 3 +
  16340546048 * y ^ 4 +
  34169743360 * y ^ 5 +
  48985449152 * y ^ 6 +
  46608536192 * y ^ 7 +
  26046649808 * y ^ 8 +
  4353192768 * y ^ 9 -
  3506415528 * y ^ 10 -
  623233648 * y ^ 11 +
  2320073300 * y ^ 12 +
  1944574760 * y ^ 13 +
  713222245 * y ^ 14 +
  138205862 * y ^ 15 +
  13259420 * y ^ 16 +
  441800 * y ^ 17

private lemma ratPosPoly17_pos {y : ℝ} (hy : 0 < y) : 0 < ratPosPoly17 y := by
  unfold ratPosPoly17
  have hy2 : 0 ≤ y ^ 2 := by positivity
  have hy3 : 0 ≤ y ^ 3 := by positivity
  have hy4 : 0 ≤ y ^ 4 := by positivity
  have hy5 : 0 ≤ y ^ 5 := by positivity
  have hy6 : 0 ≤ y ^ 6 := by positivity
  have hy7 : 0 ≤ y ^ 7 := by positivity
  have hy8 : 0 ≤ y ^ 8 := by positivity
  have hy9 : 0 < y ^ 9 := by positivity
  have hy12 : 0 ≤ y ^ 12 := by positivity
  have hy13 : 0 ≤ y ^ 13 := by positivity
  have hy14 : 0 ≤ y ^ 14 := by positivity
  have hy15 : 0 ≤ y ^ 15 := by positivity
  have hy16 : 0 ≤ y ^ 16 := by positivity
  have hy17 : 0 ≤ y ^ 17 := by positivity
  by_cases h1 : y ≤ 1
  · have h10 : y ^ 10 ≤ y ^ 9 := by
      have : y ^ 10 = y ^ 9 * y := by ring
      rw [this]
      nlinarith
    have h11 : y ^ 11 ≤ y ^ 9 := by
      have : y ^ 11 = y ^ 10 * y := by ring
      rw [this]
      nlinarith
    have hdom :
        0 < 4353192768 * y ^ 9 - 3506415528 * y ^ 10 - 623233648 * y ^ 11 := by
      nlinarith
    linarith
  · push Not at h1
    have hy10 : 0 < y ^ 10 := by positivity
    have hy11 : 0 < y ^ 11 := by positivity
    have h10_11 : y ^ 10 ≤ y ^ 11 := by
      have : y ^ 11 = y ^ 10 * y := by ring
      rw [this]
      nlinarith
    have h11_12 : y ^ 11 ≤ y ^ 12 := by
      have : y ^ 12 = y ^ 11 * y := by ring
      rw [this]
      nlinarith
    have h12_13 : y ^ 12 ≤ y ^ 13 := by
      have : y ^ 13 = y ^ 12 * y := by ring
      rw [this]
      nlinarith
    have hdom :
        0 < -3506415528 * y ^ 10 - 623233648 * y ^ 11 +
          2320073300 * y ^ 12 + 1944574760 * y ^ 13 := by
      nlinarith
    linarith

private lemma ratPos_poly_factorization (y : ℝ) :
    let u : ℝ := 1 + y
    let A : ℝ := 8 * u ^ 2 - 3 * y ^ 2
    let nh : ℝ := 16 * (3 * A * (u + y) - 16 * y * u ^ 2)
    let dh : ℝ := A * y * (u + y) * (3 * A - 4 * y * u)
    let b : ℝ := (A - 4 * y ^ 2) ^ 2 * u ^ 3
    let e : ℝ := (A - 4 * u ^ 2) * (A - 4 * y * u) * y ^ 3
    let ns : ℝ := A * (b + e)
    let ds : ℝ := (A * (u + y) - 8 * y * u ^ 2) * (b - e)
    (25 * nh * u ^ 3 - 12 * dh) ^ 2 * ds - ns * (25 * nh * u ^ 3 + 12 * dh) ^ 2 =
      32 * y * A * u * ratPosPoly17 y := by
  dsimp only [ratPosPoly17]
  ring

private lemma ratPosH_cleared {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let A := ratPosA x
    ratPosH x = (16 * (3 * A * (1 + x) - 16 * x)) / (A * x * (1 + x) * (3 * A - 4 * x)) := by
  dsimp only
  have hA : 5 < ratPosA x := by unfold ratPosA; nlinarith
  have h3A : 0 < 3 * ratPosA x - 4 * x := by linarith
  have hw3 : ratPosW x + 1 / 3 = (3 * ratPosA x - 4 * x) / (24 * x) := by
    unfold ratPosW ratPosS
    field_simp [ne_of_gt hx0]
    ring
  have hfrac : 1 + ratPosLowerT x / (ratPosW x + 1 / 3) =
      (3 * ratPosA x * (1 + x) - 16 * x) / (3 * ratPosA x - 4 * x) := by
    rw [hw3]
    unfold ratPosLowerT ratPosS
    have hxne : x ≠ 0 := ne_of_gt hx0
    have h3ne : 3 * ratPosA x - 4 * x ≠ 0 := ne_of_gt h3A
    rw [div_div_eq_mul_div, one_add_div h3ne]
    congr 1
    field_simp [hxne]
    ring
  unfold ratPosH
  rw [hfrac]
  unfold ratPosS
  field_simp [ne_of_gt hx0, ne_of_gt hA, ne_of_gt h3A, (by linarith : 1 + x ≠ 0)]
  ring

private lemma ratPosSigma_cleared {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let A := ratPosA x
    let b := (A - 4 * x ^ 2) ^ 2
    let e := (A - 4) * (A - 4 * x) * x ^ 3
    ratPosSigma x = (A * (1 - x) * (b + e)) / ((A * (1 + x) - 8 * x) * (b - e)) := by
  dsimp only
  have hA : 5 < ratPosA x := by unfold ratPosA; nlinarith
  have hA8 : ratPosA x < 8 := by unfold ratPosA; nlinarith
  have hwt_pos : 0 < ratPosW x + ratPosLowerT x := by
    unfold ratPosW ratPosLowerT ratPosS
    have : 0 < ratPosA x / 8 / x - 1 / 2 + (ratPosA x / 8 - 1 / 2) := by
      have h1 : 5 / 8 < ratPosA x / 8 / x := by
        rw [lt_div_iff₀ hx0]
        nlinarith
      linarith
    exact this
  have hwt1 : ratPosW x - ratPosLowerT x = ratPosA x * (1 - x) / (8 * x) := by
    unfold ratPosW ratPosLowerT ratPosS
    field_simp [ne_of_gt hx0]
    ring
  have hwt2 : ratPosW x + ratPosLowerT x = (ratPosA x * (1 + x) - 8 * x) / (8 * x) := by
    unfold ratPosW ratPosLowerT ratPosS
    field_simp [ne_of_gt hx0]
    ring
  have hfac1 : (ratPosW x - ratPosLowerT x) / (ratPosW x + ratPosLowerT x) =
      (ratPosA x * (1 - x)) / (ratPosA x * (1 + x) - 8 * x) := by
    rw [hwt1, hwt2]
    have hden : ratPosA x * (1 + x) - 8 * x ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hwt2
      linarith
    field_simp [ne_of_gt hx0, hden]
  have hT2 : ratPosUpperT x ^ 2 = (ratPosA x - 4 * x ^ 2) ^ 2 / (64 * x ^ 4) := by
    unfold ratPosUpperT ratPosS
    field_simp [ne_of_gt hx0]
    ring
  have htw : ratPosLowerT x * ratPosW x =
      ((ratPosA x - 4) * (ratPosA x - 4 * x) * x ^ 3) / (64 * x ^ 4) := by
    unfold ratPosLowerT ratPosW ratPosS
    field_simp [ne_of_gt hx0]
    ring
  have hT2_gt_tw : ratPosLowerT x * ratPosW x < ratPosUpperT x ^ 2 := by
    have ht_pos : 0 < ratPosLowerT x := by unfold ratPosLowerT ratPosS; linarith
    have hw_gt_t : ratPosLowerT x < ratPosW x := by
      have : 0 < ratPosW x - ratPosLowerT x := by rw [hwt1]; exact div_pos (by nlinarith) (by positivity)
      linarith
    have hT_gt_w : ratPosW x < ratPosUpperT x := by
      unfold ratPosW ratPosUpperT ratPosS
      have : ratPosA x / 8 / x < ratPosA x / 8 / x ^ 2 := by
        rw [div_lt_div_iff₀ hx0 (by positivity)]
        have hx2x : x ^ 2 < x := by nlinarith
        nlinarith
      linarith
    nlinarith
  have hbe_ne : (ratPosA x - 4 * x ^ 2) ^ 2 - (ratPosA x - 4) * (ratPosA x - 4 * x) * x ^ 3 ≠ 0 := by
    intro h0
    have hsub : ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x = 0 := by
      rw [hT2, htw, ← sub_div, h0, zero_div]
    linarith
  have hfac2 :
      (ratPosUpperT x ^ 2 + ratPosLowerT x * ratPosW x) /
        (ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x) =
      ((ratPosA x - 4 * x ^ 2) ^ 2 + (ratPosA x - 4) * (ratPosA x - 4 * x) * x ^ 3) /
        ((ratPosA x - 4 * x ^ 2) ^ 2 - (ratPosA x - 4) * (ratPosA x - 4 * x) * x ^ 3) := by
    rw [hT2, htw, ← add_div, ← sub_div]
    field_simp [ne_of_gt hx0, hbe_ne]
  unfold ratPosSigma
  rw [hfac1, hfac2, div_mul_div_comm]

theorem lemma_2_5_rat_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ratPosSigma x ∧
    ratPosSigma x < 1 ∧
    1 < ratPosH x ∧
    12 / 25 < ratPosH x * ((1 - Real.sqrt (ratPosSigma x)) / (1 + Real.sqrt (ratPosSigma x))) := by
  have hx2_pos : 0 < x ^ 2 := by positivity
  have hx2_lt_x : x ^ 2 < x := by nlinarith
  have hx2_lt1 : x ^ 2 < 1 := by nlinarith
  have hA_gt5 : 5 < ratPosA x := by
    unfold ratPosA
    nlinarith
  have hA_lt8 : ratPosA x < 8 := by
    unfold ratPosA
    nlinarith
  have hs_pos : 0 < ratPosS x := by
    unfold ratPosS
    linarith
  have hs_lt1 : ratPosS x < 1 := by
    unfold ratPosS
    linarith
  have ht_pos : 0 < ratPosLowerT x := by
    unfold ratPosLowerT ratPosS
    linarith
  have hwt : ratPosLowerT x < ratPosW x := by
    unfold ratPosLowerT ratPosW
    have : ratPosS x < ratPosS x / x := by
      rw [lt_div_iff₀ hx0]
      nlinarith
    linarith
  have hwT : ratPosW x < ratPosUpperT x := by
    unfold ratPosW ratPosUpperT
    have hdiv : ratPosS x / x < ratPosS x / x ^ 2 := by
      rw [div_lt_div_iff₀ hx0 hx2_pos]
      nlinarith
    linarith
  have hw_pos : 0 < ratPosW x := lt_trans ht_pos hwt
  have hT_pos : 0 < ratPosUpperT x := lt_trans hw_pos hwT
  have hT2_gt_tw : ratPosLowerT x * ratPosW x < ratPosUpperT x ^ 2 := by nlinarith
  have hT2_gt_w2 : ratPosW x ^ 2 < ratPosUpperT x ^ 2 := by nlinarith
  have hwt_pos : 0 < ratPosW x + ratPosLowerT x := by linarith
  have hT2_sub_pos : 0 < ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x := by linarith
  have hσ_pos : 0 < ratPosSigma x := by
    unfold ratPosSigma
    have h1 : 0 < (ratPosW x - ratPosLowerT x) / (ratPosW x + ratPosLowerT x) :=
      div_pos (by linarith) hwt_pos
    have h2 : 0 < (ratPosUpperT x ^ 2 + ratPosLowerT x * ratPosW x) /
        (ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x) :=
      div_pos (by nlinarith) hT2_sub_pos
    exact mul_pos h1 h2
  have hσ_lt1 : ratPosSigma x < 1 := by
    have h1 : ratPosW x + ratPosLowerT x ≠ 0 := ne_of_gt hwt_pos
    have h2 : ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x ≠ 0 := ne_of_gt hT2_sub_pos
    have hdiff :
        1 - ratPosSigma x =
          2 * ratPosLowerT x * (ratPosUpperT x ^ 2 - ratPosW x ^ 2) /
            ((ratPosW x + ratPosLowerT x) *
              (ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x)) := by
      unfold ratPosSigma
      rw [div_mul_div_comm, one_sub_div (mul_ne_zero h1 h2)]
      congr 1
      ring
    have hpos : 0 < 1 - ratPosSigma x := by
      rw [hdiff]
      exact div_pos (by nlinarith) (mul_pos hwt_pos hT2_sub_pos)
    linarith
  have hH_gt1 : 1 < ratPosH x := by
    unfold ratPosH
    have hden_pos : 0 < ratPosS x * x * (1 + x) := by positivity
    have hden_lt2 : ratPosS x * x * (1 + x) < 2 := by nlinarith
    have hfac1 : 1 < 2 / (ratPosS x * x * (1 + x)) := by
      rw [one_lt_div hden_pos]
      exact hden_lt2
    have hfac2 : 1 < 1 + ratPosLowerT x / (ratPosW x + 1 / 3) := by
      have : 0 < ratPosLowerT x / (ratPosW x + 1 / 3) := div_pos ht_pos (by linarith)
      linarith
    nlinarith
  -- Möbius substitution x = y / (1 + y)
  set y : ℝ := x / (1 - x)
  have h1mx : 0 < 1 - x := by linarith
  have hy : 0 < y := div_pos hx0 h1mx
  set u : ℝ := 1 + y
  have hu : 0 < u := by linarith
  have hx_eq : x = y / u := by
    dsimp [u, y]
    field_simp [ne_of_gt h1mx]
    ring
  set Ay : ℝ := 8 * u ^ 2 - 3 * y ^ 2
  set nhy : ℝ := 16 * (3 * Ay * (u + y) - 16 * y * u ^ 2)
  set dhy : ℝ := Ay * y * (u + y) * (3 * Ay - 4 * y * u)
  set by_ : ℝ := (Ay - 4 * y ^ 2) ^ 2 * u ^ 3
  set ey : ℝ := (Ay - 4 * u ^ 2) * (Ay - 4 * y * u) * y ^ 3
  set nsy : ℝ := Ay * (by_ + ey)
  set dsy : ℝ := (Ay * (u + y) - 8 * y * u ^ 2) * (by_ - ey)
  have hA_sub : ratPosA x = Ay / u ^ 2 := by
    unfold ratPosA
    rw [hx_eq]
    dsimp [Ay]
    field_simp [ne_of_gt hu]
  have hAy_pos : 0 < Ay := by
    dsimp [Ay, u]
    nlinarith
  have h3Ay_pos : 0 < 3 * Ay - 4 * y * u := by
    dsimp [Ay, u]
    nlinarith
  have hdhy_pos : 0 < dhy := by
    dsimp [dhy]
    positivity
  have hfac_ds1 : 0 < Ay * (u + y) - 8 * y * u ^ 2 := by
    dsimp [Ay, u]
    nlinarith
  have hbe_pos : 0 < by_ - ey := by
    have hrel :
        (by_ - ey) / (64 * y ^ 4 * u ^ 3) = ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x := by
      unfold ratPosUpperT ratPosLowerT ratPosW ratPosS
      rw [hA_sub, hx_eq]
      dsimp [by_, ey]
      field_simp [ne_of_gt hy, ne_of_gt hu]
      ring
    have hdiv_pos : 0 < (by_ - ey) / (64 * y ^ 4 * u ^ 3) := by
      rw [hrel]
      exact hT2_sub_pos
    have hden_pos : 0 < 64 * y ^ 4 * u ^ 3 := by positivity
    exact (div_pos_iff_of_pos_right hden_pos).mp hdiv_pos
  have hdsy_pos : 0 < dsy := mul_pos hfac_ds1 hbe_pos
  have hH_eq : ratPosH x = (nhy * u ^ 3) / dhy := by
    rw [ratPosH_cleared hx0 hx1]
    rw [hA_sub, hx_eq]
    dsimp only [nhy, dhy]
    have h1 : 1 + y / u = (u + y) / u := by field_simp [ne_of_gt hu]
    have h2 : 3 * (Ay / u ^ 2) - 4 * (y / u) = (3 * Ay - 4 * y * u) / u ^ 2 := by
      field_simp [ne_of_gt hu]
    rw [h1, h2]
    have hu_ne : u ≠ 0 := ne_of_gt hu
    have hy_ne : y ≠ 0 := ne_of_gt hy
    have hAy_ne : Ay ≠ 0 := ne_of_gt hAy_pos
    have h3Ay_ne : 3 * Ay - 4 * y * u ≠ 0 := ne_of_gt h3Ay_pos
    have huy_ne : u + y ≠ 0 := by positivity
    field_simp [hu_ne, hy_ne, hAy_ne, h3Ay_ne, huy_ne]
  have hσ_eq : ratPosSigma x = nsy / dsy := by
    rw [ratPosSigma_cleared hx0 hx1]
    rw [hA_sub, hx_eq]
    dsimp only [nsy, dsy, by_, ey]
    have h1mx_u : 1 - y / u = 1 / u := by
      dsimp only [u]
      field_simp [ne_of_gt hu]
      ring
    have h1px_u : 1 + y / u = (u + y) / u := by
      field_simp [ne_of_gt hu]
    have hb_u : (Ay / u ^ 2 - 4 * (y / u) ^ 2) ^ 2 = (Ay - 4 * y ^ 2) ^ 2 / u ^ 4 := by
      field_simp [ne_of_gt hu]
    have he_u :
        (Ay / u ^ 2 - 4) * (Ay / u ^ 2 - 4 * (y / u)) * (y / u) ^ 3 =
          ((Ay - 4 * u ^ 2) * (Ay - 4 * y * u) * y ^ 3) / u ^ 7 := by
      field_simp [ne_of_gt hu]
    have hnum_u :
        (Ay / u ^ 2 - 4 * (y / u) ^ 2) ^ 2 +
          (Ay / u ^ 2 - 4) * (Ay / u ^ 2 - 4 * (y / u)) * (y / u) ^ 3 =
        ((Ay - 4 * y ^ 2) ^ 2 * u ^ 3 + (Ay - 4 * u ^ 2) * (Ay - 4 * y * u) * y ^ 3) / u ^ 7 := by
      rw [hb_u, he_u]
      field_simp [ne_of_gt hu]
    have hden_u :
        (Ay / u ^ 2 - 4 * (y / u) ^ 2) ^ 2 -
          (Ay / u ^ 2 - 4) * (Ay / u ^ 2 - 4 * (y / u)) * (y / u) ^ 3 =
        ((Ay - 4 * y ^ 2) ^ 2 * u ^ 3 - (Ay - 4 * u ^ 2) * (Ay - 4 * y * u) * y ^ 3) / u ^ 7 := by
      rw [hb_u, he_u]
      field_simp [ne_of_gt hu]
    have hlin_u :
        Ay / u ^ 2 * (1 + y / u) - 8 * (y / u) = (Ay * (u + y) - 8 * y * u ^ 2) / u ^ 3 := by
      rw [h1px_u]
      field_simp [ne_of_gt hu]
    rw [h1mx_u, hnum_u, hden_u, hlin_u]
    field_simp [ne_of_gt hu, ne_of_gt hfac_ds1, ne_of_gt hbe_pos]
  have hpoly_pos :
      0 < (25 * nhy * u ^ 3 - 12 * dhy) ^ 2 * dsy - nsy * (25 * nhy * u ^ 3 + 12 * dhy) ^ 2 := by
    have hfac := ratPos_poly_factorization y
    dsimp only at hfac
    rw [hfac]
    have hP17 := ratPosPoly17_pos hy
    positivity
  have hsq :
      ratPosSigma x * (ratPosH x + 12 / 25) ^ 2 < (ratPosH x - 12 / 25) ^ 2 := by
    rw [hH_eq, hσ_eq]
    have hdiv :
        0 < ((nhy * u ^ 3 / dhy - 12 / 25) ^ 2 -
          (nsy / dsy) * (nhy * u ^ 3 / dhy + 12 / 25) ^ 2) := by
      have hid :
          (nhy * u ^ 3 / dhy - 12 / 25) ^ 2 -
            (nsy / dsy) * (nhy * u ^ 3 / dhy + 12 / 25) ^ 2 =
            ((25 * nhy * u ^ 3 - 12 * dhy) ^ 2 * dsy -
              nsy * (25 * nhy * u ^ 3 + 12 * dhy) ^ 2) / (625 * dhy ^ 2 * dsy) := by
        field_simp [ne_of_gt hdhy_pos, ne_of_gt hdsy_pos]
        ring
      rw [hid]
      exact div_pos hpoly_pos (by positivity)
    linarith only [hdiv]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (ratPosSigma x) := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt (ratPosSigma x) ^ 2 = ratPosSigma x :=
    Real.sq_sqrt (le_of_lt hσ_pos)
  have hlin : Real.sqrt (ratPosSigma x) * (ratPosH x + 12 / 25) < ratPosH x - 12 / 25 := by
    have hsq' : (Real.sqrt (ratPosSigma x) * (ratPosH x + 12 / 25)) ^ 2 <
        (ratPosH x - 12 / 25) ^ 2 := by
      rw [mul_pow, hsqrt_sq]
      exact hsq
    nlinarith only [hsq', hsqrt_nonneg, hH_gt1]
  have hmain :
      12 / 25 < ratPosH x * ((1 - Real.sqrt (ratPosSigma x)) / (1 + Real.sqrt (ratPosSigma x))) := by
    have hden : 0 < 1 + Real.sqrt (ratPosSigma x) := by linarith only [hsqrt_nonneg]
    rw [mul_div_assoc', lt_div_iff₀ hden]
    linarith only [hlin]
  exact ⟨hσ_pos, hσ_lt1, hH_gt1, hmain⟩

theorem thm_1_3_comparisonJ_identities (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let h := x ^ 2
    let s := ratPosS x
    let t := ratPosLowerT x
    let w := ratPosW x
    (∀ y : ℝ, (comparisonJ t (Complex.I * (y : ℂ))).re < 0) ∧
    (∀ z : ℂ, ‖z + (1 / 2 : ℂ)‖ = s → 0 ≤ z.re → z.re ≤ t →
      ‖z + (1 / 3 : ℂ)‖ ^ 2 * (comparisonJ t z).re =
        (z.re - t) * ((t - z.re) / 3 + 1 / 9) ∧
      (comparisonJ t z).re ≤ 0) ∧
    2 * comparisonJReal t w / (s ^ 2 * (1 - h)) = ratPosH x := by
  dsimp only
  have ht_pos : 0 < ratPosLowerT x := by
    unfold ratPosLowerT ratPosS ratPosA
    nlinarith
  have hs_eq : ratPosS x = ratPosLowerT x + 1 / 2 := by
    unfold ratPosLowerT
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro y
    unfold comparisonJ
    set u : ℂ := Complex.I * (y : ℂ) + (1 / 3 : ℂ)
    have hu_re : u.re = 1 / 3 := by
      simp [u]
    have hu_im : u.im = y := by
      simp [u]
    have hu_nsq : Complex.normSq u = 1 / 9 + y ^ 2 := by
      rw [Complex.normSq_apply, hu_re, hu_im]
      ring
    have hu_nsq_pos : 0 < Complex.normSq u := by
      rw [hu_nsq]
      positivity
    rw [Complex.sub_re, Complex.div_re]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, zero_div, add_zero, zero_sub]
    rw [hu_re]
    have hpos : 0 < ratPosLowerT x * (ratPosLowerT x + 1 / 3) * (1 / 3) / Complex.normSq u :=
      div_pos (by nlinarith) hu_nsq_pos
    linarith only [hpos]
  · intro z hz hre0 hret
    set t := ratPosLowerT x
    set s := ratPosS x
    set u : ℂ := z + (1 / 3 : ℂ)
    have hu_re : u.re = z.re + 1 / 3 := by simp [u]
    have hu_im : u.im = z.im := by simp [u]
    have hu_nsq_eq : Complex.normSq u = ‖u‖ ^ 2 := Complex.normSq_eq_norm_sq u
    have hu_nsq_pos : 0 < ‖u‖ ^ 2 := by
      rw [← hu_nsq_eq, Complex.normSq_apply, hu_re, hu_im]
      have h1 : 0 < (z.re + 1 / 3) * (z.re + 1 / 3) := by positivity
      have h2 : 0 ≤ z.im * z.im := mul_self_nonneg z.im
      linarith only [h1, h2]
    have hhalf_sq : (z.re + 1 / 2) ^ 2 + z.im ^ 2 = (t + 1 / 2) ^ 2 := by
      have h1 : Complex.normSq (z + (1 / 2 : ℂ)) = ‖z + (1 / 2 : ℂ)‖ ^ 2 :=
        Complex.normSq_eq_norm_sq _
      rw [hz, hs_eq] at h1
      rw [Complex.normSq_apply] at h1
      simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, zero_div, add_zero] at h1
      nlinarith only [h1]
    have hu_sq : ‖u‖ ^ 2 = t ^ 2 + t - z.re / 3 + 1 / 9 := by
      rw [← hu_nsq_eq, Complex.normSq_apply, hu_re, hu_im]
      nlinarith only [hhalf_sq]
    have hJre :
        (comparisonJ t z).re = z.re - t * (t + 1 / 3) * (z.re + 1 / 3) / ‖u‖ ^ 2 := by
      unfold comparisonJ
      rw [Complex.sub_re, Complex.div_re, hu_nsq_eq]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      rw [hu_re]
    have hid : ‖u‖ ^ 2 * (comparisonJ t z).re = (z.re - t) * ((t - z.re) / 3 + 1 / 9) := by
      rw [hJre]
      have hne : ‖u‖ ^ 2 ≠ 0 := ne_of_gt hu_nsq_pos
      calc
        ‖u‖ ^ 2 * (z.re - t * (t + 1 / 3) * (z.re + 1 / 3) / ‖u‖ ^ 2)
            = ‖u‖ ^ 2 * z.re - t * (t + 1 / 3) * (z.re + 1 / 3) := by
              rw [mul_sub, mul_div_cancel₀ _ hne]
        _ = (t ^ 2 + t - z.re / 3 + 1 / 9) * z.re - t * (t + 1 / 3) * (z.re + 1 / 3) := by
              rw [hu_sq]
        _ = (z.re - t) * ((t - z.re) / 3 + 1 / 9) := by ring
    refine ⟨hid, ?_⟩
    have hle : ‖u‖ ^ 2 * (comparisonJ t z).re ≤ 0 := by
      rw [hid]
      nlinarith only [hret]
    nlinarith only [hle, hu_nsq_pos]
  · set s := ratPosS x
    set t := ratPosLowerT x
    set w := ratPosW x
    have hs_pos : 0 < s := by
      dsimp only [s, ratPosS, ratPosA]
      nlinarith only [hx0, hx1]
    have hw_pos : 0 < w := by
      dsimp only [w, ratPosW]
      have : s < s / x := by
        rw [lt_div_iff₀ hx0]
        nlinarith only [hs_pos, hx1]
      have ht' : 0 < s - 1 / 2 := ht_pos
      linarith only [this, ht']
    have hw3_ne : w + 1 / 3 ≠ 0 := by linarith only [hw_pos]
    have hJ_fac : comparisonJReal t w = (w - t) * (1 + t / (w + 1 / 3)) := by
      unfold comparisonJReal
      field_simp [hw3_ne]
      ring
    have hwt : w - t = s * (1 - x) / x := by
      dsimp only [w, t, ratPosW, ratPosLowerT]
      field_simp [ne_of_gt hx0]
      ring
    rw [hJ_fac, hwt]
    unfold ratPosH
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hx_ne : x ≠ 0 := ne_of_gt hx0
    have h1mx : 1 - x ≠ 0 := by linarith only [hx1]
    have h1px : 1 + x ≠ 0 := by linarith only [hx0]
    have h1mx2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [h1mx2]
    change 2 * (s * (1 - x) / x * (1 + t / (w + 1 / 3))) / (s ^ 2 * ((1 - x) * (1 + x))) =
      2 / (s * x * (1 + x)) * (1 + t / (w + 1 / 3))
    field_simp [hs_ne, hx_ne, h1mx, h1px]

end DualSmale.Proofs
end
end


section

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/RightHalfPlaneTools.lean.
This version selects dependencies, reorganizes declarations and updates them for prover version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Complex Filter Metric Set Topology
open scoped Topology

def rightHalfPlane : Set ℂ :=
  {z : ℂ | 0 < z.re}

lemma isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

lemma norm_add_star_sq_sub_norm_sub_sq (a b : ℂ) :
    ‖a + star b‖ ^ 2 - ‖a - b‖ ^ 2 = 4 * a.re * b.re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma rhp_cayley_norm_lt_one {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    a + star b ≠ 0 ∧ ‖(a - b) / (a + star b)‖ < 1 := by
  have hne : a + star b ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
    linarith
  refine ⟨hne, ?_⟩
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  have hdiff := norm_add_star_sq_sub_norm_sub_sq a b
  have hpos : 0 < 4 * a.re * b.re := by positivity
  nlinarith [norm_nonneg (a - b), norm_nonneg (a + star b)]

lemma abs_re_sub_div_add_le_rhp_cayley {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    |a.re - b.re| / (a.re + b.re) ≤ ‖(a - b) / (a + star b)‖ := by
  have hne : a + star b ≠ 0 := (rhp_cayley_norm_lt_one ha hb).1
  have hden_pos : 0 < a.re + b.re := by linarith
  have hnorm_pos : 0 < ‖a + star b‖ := norm_pos_iff.mpr hne
  rw [norm_div, div_le_div_iff₀ hden_pos hnorm_pos]
  have hsq : (|a.re - b.re| * ‖a + star b‖) ^ 2 ≤ (‖a - b‖ * (a.re + b.re)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
    have hdiff : ‖a - b‖ ^ 2 * (a.re + b.re) ^ 2 - (a.re - b.re) ^ 2 * ‖a + star b‖ ^ 2 =
        4 * a.re * b.re * (a.im - b.im) ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hnn : 0 ≤ 4 * a.re * b.re * (a.im - b.im) ^ 2 := by positivity
    linarith
  have hL : 0 ≤ |a.re - b.re| * ‖a + star b‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hR : 0 ≤ ‖a - b‖ * (a.re + b.re) := mul_nonneg (norm_nonneg _) hden_pos.le
  nlinarith

theorem schwarz_pick_disk_to_rhp {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball 0 1))
    (hh_rhp : ∀ z ∈ ball 0 1, 0 < (h z).re)
    {z : ℂ} (hz : z ∈ ball 0 1) :
    |(h 0).re - (h z).re| / ((h 0).re + (h z).re) ≤ ‖z‖ := by
  have h0 : 0 < (h 0).re := hh_rhp 0 (mem_ball_self one_pos)
  have hz_re : 0 < (h z).re := hh_rhp z hz
  let g : ℂ → ℂ := fun w => (h w - h 0) / (h w + star (h 0))
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun w hw =>
    ((hh_diff w hw).sub (differentiableWithinAt_const _)).div
      ((hh_diff w hw).add (differentiableWithinAt_const _))
      (rhp_cayley_norm_lt_one (hh_rhp w hw) h0).1
  have hg_maps : MapsTo g (ball 0 1) (closedBall 0 1) := fun w hw =>
    mem_closedBall_zero_iff.mpr (rhp_cayley_norm_lt_one (hh_rhp w hw) h0).2.le
  have hg0 : g 0 = 0 := by simp [g]
  have hschwarz : ‖g z‖ ≤ ‖z‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hg_diff hg_maps hg0 (mem_ball_zero_iff.mp hz)
  have hlow := abs_re_sub_div_add_le_rhp_cayley hz_re h0
  rw [abs_sub_comm, add_comm (h z).re (h 0).re] at hlow
  exact hlow.trans hschwarz

set_option maxHeartbeats 1500000 in
theorem schwarz_pick_rhp {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F rightHalfPlane)
    (hF_rhp : ∀ z ∈ rightHalfPlane, 0 < (F z).re)
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    ‖(F z - F w) / (F z + star (F w))‖ ≤ ‖(z - w) / (z + star w)‖ := by
  let ψ : ℂ → ℂ := fun ζ => (w + star w * ζ) / (1 - ζ)
  have hψ_rhp : ∀ ζ ∈ ball 0 1, 0 < (ψ ζ).re := by
    intro ζ hζ
    have h1ζ : 1 - ζ ≠ 0 := by
      intro h0; have : ζ = 1 := (sub_eq_zero.mp h0).symm
      rw [this, mem_ball_zero_iff, norm_one] at hζ; linarith
    have hre_num : ((w + star w * ζ) * star (1 - ζ)).re = w.re * (1 - ‖ζ‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
      ring
    have hdiv_re : (ψ ζ).re = ((w + star w * ζ) * star (1 - ζ)).re / ‖1 - ζ‖ ^ 2 := by
      rw [show ψ ζ = (w + star w * ζ) / (1 - ζ) from rfl, Complex.div_re,
        ← Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hdiv_re, hre_num]
    have hζ1 : 0 < 1 - ‖ζ‖ ^ 2 := by
      have : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      nlinarith [norm_nonneg ζ]
    exact div_pos (mul_pos hw hζ1) (sq_pos_of_pos (norm_pos_iff.mpr h1ζ))
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := fun ζ hζ => by
    have h1ζ : 1 - ζ ≠ 0 := by
      intro h0; have : ζ = 1 := (sub_eq_zero.mp h0).symm
      rw [this, mem_ball_zero_iff, norm_one] at hζ; linarith
    exact ((differentiableWithinAt_const _).add
      ((differentiableWithinAt_const _).mul differentiableWithinAt_id)).div
      ((differentiableWithinAt_const _).sub differentiableWithinAt_id) h1ζ
  have hψ0 : ψ 0 = w := by simp [ψ]
  let ζ₀ : ℂ := (z - w) / (z + star w)
  have hζ₀_ball : ζ₀ ∈ ball 0 1 := mem_ball_zero_iff.mpr (rhp_cayley_norm_lt_one hz hw).2
  have hψζ₀ : ψ ζ₀ = z := by
    have hd : z + star w ≠ 0 := (rhp_cayley_norm_lt_one hz hw).1
    have h1ζ : 1 - ζ₀ ≠ 0 := by
      intro h0; have : ζ₀ = 1 := (sub_eq_zero.mp h0).symm
      rw [this, mem_ball_zero_iff, norm_one] at hζ₀_ball; linarith
    have hw_sum : w + star w ≠ 0 := by
      intro h0; have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre; linarith
    have hnum : w + star w * ζ₀ = z * (w + star w) / (z + star w) := by
      have h1 : w + star w * ((z - w) / (z + star w)) =
          (w * (z + star w) + star w * (z - w)) / (z + star w) := by
        rw [mul_div_assoc', add_div' _ _ _ hd]
      change w + star w * ((z - w) / (z + star w)) = _
      rw [h1]; congr 1; ring
    have hden : 1 - ζ₀ = (w + star w) / (z + star w) := by
      have h1 : 1 - (z - w) / (z + star w) = ((z + star w) - (z - w)) / (z + star w) :=
        one_sub_div hd
      change 1 - (z - w) / (z + star w) = _
      rw [h1]; congr 1; ring
    change (w + star w * ζ₀) / (1 - ζ₀) = z
    rw [hnum, hden, div_div_div_cancel_right₀ hd, mul_div_cancel_right₀ z hw_sum]
  let g : ℂ → ℂ := fun ζ => (F (ψ ζ) - F w) / (F (ψ ζ) + star (F w))
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun ζ hζ => by
    have hFψ : DifferentiableWithinAt ℂ (F ∘ ψ) (ball 0 1) ζ :=
      (hF_diff (ψ ζ) (hψ_rhp ζ hζ)).comp ζ (hψ_diff ζ hζ) (fun u hu => hψ_rhp u hu)
    exact (hFψ.sub (differentiableWithinAt_const _)).div
      (hFψ.add (differentiableWithinAt_const _))
      (rhp_cayley_norm_lt_one (hF_rhp (ψ ζ) (hψ_rhp ζ hζ)) (hF_rhp w hw)).1
  have hg_maps : MapsTo g (ball 0 1) (closedBall 0 1) := fun ζ hζ =>
    mem_closedBall_zero_iff.mpr (rhp_cayley_norm_lt_one (hF_rhp (ψ ζ) (hψ_rhp ζ hζ)) (hF_rhp w hw)).2.le
  have hg0 : g 0 = 0 := by simp [g, hψ0]
  have hle : ‖g ζ₀‖ ≤ ‖ζ₀‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hg_diff hg_maps hg0 (mem_ball_zero_iff.mp hζ₀_ball)
  change ‖(F (ψ ζ₀) - F w) / (F (ψ ζ₀) + star (F w))‖ ≤ ‖ζ₀‖ at hle
  rwa [hψζ₀] at hle

private lemma tendsto_const_div_ofReal_atTop (c : ℂ) :
    Tendsto (fun M : ℝ => c / (M : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun M : ℝ => ‖c‖ / M) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

theorem julia_lemma_rhp {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F rightHalfPlane)
    (hF_rhp : ∀ z ∈ rightHalfPlane, 0 < (F z).re)
    (hF_asymp : ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ‖F (M : ℂ) - (M : ℂ)‖ ≤ C)
    {z : ℂ} (hz : 0 < z.re) :
    z.re ≤ (F z).re := by
  rcases hF_asymp with ⟨C, hC⟩
  have hstep : ∀ M : ℝ, 1 ≤ M →
      (4 * z.re * M) / ‖z + (M : ℂ)‖ ^ 2 ≤
        (4 * (F z).re * (F (M : ℂ)).re) / ‖F z + star (F (M : ℂ))‖ ^ 2 := by
    intro M hM
    have hM_pos : 0 < ((M : ℂ)).re := by simpa using lt_of_lt_of_le one_pos hM
    have hsp := schwarz_pick_rhp hF_diff hF_rhp hz hM_pos
    have hne1 : F z + star (F (M : ℂ)) ≠ 0 :=
      (rhp_cayley_norm_lt_one (hF_rhp z hz) (hF_rhp (M : ℂ) hM_pos)).1
    have hne2 : z + star (M : ℂ) ≠ 0 := (rhp_cayley_norm_lt_one hz hM_pos).1
    have hsq : ‖F z - F (M : ℂ)‖ ^ 2 / ‖F z + star (F (M : ℂ))‖ ^ 2 ≤
        ‖z - (M : ℂ)‖ ^ 2 / ‖z + star (M : ℂ)‖ ^ 2 := by
      rw [norm_div, norm_div] at hsp
      have h1 : (‖F z - F (M : ℂ)‖ / ‖F z + star (F (M : ℂ))‖) ^ 2 ≤
          (‖z - (M : ℂ)‖ / ‖z + star (M : ℂ)‖) ^ 2 := by
        nlinarith [div_nonneg (norm_nonneg (F z - F (M : ℂ))) (norm_nonneg (F z + star (F (M : ℂ)))),
          div_nonneg (norm_nonneg (z - (M : ℂ))) (norm_nonneg (z + star (M : ℂ)))]
      simpa [div_pow] using h1
    have hid1 : 1 - ‖F z - F (M : ℂ)‖ ^ 2 / ‖F z + star (F (M : ℂ))‖ ^ 2 =
        4 * (F z).re * (F (M : ℂ)).re / ‖F z + star (F (M : ℂ))‖ ^ 2 := by
      have hd : ‖F z + star (F (M : ℂ))‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hne1)).ne'
      rw [one_sub_div hd, norm_add_star_sq_sub_norm_sub_sq]
    have hid2 : 1 - ‖z - (M : ℂ)‖ ^ 2 / ‖z + star (M : ℂ)‖ ^ 2 =
        4 * z.re * M / ‖z + (M : ℂ)‖ ^ 2 := by
      have hd : ‖z + star (M : ℂ)‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hne2)).ne'
      rw [one_sub_div hd, norm_add_star_sq_sub_norm_sub_sq]
      simp
    linarith
  have hlimL : Tendsto (fun M : ℝ => M * ((4 * z.re * M) / ‖z + (M : ℂ)‖ ^ 2)) atTop (𝓝 (4 * z.re)) := by
    have hnorm : Tendsto (fun M : ℝ => ‖z / (M : ℂ) + 1‖ ^ 2) atTop (𝓝 1) := by
      have h0 : Tendsto (fun M : ℝ => z / (M : ℂ)) atTop (𝓝 0) := tendsto_const_div_ofReal_atTop z
      have h1 : Tendsto (fun M : ℝ => z / (M : ℂ) + 1) atTop (𝓝 1) := by
        simpa using h0.add tendsto_const_nhds
      simpa using ((continuous_norm.tendsto _).comp h1).pow 2
    have hdiv : Tendsto (fun M : ℝ => (4 * z.re) / ‖z / (M : ℂ) + 1‖ ^ 2) atTop (𝓝 (4 * z.re)) := by
      have h1 := (tendsto_const_nhds (x := 4 * z.re)).div hnorm (by norm_num : (1 : ℝ) ≠ 0)
      rwa [div_one] at h1
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
    have hM0 : M ≠ 0 := by linarith
    have hMc0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0
    have hfac : ‖z + (M : ℂ)‖ = M * ‖z / (M : ℂ) + 1‖ := by
      have : z + (M : ℂ) = (M : ℂ) * (z / (M : ℂ) + 1) := by field_simp [hMc0]
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hfac, mul_pow]
    field_simp [hM0]
  have hlimR : Tendsto (fun M : ℝ => M * ((4 * (F z).re * (F (M : ℂ)).re) / ‖F z + star (F (M : ℂ))‖ ^ 2))
      atTop (𝓝 (4 * (F z).re)) := by
    have herr : Tendsto (fun M : ℝ => (F (M : ℂ) - (M : ℂ)) / (M : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hC0 : Tendsto (fun M : ℝ => max C 0 / M) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hC0
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_right ((hC M hM).trans (le_max_left C 0)) (by linarith)
    have hFM_div : Tendsto (fun M : ℝ => F (M : ℂ) / (M : ℂ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun M : ℝ => (F (M : ℂ) - (M : ℂ)) / (M : ℂ) + 1) atTop (𝓝 1) := by
        simpa using herr.add tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
      have hMc0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [hMc0]; ring
    have hre_div : Tendsto (fun M : ℝ => (F (M : ℂ)).re / M) atTop (𝓝 1) := by
      have h1 := (Complex.continuous_re.tendsto _).comp hFM_div
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M _
      simp [Complex.div_ofReal_re]
    have hden_div : Tendsto (fun M : ℝ => ‖F z / (M : ℂ) + star (F (M : ℂ) / (M : ℂ))‖ ^ 2) atTop (𝓝 1) := by
      have hFz0 : Tendsto (fun M : ℝ => F z / (M : ℂ)) atTop (𝓝 0) := tendsto_const_div_ofReal_atTop (F z)
      have hstar : Tendsto (fun M : ℝ => star (F (M : ℂ) / (M : ℂ))) atTop (𝓝 (1 : ℂ)) := by
        have h1 := (continuous_star.tendsto (1 : ℂ)).comp hFM_div
        simpa [Function.comp_def] using h1
      have hsum : Tendsto (fun M : ℝ => F z / (M : ℂ) + star (F (M : ℂ) / (M : ℂ))) atTop (𝓝 (1 : ℂ)) := by
        simpa using hFz0.add hstar
      simpa using ((continuous_norm.tendsto (1 : ℂ)).comp hsum).pow 2
    have hquot : Tendsto (fun M : ℝ => (4 * (F z).re * ((F (M : ℂ)).re / M)) /
        ‖F z / (M : ℂ) + star (F (M : ℂ) / (M : ℂ))‖ ^ 2) atTop (𝓝 (4 * (F z).re)) := by
      have hnum : Tendsto (fun M : ℝ => 4 * (F z).re * ((F (M : ℂ)).re / M)) atTop (𝓝 (4 * (F z).re)) := by
        simpa using (tendsto_const_nhds (x := 4 * (F z).re)).mul hre_div
      have hdiv := hnum.div hden_div (by norm_num : (1 : ℝ) ≠ 0)
      rwa [div_one] at hdiv
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
    have hM0 : M ≠ 0 := by linarith
    have hMc0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0
    have hfac : ‖F z + star (F (M : ℂ))‖ = M * ‖F z / (M : ℂ) + star (F (M : ℂ) / (M : ℂ))‖ := by
      have hstar_div : star (F (M : ℂ) / (M : ℂ)) = star (F (M : ℂ)) / (M : ℂ) := by
        simp
      have : F z + star (F (M : ℂ)) = (M : ℂ) * (F z / (M : ℂ) + star (F (M : ℂ) / (M : ℂ))) := by
        rw [hstar_div]; field_simp [hMc0]
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hfac, mul_pow]
    field_simp [hM0]
  have hle : 4 * z.re ≤ 4 * (F z).re :=
    le_of_tendsto_of_tendsto hlimL hlimR
      (Filter.eventually_ge_atTop (1 : ℝ) |>.mono fun M hM =>
        mul_le_mul_of_nonneg_left (hstep M hM) (by linarith))
  linarith

lemma sq_add_pos_mem_slitPlane {z : ℂ} {c : ℝ} (hz : 0 < z.re) (hc : 0 < c) :
    z ^ 2 + (c : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re, him, mul_zero, sub_zero]
    positivity
  · right
    simp only [Complex.add_im, sq, Complex.mul_im, Complex.ofReal_im, add_zero]
    have h2 : z.re * z.im + z.im * z.re = 2 * z.re * z.im := by ring
    rw [h2]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hz.ne') him

def comparisonG (t : ℝ) (u : ℂ) : ℂ :=
  ((u - (1 / 3 : ℂ)) +
    Complex.exp (Complex.log ((u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2)) / 2

set_option maxHeartbeats 1500000 in
theorem comparisonG_properties {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let s := ratPosS x
    let t := ratPosLowerT x
    let w := ratPosW x
    DifferentiableOn ℂ (comparisonG t) rightHalfPlane ∧
    (∀ u ∈ rightHalfPlane, comparisonJ t (comparisonG t u) = u) ∧
    (∀ u ∈ rightHalfPlane, 0 < (comparisonG t u).re ∧ s < ‖comparisonG t u + (1 / 2 : ℂ)‖) ∧
    (∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ‖comparisonG t (M : ℂ) - (M : ℂ)‖ ≤ C) ∧
    comparisonG t (comparisonJReal t w : ℂ) = (w : ℂ) := by
  intro s t w
  have ht_pos : 0 < t := by
    dsimp [t, ratPosLowerT, ratPosS, ratPosA]; nlinarith
  have hc_pos : 0 < 4 * t * (t + 1 / 3) := by positivity
  have hone3_re : ((1 / 3 : ℂ)).re = 1 / 3 := by norm_num
  have hone2_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have hadd13_re : ∀ u : ℂ, (u + (1 / 3 : ℂ)).re = u.re + 1 / 3 := fun u => by
    rw [Complex.add_re, hone3_re]
  have hadd12_re : ∀ u : ℂ, (u + (1 / 2 : ℂ)).re = u.re + 1 / 2 := fun u => by
    rw [Complex.add_re, hone2_re]
  have hslit : ∀ u ∈ rightHalfPlane,
      (u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) ∈ Complex.slitPlane := fun u hu =>
    sq_add_pos_mem_slitPlane (by rw [hadd13_re]; linarith [show 0 < u.re from hu]) hc_pos
  have hsq_root : ∀ u ∈ rightHalfPlane,
      Complex.exp (Complex.log ((u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2) ^ 2 =
        (u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) := by
    intro u hu
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (Complex.slitPlane_ne_zero (hslit u hu))]
  have hroot_gt_a : ∀ u ∈ rightHalfPlane,
      let r := Complex.exp (Complex.log ((u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2)
      0 < r.re ∧ (u + (1 / 3 : ℂ)).re < r.re := by
    intro u hu r
    set D : ℂ := (u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)
    have hD_slit : D ∈ Complex.slitPlane := hslit u hu
    have hr_re : 0 < r.re := by
      have harg_lt : Complex.arg D < Real.pi := by
        refine lt_of_le_of_ne (Complex.arg_le_pi D) fun heq => ?_
        have hneg := Complex.arg_eq_pi_iff.mp heq
        rcases Complex.mem_slitPlane_iff.mp hD_slit with hre | him
        · linarith [hneg.1]
        · exact him hneg.2
      rw [show r = Complex.exp (Complex.log D / 2) from rfl, Complex.exp_re]
      have him : (Complex.log D / 2).im = Complex.arg D / 2 := by simp [Complex.log_im]
      rw [him]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg D], by linarith⟩)
    set a : ℂ := u + (1 / 3 : ℂ)
    have hr_sq : r ^ 2 = a ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) := hsq_root u hu
    have ha : 0 < a.re := by rw [show a.re = u.re + 1 / 3 from hadd13_re u]; linarith [show 0 < u.re from hu]
    have hre_eq : r.re ^ 2 - r.im ^ 2 = a.re ^ 2 - a.im ^ 2 + 4 * t * (t + 1 / 3) := by
      have h := congrArg Complex.re hr_sq
      simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re] at h
      linarith
    have him_eq : r.re * r.im = a.re * a.im := by
      have h := congrArg Complex.im hr_sq
      simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, add_zero] at h
      linarith
    have hfact : (r.re ^ 2 - a.re ^ 2) * (r.re ^ 2 + a.im ^ 2) =
        4 * t * (t + 1 / 3) * r.re ^ 2 := by
      linear_combination r.re ^ 2 * hre_eq + (r.re * r.im + a.re * a.im) * him_eq
    have hpos_lhs : 0 < r.re ^ 2 - a.re ^ 2 := by
      have hden_pos : 0 < r.re ^ 2 + a.im ^ 2 := by positivity
      have hrhs_pos : 0 < 4 * t * (t + 1 / 3) * r.re ^ 2 := by positivity
      by_contra hle; push Not at hle
      have : (r.re ^ 2 - a.re ^ 2) * (r.re ^ 2 + a.im ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hden_pos.le
      linarith
    exact ⟨hr_re, by nlinarith⟩
  have hG_re_gt : ∀ u ∈ rightHalfPlane, u.re < (comparisonG t u).re := by
    intro u hu
    have hr := (hroot_gt_a u hu).2
    have hG_re : (comparisonG t u).re =
        (u.re - 1 / 3 + (Complex.exp (Complex.log ((u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2)).re) / 2 := by
      dsimp [comparisonG]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.add_re, Complex.sub_re, hone3_re]
    rw [hG_re]
    rw [hadd13_re] at hr
    linarith
  have hG_re_pos : ∀ u ∈ rightHalfPlane, 0 < (comparisonG t u).re := fun u hu =>
    lt_trans hu (hG_re_gt u hu)
  have hG_inv : ∀ u ∈ rightHalfPlane, comparisonJ t (comparisonG t u) = u := by
    intro u hu
    set r : ℂ := Complex.exp (Complex.log ((u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2)
    have hG13_ne : comparisonG t u + (1 / 3 : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [hadd13_re, Complex.zero_re] at hre
      linarith [hG_re_pos u hu]
    have hr_sq : r ^ 2 = (u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) := hsq_root u hu
    have hG13 : comparisonG t u + (1 / 3 : ℂ) = (u + (1 / 3 : ℂ) + r) / 2 := by
      simp [comparisonG, r]; ring
    have hsub : comparisonG t u - u = (r - (u + (1 / 3 : ℂ))) / 2 := by
      simp [comparisonG, r]; ring
    have hden_ne : u + (1 / 3 : ℂ) + r ≠ 0 := by
      intro h0; apply hG13_ne; rw [hG13, h0, zero_div]
    dsimp [comparisonJ]
    rw [hG13]
    change (u - 1 / 3 + r) / 2 - ((t * (t + 1 / 3) : ℝ) : ℂ) / ((u + 1 / 3 + r) / 2) = u
    have h4t : ((4 * t * (t + 1 / 3) : ℝ) : ℂ) = 4 * ((t * (t + 1 / 3) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h4t] at hr_sq
    apply mul_right_cancel₀ hden_ne
    rw [sub_mul, div_div_eq_mul_div, div_mul_cancel₀ _ hden_ne]
    linear_combination (1 / 2 : ℂ) * hr_sq
  have hG_diff : DifferentiableOn ℂ (comparisonG t) rightHalfPlane := by
    intro u hu
    have hD_diff : DifferentiableAt ℂ
        (fun v => (v + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) u := by fun_prop
    have hlog_diff : DifferentiableAt ℂ
        (fun v => Complex.log ((v + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ))) u := by
      have h1 := ((Complex.hasDerivAt_log (hslit u hu)).comp u hD_diff.hasDerivAt).differentiableAt
      exact h1
    have hexp_diff : DifferentiableAt ℂ
        (fun v => Complex.exp (Complex.log ((v + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2)) u :=
      (hlog_diff.div_const 2).cexp
    exact ((((differentiableAt_id.sub (differentiableAt_const _)).add hexp_diff).div_const 2)).differentiableWithinAt
  have hG_norm_gt : ∀ u ∈ rightHalfPlane, s < ‖comparisonG t u + (1 / 2 : ℂ)‖ := by
    intro u hu
    have hs_eq : s = t + 1 / 2 := by dsimp [s, t, ratPosLowerT]; ring
    have hne_s : ∀ v ∈ rightHalfPlane, ‖comparisonG t v + (1 / 2 : ℂ)‖ ≠ s := by
      intro v hv heq
      set z := comparisonG t v
      have hz_re : 0 < z.re := hG_re_pos v hv
      have hz_le_t : z.re ≤ t := by
        have h1 : z.re + 1 / 2 ≤ ‖z + (1 / 2 : ℂ)‖ := by
          rw [← hadd12_re]; exact Complex.re_le_norm (z + (1 / 2 : ℂ))
        linarith
      have hJ_le := ((thm_1_3_comparisonJ_identities x hx0 hx1).2.1 z heq hz_re.le hz_le_t).2
      rw [hG_inv v hv] at hJ_le
      linarith [show 0 < v.re from hv]
    by_contra hle
    push Not at hle
    have hlt : ‖comparisonG t u + (1 / 2 : ℂ)‖ < s := lt_of_le_of_ne hle (hne_s u hu)
    let τ : ℝ := 2 * t + 2
    have hτ_pos : 0 < τ := by positivity
    have huτ : u + (τ : ℂ) ∈ rightHalfPlane := by
      change 0 < (u + (τ : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [show 0 < u.re from hu]
    have hgt : s < ‖comparisonG t (u + (τ : ℂ)) + (1 / 2 : ℂ)‖ := by
      have hG_re : (u + (τ : ℂ)).re < (comparisonG t (u + (τ : ℂ))).re := hG_re_gt _ huτ
      have hre_le : (comparisonG t (u + (τ : ℂ))).re + 1 / 2 ≤ ‖comparisonG t (u + (τ : ℂ)) + (1 / 2 : ℂ)‖ := by
        rw [← hadd12_re]; exact Complex.re_le_norm _
      have huτ_re : (u + (τ : ℂ)).re = u.re + τ := by rw [Complex.add_re, Complex.ofReal_re]
      linarith [show 0 < u.re from hu]
    have hcont_ray : ContinuousOn (fun a : ℝ => ‖comparisonG t (u + (a : ℂ)) + (1 / 2 : ℂ)‖) (Icc 0 τ) := by
      refine continuous_norm.comp_continuousOn ?_
      refine (hG_diff.continuousOn.comp (continuous_const.add Complex.continuous_ofReal).continuousOn ?_).add continuousOn_const
      intro a ha
      change 0 < (u + (a : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [show 0 < u.re from hu, ha.1]
    obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc hτ_pos.le hcont_ray
      ⟨by simpa using hlt.le, hgt.le⟩
    have hua : u + (a : ℂ) ∈ rightHalfPlane := by
      change 0 < (u + (a : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [show 0 < u.re from hu, ha_mem.1]
    exact hne_s (u + (a : ℂ)) hua ha_eq
  have hG_asymp : ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ‖comparisonG t (M : ℂ) - (M : ℂ)‖ ≤ C := by
    refine ⟨4 * t * (t + 1 / 3), fun M hM => ?_⟩
    have hD_pos : 0 < (M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3) := by positivity
    have h13c : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
    have hroot_real :
        Complex.exp (Complex.log (((M : ℂ) + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2) =
          (Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) : ℂ) := by
      have h1 : ((M : ℂ) + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) =
          (((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3) : ℝ) : ℂ) := by rw [h13c]; push_cast; ring
      rw [h1, ← Complex.ofReal_log hD_pos.le]
      have h2 : ((Real.log ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) : ℂ) / 2) =
          ((Real.log ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, ← Complex.ofReal_exp]
      congr 1
      rw [show Real.log ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) / 2 =
          Real.log ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) * (1 / 2) by ring,
        ← Real.rpow_def_of_pos hD_pos, ← Real.sqrt_eq_rpow]
    have hdiff_real : comparisonG t (M : ℂ) - (M : ℂ) =
        (((Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) - (M + 1 / 3)) / 2 : ℝ) : ℂ) := by
      dsimp [comparisonG]; rw [hroot_real, h13c]; push_cast; ring
    rw [hdiff_real, Complex.norm_real, Real.norm_eq_abs]
    have hge : M + 1 / 3 ≤ Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) := by
      calc M + 1 / 3 = Real.sqrt ((M + 1 / 3) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) := Real.sqrt_le_sqrt (by linarith)
    have hrat : Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) - (M + 1 / 3) =
        4 * t * (t + 1 / 3) / (Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) + (M + 1 / 3)) := by
      have hden : 0 < Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) + (M + 1 / 3) := by positivity
      rw [eq_div_iff hden.ne']
      have hsq := Real.sq_sqrt hD_pos.le
      nlinarith
    rw [abs_of_nonneg (by linarith), hrat]
    have hden_ge : 1 ≤ Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) + (M + 1 / 3) := by
      have hsq_nn : 0 ≤ Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) := Real.sqrt_nonneg _
      linarith
    have hdiv_le : 4 * t * (t + 1 / 3) / (Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) + (M + 1 / 3)) ≤
        4 * t * (t + 1 / 3) := div_le_self hc_pos.le hden_ge
    linarith
  have hG_w : comparisonG t (comparisonJReal t w : ℂ) = (w : ℂ) := by
    have hw_gt_t : t < w := by
      dsimp [t, w, ratPosLowerT, ratPosW, ratPosS, ratPosA]
      have hs_pos : 0 < (8 - 3 * x ^ 2) / 8 := by nlinarith
      have : (8 - 3 * x ^ 2) / 8 < ((8 - 3 * x ^ 2) / 8) / x := by
        rw [lt_div_iff₀ hx0]; nlinarith
      linarith
    have hw13_pos : 0 < w + 1 / 3 := by linarith
    have hD_eq : (comparisonJReal t w + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3) =
        (w + 1 / 3 + t * (t + 1 / 3) / (w + 1 / 3)) ^ 2 := by
      have halg : ∀ b c : ℝ, b ≠ 0 → (b - c / b) ^ 2 + 4 * c = (b + c / b) ^ 2 := by
        intro b c hb; field_simp [hb]; ring
      have h1 := halg (w + 1 / 3) (t * (t + 1 / 3)) hw13_pos.ne'
      have hL : comparisonJReal t w + 1 / 3 = (w + 1 / 3) - t * (t + 1 / 3) / (w + 1 / 3) := by
        dsimp [comparisonJReal]; ring
      rw [hL]
      linarith
    have hpos_sum : 0 < w + 1 / 3 + t * (t + 1 / 3) / (w + 1 / 3) := by positivity
    have hD_pos : 0 < (comparisonJReal t w + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3) := by
      rw [hD_eq]; positivity
    have h13c : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
    have hroot_real :
        Complex.exp (Complex.log (((comparisonJReal t w : ℂ) + (1 / 3 : ℂ)) ^ 2 +
            ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2) =
          ((w + 1 / 3 + t * (t + 1 / 3) / (w + 1 / 3) : ℝ) : ℂ) := by
      have h1 : ((comparisonJReal t w : ℂ) + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) =
          (((comparisonJReal t w + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3) : ℝ) : ℂ) := by
        rw [h13c]; push_cast; ring
      rw [h1, ← Complex.ofReal_log hD_pos.le]
      have h2 : ((Real.log ((comparisonJReal t w + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) : ℂ) / 2) =
          ((Real.log ((comparisonJReal t w + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h2, ← Complex.ofReal_exp]
      congr 1
      rw [hD_eq, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        Real.exp_log hpos_sum]
    dsimp [comparisonG]
    rw [hroot_real]
    dsimp [comparisonJReal]
    rw [h13c]
    push_cast; ring
  exact ⟨hG_diff, hG_inv, fun u hu => ⟨hG_re_pos u hu, hG_norm_gt u hu⟩, hG_asymp, hG_w⟩

end DualSmale.Proofs
end
end
