import Conjectures.Goldbach.Anon03Single.AsIDefs

open Finset Filter
noncomputable section
namespace ASingle.TI

-- Adapted from Goldbach-Proofs, CuTypicalCore.lean and
-- ChowlaTypicalLiouvilleCancellation.lean (Apache-2.0).
private lemma log_floor_exp_ge {u : ℝ} (hu : 2 ≤ u) :
    (1 / 2 : ℝ) * u ≤ Real.log (⌊Real.exp u⌋₊ : ℝ) := by
  have h : Real.exp u ≤ 2 * (⌊Real.exp u⌋₊ : ℝ) := by
    linarith only [Nat.lt_floor_add_one (Real.exp u), Real.add_one_le_exp u, hu]
  have hpos : (0 : ℝ) < (⌊Real.exp u⌋₊ : ℝ) := by linarith only [h, Real.exp_pos u]
  have hlog := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_mul (by norm_num) hpos.ne'] at hlog
  linarith only [hlog, Real.log_two_lt_d9, hu]

lemma smooth_tail {ε A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ Y : ℕ,
      (((Icc 1 Y).filter (fun n => Cut ε H ≤ ChowlaCore.smoothPart (Zed ε H) n)).card : ℝ) ≤
        (Y : ℝ) / (Real.log H) ^ A := by
  obtain ⟨L₀, hL₀, hpoly⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 1 + A) (α := A) (c := 1/8) (β := 1/2) (by positivity) (by norm_num) (by norm_num)
  have hl : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl' := (tendsto_rpow_atTop (show 0 < ε / 16 by positivity)).comp hl
  filter_upwards [hl.eventually_ge_atTop L₀, hl'.eventually_ge_atTop 200] with H hH heps
  intro Y
  let L := Real.log (H : ℝ)
  let z := Zed ε H
  let S := Cut ε H
  change L₀ ≤ L at hH
  change 200 ≤ L ^ (ε / 16) at heps
  have hL1 : 1 ≤ L := by linarith only [hL₀, hH]
  have hLpos := zero_lt_one.trans_le hL1
  have hu : 200 ≤ L ^ (1 / 2 - ε / 16) :=
    heps.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [he1]))
  have hv : 200 ≤ L ^ (1 - ε / 16) :=
    hu.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hz8 : 8 ≤ z := by
    change 8 ≤ ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
    refine Nat.le_floor ?_
    norm_num only [Nat.cast_ofNat]
    linarith only [hu, Real.add_one_le_exp (L ^ (1 / 2 - ε / 16))]
  have hS1 : 1 ≤ S := by
    change 1 ≤ ⌊Real.exp (L ^ (1 - ε / 16))⌋₊
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogz_le : Real.log (z : ℝ) ≤ L ^ (1 / 2 - ε / 16) := by
    have h1 : (z : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := Nat.floor_le (Real.exp_nonneg _)
    exact (Real.log_le_log (Nat.cast_pos.mpr (by omega)) h1).trans_eq (Real.log_exp _)
  have hlogS : (1 / 2 : ℝ) * L ^ (1 - ε / 16) ≤ Real.log (S : ℝ) :=
    log_floor_exp_ge (by linarith only [hv] : 2 ≤ L ^ (1 - ε / 16))
  have hdiv : (1 / 4 : ℝ) * L ^ (1 / 2 : ℝ) ≤ Real.log (S : ℝ) / (2 * Real.log (z : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (1 / 4 : ℝ) * L ^ (1 / 2 : ℝ) * (2 * L ^ (1 / 2 - ε / 16)) := by gcongr
      _ = (1 / 2 : ℝ) * (L ^ (1 / 2 : ℝ) * L ^ (1 / 2 - ε / 16)) := by ring
      _ = (1 / 2 : ℝ) * L ^ (1 - ε / 16) := by
        rw [← Real.rpow_add hLpos, show 1 / 2 + (1 / 2 - ε / 16) = 1 - ε / 16 by ring]
      _ ≤ _ := hlogS
  have h6z : 6 + 6 * Real.log (z : ℝ) ≤ (1 / 8 : ℝ) * L ^ (1 / 2 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left heps (Real.rpow_nonneg hLpos.le (1 / 2 - ε / 16))
    rw [← Real.rpow_add hLpos, show (1 / 2 - ε / 16) + ε / 16 = 1 / 2 by ring] at hmul
    linarith only [hmul, hu, hlogz_le]
  have hterm : (S : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) * Real.exp (6 + 6 * Real.log (z : ℝ)) ≤
      1 / L ^ A := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hS1), ← Real.exp_add]
    refine le_trans ?_ (show Real.exp (-((1 / 8 : ℝ) * L ^ (1 / 2 : ℝ))) ≤ 1 / L ^ A from ?_)
    · rw [Real.exp_le_exp, mul_neg, ← mul_div_assoc, mul_one]
      linarith only [hdiv, h6z]
    · rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _)
        ((le_mul_of_one_le_left (by positivity) (by linarith only [hA])).trans (hpoly L hH))
  refine (ChowlaCore.card_large_smoothPart_le z S Y hz8 hS1).trans ?_
  rw [mul_assoc]
  simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg Y)

end ASingle.TI
end
