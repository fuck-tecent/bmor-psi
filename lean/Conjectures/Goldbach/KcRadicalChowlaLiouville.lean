import Mathlib
import Conjectures.Goldbach.ChowlaReflectedExceptionalPairs
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

namespace ChowlaLiouvilleTop
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section

private lemma kcl_log_one_add_ge_half {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    κ / 2 ≤ Real.log (1 + κ) := by
  have h1 : 1 - (1 + κ)⁻¹ ≤ Real.log (1 + κ) := Real.one_sub_inv_le_log_of_pos (by linarith)
  have h2 : κ / 2 ≤ 1 - (1 + κ)⁻¹ := by
    have hpos : 0 < 1 + κ := by linarith
    have heq : 1 - (1 + κ)⁻¹ = κ / (1 + κ) := by field_simp [hpos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_left hκ0.le hpos (by linarith)
  linarith

set_option maxHeartbeats 4000000 in
lemma kcl_typical_all :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
        ∀ b : Bool,
          |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ (b = true → ¬ typ n)),
            (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)| ≤
            C * (H : ℝ) / L ^ A := by
  intro ε hε0 hε1 A hA
  -- Step 0: Derive GRH (q7f (1/2)) from New.grh
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun Q _ χ z _ hpos hlt hzero =>
    (New.zeros_on_line New.grh Q χ z hpos hlt hzero).le
  -- Step 1: Non-circular exponent hierarchy
  let A_eff : ℝ := max A 10
  have hA_le : A ≤ A_eff := le_max_left _ _
  have hAeff10 : 10 ≤ A_eff := le_max_right _ _
  let C_beta : ℝ := A_eff + 15
  let A_box : ℝ := 2 * C_beta + 2 * A_eff + 30
  let A_pos : ℝ := 2 * A_box + 2 * A_eff + 40
  let A_t : ℝ := A_eff + 15
  -- Step 2: Obtain k, A0, and module thresholds in exact non-circular order
  obtain ⟨k, hk1, A0, hA0_ge1, H₀_min, _, hMin_all⟩ :=
    ChowlaMinor.minor_arc_chowla_bound (ε := ε) (A_pos := A_pos) (C_alpha := 1) (C_beta := C_beta)
      hε0 hε1 (by dsimp [A_pos, A_box, C_beta]; linarith) zero_le_one (by dsimp [C_beta]; linarith)
  obtain ⟨H₀_maj, _, hMaj_all⟩ :=
    ChowlaMajor.major_arc_chowla_bound hGRH (ε := ε) (A0 := A0) (C_beta := C_beta) (A_maj := A_pos)
      hε0 hε1 hA0_ge1 (by dsimp [C_beta]; linarith) (by dsimp [A_pos, A_box, C_beta]; linarith) hk1
  obtain ⟨H₀_tI, _, hTypeI_all⟩ :=
    ChowlaLiouvilleTypeI.typeI_phiJ_liouville_bound hGRH (ε := ε) (A_t := A_t) hε0 hε1 (by dsimp [A_t]; linarith) k
  obtain ⟨H_m, _, hMertens_all⟩ := ChowlaPoolTypeI.poolH_mertens hGRH hε0
  -- Step 3: Exponential-beats-polynomial thresholds for L = log H
  obtain ⟨L_e1, _, hLe1⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 10 ^ 6 * ((k : ℝ) + 1)) (α := A_box + C_beta + A_eff + 20) (c := 1) (β := ε / 8)
    (by positivity) zero_lt_one (by linarith)
  obtain ⟨L_e2, _, hLe2⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 10 ^ 6) (α := A_box + C_beta + A_eff + 20) (c := 1 / 200) (β := 1)
    (by positivity) (by norm_num) zero_lt_one
  obtain ⟨L_e3, _, hLe3⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 10 ^ 4) (α := A_eff + 10) (c := 1 / 8) (β := 1 / 2)
    (by positivity) (by norm_num) (by norm_num)
  obtain ⟨L_e4, _, hLe4⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 10 ^ 4) (α := A_eff + 10) (c := 1 / 4) (β := 3 / 5)
    (by positivity) (by norm_num) (by norm_num)
  obtain ⟨u_e5, _, hue5⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := (2 : ℝ) ^ (3 * k)) (α := (3 * k : ℝ)) (c := 1) (β := 1)
    (by positivity) zero_lt_one zero_lt_one
  let L_poly : ℝ := max (max (64 ^ 10 : ℝ) (10 ^ 6 * (3 : ℝ) ^ k))
    (max (Real.exp u_e5) ((200 * ((k : ℝ) + 1)) ^ (16 / ε)))
  let L_thr : ℝ := max (max (max L_e1 L_e2) (max L_e3 L_e4)) L_poly
  let H₀ : ℕ := max (max (max H₀_min H₀_maj) (max H₀_tI H_m)) (max 100 (⌈Real.exp L_thr⌉₊ + 1))
  refine ⟨k, hk1, 1, zero_lt_one, H₀, by dsimp [H₀]; omega, fun H hH => ?_⟩
  dsimp only
  set L : ℝ := Real.log (H : ℝ)
  have hH_min : H₀_min ≤ H := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hH
  have hH_maj : H₀_maj ≤ H := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hH
  have hH_tI : H₀_tI ≤ H := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hH
  have hH_m : H_m ≤ H := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hH
  have hH100 : 100 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hL_ge : L_thr ≤ L := by
    have h1 : (⌈Real.exp L_thr⌉₊ + 1 : ℕ) ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
    have h2 : Real.exp L_thr ≤ (H : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L_thr⌉₊ ≤ H by omega))
    calc L_thr = Real.log (Real.exp L_thr) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) h2
  have hL_e1 : L_e1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL_ge
  have hL_e2 : L_e2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL_ge
  have hL_e3 : L_e3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
  have hL_e4 : L_e4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
  have hL_24 : (64 ^ 10 : ℝ) ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL_ge
  have hL_3k : 10 ^ 6 * (3 : ℝ) ^ k ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL_ge
  have hL_u5 : Real.exp u_e5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge
  have hL_eps : (200 * ((k : ℝ) + 1)) ^ (16 / ε) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge
  have hL_1e6 : (10 ^ 6 : ℝ) ≤ L := by
    have : (10 ^ 6 : ℝ) ≤ 64 ^ 10 := by norm_num
    linarith
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hH_exp : (H : ℝ) = Real.exp L := (Real.exp_log (Nat.cast_pos.mpr (by omega))).symm
  -- Key derived asymptotic inequalities for L
  have hLeps16 : 200 * ((k : ℝ) + 1) ≤ L ^ (ε / 16) := by
    have h1 := Real.rpow_le_rpow (by positivity) hL_eps (show 0 ≤ ε / 16 by linarith)
    rw [← Real.rpow_mul (by positivity), show (16 / ε) * (ε / 16) = 1 by field_simp [hε0.ne'], Real.rpow_one] at h1
    exact h1
  have hL_1_10 : (64 : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hL_24 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    rw [← Real.rpow_natCast (64 : ℝ) 10, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have hL_1_2 : (1000 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hL_1e6 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have hsq : ((10 ^ 6 : ℝ)) ^ (1 / 2 : ℝ) = 1000 := by
      rw [show (10 ^ 6 : ℝ) = (1000 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hL35_half : L ^ (3 / 5 : ℝ) ≤ L / 2 := by
    have h25 : (2 : ℝ) ≤ L ^ (2 / 5 : ℝ) := by
      calc (2 : ℝ) ≤ 64 := by norm_num
        _ ≤ L ^ (1 / 10 : ℝ) := hL_1_10
        _ ≤ L ^ (2 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h25 (Real.rpow_nonneg hLpos.le (3 / 5 : ℝ))
    rw [← Real.rpow_add hLpos, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one] at hmul
    linarith
  have hE1 : 10 ^ 6 * ((k : ℝ) + 1) * L ^ (A_box + C_beta + A_eff + 20) ≤ Real.exp (L ^ (ε / 8)) := by
    simpa only [one_mul] using hLe1 L hL_e1
  have hE2 : 10 ^ 6 * L ^ (A_box + C_beta + A_eff + 20) ≤ Real.exp (L / 200) := by
    have := hLe2 L hL_e2; rwa [Real.rpow_one, one_div_mul_eq_div] at this
  have hE3 : 10 ^ 4 * L ^ (A_eff + 10) ≤ Real.exp ((1 / 8 : ℝ) * L ^ (1 / 2 : ℝ)) := hLe3 L hL_e3
  have hE4 : 10 ^ 4 * L ^ (A_eff + 10) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (3 / 5 : ℝ)) := hLe4 L hL_e4
  -- Number of 3k-patterns J is at most L!
  have hJ_card_le_L : (((range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k)).card : ℝ) ≤ L := by
    have hB_le : (ChowlaPoolTypeI.poolB ε H : ℝ) ≤ 2 * Real.log L := by
      unfold ChowlaPoolTypeI.poolB
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]; linarith [Real.exp_one_lt_d9]
        have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
          _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
      have hfl := Nat.floor_le (show 0 ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 by
        have : 0 ≤ 1 / 2 - ε / 4 := by linarith
        have : 0 < Real.log 2 := by linarith
        positivity)
      refine hfl.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have h1 : (1 / 2 - ε / 4) * Real.log L ≤ Real.log L := by nlinarith
      nlinarith
    have hnat : ((range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k)).card ≤
        (ChowlaPoolTypeI.poolB ε H) ^ (3 * k) := by
      rw [card_powersetCard, card_range]; exact Nat.choose_le_pow _ _
    have hu_ge : u_e5 ≤ Real.log L := by
      calc u_e5 = Real.log (Real.exp u_e5) := (Real.log_exp _).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) hL_u5
    have h5 := hue5 (Real.log L) hu_ge
    rw [Real.rpow_one, one_mul, Real.exp_log hLpos,
      show (3 : ℝ) * (k : ℝ) = ((3 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at h5
    calc (((range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k)).card : ℝ)
        ≤ (ChowlaPoolTypeI.poolB ε H : ℝ) ^ (3 * k) := by exact_mod_cast hnat
      _ ≤ (2 * Real.log L) ^ (3 * k) := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le _
      _ = (2 : ℝ) ^ (3 * k) * (Real.log L) ^ (3 * k) := mul_pow _ _ _
      _ ≤ L := h5
  -- Global parameters z, S₀, G₀
  set z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
  set S₀ : ℕ := ⌊Real.exp (L ^ (1 - ε / 16))⌋₊
  set G₀ : ℕ := ⌊Real.exp (L ^ (3 / 5 : ℝ))⌋₊
  have hz_ge : Real.exp (L ^ (1 / 2 - ε / 16)) / 2 ≤ (z : ℝ) := by
    have h1 : L ^ (ε / 8) ≤ L ^ (1 / 2 - ε / 16) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : (4 : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := by
      have hLA1 : (1 : ℝ) ≤ L ^ (A_box + C_beta + A_eff + 20) := Real.one_le_rpow hL1 (by dsimp [A_box, C_beta]; linarith)
      have h4 : (4 : ℝ) ≤ 10 ^ 6 * ((k : ℝ) + 1) * L ^ (A_box + C_beta + A_eff + 20) := by
        have hkR : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        nlinarith
      exact h4.trans (hE1.trans (Real.exp_le_exp.mpr h1))
    linarith [Nat.lt_floor_add_one (Real.exp (L ^ (1 / 2 - ε / 16)))]
  have hz8 : 8 ≤ z := by
    have h1 : L ^ (ε / 8) ≤ L ^ (1 / 2 - ε / 16) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hLA1 : (1 : ℝ) ≤ L ^ (A_box + C_beta + A_eff + 20) := Real.one_le_rpow hL1 (by dsimp [A_box, C_beta]; linarith)
    have h16 : (16 : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := by
      have : (16 : ℝ) ≤ 10 ^ 6 * ((k : ℝ) + 1) * L ^ (A_box + C_beta + A_eff + 20) := by
        have hkR : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      exact this.trans (hE1.trans (Real.exp_le_exp.mpr h1))
    have : (8 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast this
  have hpool_le_z : ∀ j < ChowlaPoolTypeI.poolB ε H, ∀ p ∈ ChowlaPoolTypeI.poolH ε H j, p ≤ z := by
    intro j hj p hp
    have hb := ChowlaPoolTypeI.poolH_mem_bounds hε0 hε1 (by omega) hj hp
    have hexp_le : L ^ (1 / 2 - ε / 8) ≤ L ^ (1 / 2 - ε / 16) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    exact Nat.le_floor (hb.2.2.2.trans (Real.exp_le_exp.mpr hexp_le))
  have hS₀_ge : Real.exp (L ^ (1 - ε / 16)) / 2 ≤ (S₀ : ℝ) := by
    have h1 : L ^ (ε / 8) ≤ L ^ (1 - ε / 16) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hLA1 : (1 : ℝ) ≤ L ^ (A_box + C_beta + A_eff + 20) := Real.one_le_rpow hL1 (by dsimp [A_box, C_beta]; linarith)
    have h4 : (4 : ℝ) ≤ Real.exp (L ^ (1 - ε / 16)) := by
      have : (4 : ℝ) ≤ 10 ^ 6 * ((k : ℝ) + 1) * L ^ (A_box + C_beta + A_eff + 20) := by
        have hkR : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      exact this.trans (hE1.trans (Real.exp_le_exp.mpr h1))
    linarith [Nat.lt_floor_add_one (Real.exp (L ^ (1 - ε / 16)))]
  have hS₀1 : 1 ≤ S₀ := by
    have : (1 : ℝ) ≤ (S₀ : ℝ) := by
      have : (2 : ℝ) ≤ Real.exp (L ^ (1 - ε / 16)) := by
        have : (1 : ℝ) ≤ L ^ (1 - ε / 16) := Real.one_le_rpow hL1 (by linarith)
        linarith [Real.add_one_le_exp (L ^ (1 - ε / 16))]
      linarith
    exact_mod_cast this
  have hS₀_le_H : S₀ ≤ H := by
    have h1 : (S₀ : ℝ) ≤ (H : ℝ) := by
      rw [hH_exp]
      exact (Nat.floor_le (Real.exp_nonneg _)).trans
        (Real.exp_le_exp.mpr ((Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : 1 - ε / 16 ≤ 1)).trans_eq (Real.rpow_one L)))
    exact_mod_cast h1
  have hG₀_ge : Real.exp (L ^ (3 / 5 : ℝ)) / 2 ≤ (G₀ : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp (L ^ (3 / 5 : ℝ)) := by
      have : (1 : ℝ) ≤ L ^ (3 / 5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      linarith [Real.add_one_le_exp (L ^ (3 / 5 : ℝ))]
    linarith [Nat.lt_floor_add_one (Real.exp (L ^ (3 / 5 : ℝ)))]
  have hG₀1 : 1 ≤ G₀ := by
    have : (1 : ℝ) ≤ (G₀ : ℝ) := by
      have : (2 : ℝ) ≤ Real.exp (L ^ (3 / 5 : ℝ)) := by
        have : (1 : ℝ) ≤ L ^ (3 / 5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
        linarith [Real.add_one_le_exp (L ^ (3 / 5 : ℝ))]
      linarith
    exact_mod_cast this
  -- Begin proof for arbitrary b : Bool
  intro b
  rw [one_mul]
  let P_typ : ℕ → Prop := fun v =>
    3 * k ≤ ((range (ChowlaPoolTypeI.poolB ε H)).filter (fun j => ChowlaPoolTypeI.hitH ε H j v)).card
  let Q_b : ℕ → Prop := fun v => b = true → ¬ P_typ v
  -- Step 4: Exact gcd-split over ALL divisors g ∣ H
  have hgcd_split := gcd_split_liouville_sum H (by omega) P_typ Q_b
    (fun g hg v => typ_mul_of_dvd_H hg v)
    (fun g hg v => by dsimp only [Q_b]; exact imp_congr_right fun _ => not_congr (typ_mul_of_dvd_H hg v))
  have hgoal_eq :
      (∑ n ∈ (Ioo 0 H).filter (fun n =>
          3 * k ≤ ((range ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊).filter
            (fun j => ∃ p, p.Prime ∧ ¬ p ∣ H ∧
              Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
              (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧ p ∣ H - n)).card ∧
          (b = true → ¬ 3 * k ≤ ((range ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊).filter
            (fun j => ∃ p, p.Prime ∧ ¬ p ∣ H ∧
              Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
              (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧ p ∣ n)).card)),
        (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)) =
      ∑ g ∈ H.divisors,
        ∑ n' ∈ (Ioo 0 (H / g)).filter (fun n' =>
            n'.Coprime (H / g) ∧ P_typ (H / g - n') ∧ Q_b n'),
          (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (H / g - n') : ℝ) := hgcd_split
  rw [hgoal_eq]
  rw [← sum_filter_add_sum_filter_not H.divisors (fun g => g ≤ G₀)]
  -- Step 5: Bound the large-g tail (g > G₀) by (1/2) * H / L^A
  have htail_g :
      |∑ g ∈ H.divisors.filter (fun g => ¬ g ≤ G₀),
        ∑ n' ∈ (Ioo 0 (H / g)).filter (fun n' =>
            n'.Coprime (H / g) ∧ P_typ (H / g - n') ∧ Q_b n'),
          (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (H / g - n') : ℝ)| ≤
      (1 / 2 : ℝ) * (H : ℝ) / L ^ A := by
    have hfilt_eq : H.divisors.filter (fun g => ¬ g ≤ G₀) =
        H.divisors.filter (fun g => G₀ < g) := by
      ext g; simp only [mem_filter, not_le]
    rw [hfilt_eq]
    have htri :
        |∑ g ∈ H.divisors.filter (fun g => G₀ < g),
          ∑ n' ∈ (Ioo 0 (H / g)).filter (fun n' =>
              n'.Coprime (H / g) ∧ P_typ (H / g - n') ∧ Q_b n'),
            (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (H / g - n') : ℝ)| ≤
        ∑ g ∈ H.divisors.filter (fun g => G₀ < g), ((H / g : ℕ) : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
      set Sg := (Ioo 0 (H / g)).filter (fun n' =>
        n'.Coprime (H / g) ∧ P_typ (H / g - n') ∧ Q_b n')
      calc |∑ n' ∈ Sg, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (H / g - n') : ℝ)|
          ≤ ∑ n' ∈ Sg, |(ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (H / g - n') : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n' ∈ Sg, (1 : ℝ) := sum_le_sum fun n' _ => by
            rw [abs_mul]
            have h1 := ChowlaLiouvilleTypeI.abs_liouville_real_le_one n'
            have h2 := ChowlaLiouvilleTypeI.abs_liouville_real_le_one (H / g - n')
            nlinarith only [h1, h2, abs_nonneg (ArithmeticFunction.liouville n' : ℝ), abs_nonneg (ArithmeticFunction.liouville (H / g - n') : ℝ)]
        _ = (Sg.card : ℝ) := by simp
        _ ≤ ((H / g : ℕ) : ℝ) := by
            have hc : Sg.card ≤ H / g := (card_filter_le _ _).trans (by rw [Nat.card_Ioo]; exact Nat.sub_le _ 1)
            exact_mod_cast hc
    refine htri.trans ((sum_gcd_tail_liouville_bound H G₀ (by omega) hG₀1).trans ?_)
    have hsqrtG : Real.exp ((1 / 2 : ℝ) * L ^ (3 / 5 : ℝ)) / 2 ≤ Real.sqrt (G₀ : ℝ) := by
      have hsq : (Real.exp ((1 / 2 : ℝ) * L ^ (3 / 5 : ℝ)) / 2) ^ 2 ≤ (G₀ : ℝ) := by
        rw [div_pow, ← Real.exp_nat_mul]
        have h1 : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * L ^ (3 / 5 : ℝ)) = L ^ (3 / 5 : ℝ) := by push_cast; ring
        rw [h1]; norm_num; linarith
      exact (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr hsq
    have hexp_ratio :
        Real.exp (16 * Real.sqrt L) / Real.sqrt (G₀ : ℝ) ≤
        2 * Real.exp (-((1 / 4 : ℝ) * L ^ (3 / 5 : ℝ))) := by
      have h1 : Real.exp (16 * Real.sqrt L) / Real.sqrt (G₀ : ℝ) ≤
          Real.exp (16 * Real.sqrt L) / (Real.exp ((1 / 2 : ℝ) * L ^ (3 / 5 : ℝ)) / 2) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hsqrtG
      have h2 : Real.exp (16 * Real.sqrt L) / (Real.exp ((1 / 2 : ℝ) * L ^ (3 / 5 : ℝ)) / 2) =
          2 * Real.exp (16 * Real.sqrt L - (1 / 2 : ℝ) * L ^ (3 / 5 : ℝ)) := by
        rw [Real.exp_sub]; ring
      rw [h2] at h1
      have h16L : 16 * Real.sqrt L ≤ (1 / 4 : ℝ) * L ^ (3 / 5 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have hmul := mul_le_mul_of_nonneg_left hL_1_10 (Real.rpow_nonneg hLpos.le (1 / 2 : ℝ))
        rw [← Real.rpow_add hLpos, show (1 / 2 : ℝ) + 1 / 10 = 3 / 5 by norm_num] at hmul
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    have hE4' : 2 * Real.exp (-((1 / 4 : ℝ) * L ^ (3 / 5 : ℝ))) ≤ (1 / 2 : ℝ) / L ^ A := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hLpos A)]
      have hLA : L ^ A ≤ L ^ (A_eff + 10) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hnn : 0 ≤ L ^ (A_eff + 10) := Real.rpow_nonneg hLpos.le _
      linarith
    calc ((H : ℝ) / Real.sqrt (G₀ : ℝ)) * Real.exp (16 * Real.sqrt L)
        = (H : ℝ) * (Real.exp (16 * Real.sqrt L) / Real.sqrt (G₀ : ℝ)) := by ring
      _ ≤ (H : ℝ) * (2 * Real.exp (-((1 / 4 : ℝ) * L ^ (3 / 5 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_ratio (Nat.cast_nonneg H)
      _ ≤ (H : ℝ) * ((1 / 2 : ℝ) / L ^ A) := mul_le_mul_of_nonneg_left hE4' (Nat.cast_nonneg H)
      _ = (1 / 2 : ℝ) * (H : ℝ) / L ^ A := by ring
  -- Step 6: Per-g bound for every g ∣ H with g ≤ G₀
  have hper_g : ∀ g ∈ H.divisors.filter (fun g => g ≤ G₀),
      |∑ n' ∈ (Ioo 0 (H / g)).filter (fun n' =>
          n'.Coprime (H / g) ∧ P_typ (H / g - n') ∧ Q_b n'),
        (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (H / g - n') : ℝ)| ≤
      4 * ((H / g : ℕ) : ℝ) / L ^ (A_eff + 4) := by
    intro g hg
    rcases mem_filter.mp hg with ⟨hg_div, hg_le⟩
    have hgH : g ∣ H := (Nat.mem_divisors.mp hg_div).1
    have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgH (by omega)
    set h := H / g
    have hHg : g * h = H := Nat.mul_div_cancel' hgH
    have hhdvd : h ∣ H := ⟨g, by rw [mul_comm, hHg]⟩
    have hh_le_H : h ≤ H := Nat.div_le_self H g
    have hh_lo : (H : ℝ) * Real.exp (-(L ^ (3 / 5 : ℝ))) ≤ (h : ℝ) := by
      have hgR : (g : ℝ) ≤ Real.exp (L ^ (3 / 5 : ℝ)) :=
        (Nat.cast_le.mpr hg_le).trans (Nat.floor_le (Real.exp_nonneg _))
      have hhR : (h : ℝ) = (H : ℝ) / (g : ℝ) := by
        rw [eq_div_iff (Nat.cast_ne_zero.mpr hgpos.ne')]; exact_mod_cast (mul_comm h g).trans hHg
      rw [hhR, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg H) (Nat.cast_pos.mpr hgpos) hgR
    have hh_ge_half : Real.exp (L / 2) ≤ (h : ℝ) := by
      calc Real.exp (L / 2) ≤ Real.exp (L - L ^ (3 / 5 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp L * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [← Real.exp_add]; ring_nf
        _ = (H : ℝ) * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [← hH_exp]
        _ ≤ (h : ℝ) := hh_lo
    have hh_rpow_100 : Real.exp (L / 200) ≤ (h : ℝ) ^ (1 / 100 : ℝ) := by
      have h1 : Real.exp (L / 200) = (Real.exp (L / 2)) ^ (1 / 100 : ℝ) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [h1]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hh_ge_half (by norm_num)
    have hh_rpow_50 : Real.exp (L / 100) ≤ (h : ℝ) ^ (1 / 50 : ℝ) := by
      have h1 : Real.exp (L / 100) = (Real.exp (L / 2)) ^ (1 / 50 : ℝ) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [h1]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hh_ge_half (by norm_num)
    have hh4 : 4 ≤ h := by
      have : (4 : ℝ) ≤ (h : ℝ) :=
        (by linarith [Real.add_one_le_exp (L / 2)] : (4 : ℝ) ≤ Real.exp (L / 2)).trans hh_ge_half
      exact_mod_cast this
    have hh1 : 1 ≤ h := by omega
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
    -- Step 6.1: Empty g_sm and z-rough non-squarefree excision bound 2 * h / z ≤ h / L^(A_eff + 4)
    set g_sm : Finset ℕ := ∅
    have hg_sm_props : ∀ p ∈ g_sm, p.Prime ∧ p.Coprime h ∧ p ≤ z := fun p hp => absurd hp (Finset.notMem_empty p)
    have hg_sm_H : ∀ p ∈ g_sm, p.Prime ∧ p ∣ H := fun p hp => absurd hp (Finset.notMem_empty p)
    have hnsq_small : 2 * (h : ℝ) / (z : ℝ) ≤ (h : ℝ) / L ^ (A_eff + 4) := by
      have hz_ge2 : Real.exp (L ^ (ε / 8)) / 2 ≤ (z : ℝ) :=
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))) (by norm_num)).trans hz_ge
      have h1 : 2 / (z : ℝ) ≤ 4 / Real.exp (L ^ (ε / 8)) := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hz_ge2
        linarith [show 2 / (Real.exp (L ^ (ε / 8)) / 2) = 4 / Real.exp (L ^ (ε / 8)) by ring]
      have h2 : 4 / Real.exp (L ^ (ε / 8)) ≤ 1 / L ^ (A_eff + 4) := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hLpos _), one_mul]
        have hpow : L ^ (A_eff + 4) ≤ L ^ (A_box + C_beta + A_eff + 20) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A_box, C_beta]; linarith)
        have hcoef : (4 : ℝ) ≤ 10 ^ 6 * ((k : ℝ) + 1) := by
          linarith only [Nat.cast_nonneg (α := ℝ) k]
        calc 4 * L ^ (A_eff + 4)
            ≤ (10 ^ 6 * ((k : ℝ) + 1)) * L ^ (A_box + C_beta + A_eff + 20) :=
              mul_le_mul hcoef hpow (by positivity) (by positivity)
          _ ≤ Real.exp (L ^ (ε / 8)) := hE1
      calc 2 * (h : ℝ) / (z : ℝ) = (h : ℝ) * (2 / (z : ℝ)) := by ring
        _ ≤ (h : ℝ) * (1 / L ^ (A_eff + 4)) := mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg h)
        _ = (h : ℝ) / L ^ (A_eff + 4) := by ring
    -- Step 6.2: Set W = ⌈h^(1/50)⌉₊ and excise smoothPart > S₀ and roughPart ≤ W
    set W : ℕ := ⌈(h : ℝ) ^ (1 / 50 : ℝ)⌉₊
    have hW_ge : (h : ℝ) ^ (1 / 50 : ℝ) ≤ (W : ℝ) := Nat.le_ceil _
    have hW4 : 4 ≤ W := by
      have h1 : (4 : ℝ) ≤ Real.exp (L / 100) := by linarith [Real.add_one_le_exp (L / 100)]
      have h2 : (4 : ℝ) ≤ (W : ℝ) := h1.trans (hh_rpow_50.trans hW_ge)
      exact_mod_cast h2
    have hW1 : 1 ≤ W := by omega
    have hW_le_2 : (W : ℝ) ≤ 2 * (h : ℝ) ^ (1 / 50 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (h : ℝ) ^ (1 / 50 : ℝ) := Real.one_le_rpow (by exact_mod_cast hh1) (by norm_num)
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (h : ℝ) ^ (1 / 50 : ℝ) by positivity)]
    have h8S0_le : 8 * (S₀ : ℝ) ≤ (h : ℝ) ^ (1 / 50 : ℝ) := by
      have h1 : L ^ (1 - ε / 16) ≤ L / 200 := by
        have hmul := mul_le_mul_of_nonneg_left (show (200 : ℝ) ≤ L ^ (ε / 16) by
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith) (Real.rpow_nonneg hLpos.le (1 - ε / 16))
        rw [← Real.rpow_add hLpos, show (1 - ε / 16) + ε / 16 = 1 by ring, Real.rpow_one] at hmul
        linarith
      have h2 : 8 * Real.exp (L / 200) ≤ Real.exp (L / 100) := by
        have h8 : (8 : ℝ) ≤ Real.exp (L / 200) := by linarith [Real.add_one_le_exp (L / 200)]
        calc 8 * Real.exp (L / 200) ≤ Real.exp (L / 200) * Real.exp (L / 200) :=
              mul_le_mul_of_nonneg_right h8 (Real.exp_nonneg _)
          _ = Real.exp (L / 100) := by rw [← Real.exp_add]; congr 1; ring
      calc 8 * (S₀ : ℝ) ≤ 8 * Real.exp (L ^ (1 - ε / 16)) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_nonneg _)) (by norm_num)
        _ ≤ 8 * Real.exp (L / 200) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)
        _ ≤ Real.exp (L / 100) := h2
        _ ≤ (h : ℝ) ^ (1 / 50 : ℝ) := hh_rpow_50
    have hprod_le : (((2 * W) * S₀ * W : ℕ) : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ) := by
      push_cast
      calc 2 * (W : ℝ) * (S₀ : ℝ) * (W : ℝ)
          ≤ 2 * (2 * (h : ℝ) ^ (1 / 50 : ℝ)) * (S₀ : ℝ) * (2 * (h : ℝ) ^ (1 / 50 : ℝ)) := by gcongr
        _ = (8 * (S₀ : ℝ)) * ((h : ℝ) ^ (1 / 50 : ℝ) * (h : ℝ) ^ (1 / 50 : ℝ)) := by ring
        _ ≤ (h : ℝ) ^ (1 / 50 : ℝ) * ((h : ℝ) ^ (1 / 50 : ℝ) * (h : ℝ) ^ (1 / 50 : ℝ)) :=
            mul_le_mul_of_nonneg_right h8S0_le (by positivity)
        _ = (h : ℝ) ^ (3 / 50 : ℝ) := by
            rw [← Real.rpow_add hhpos, ← Real.rpow_add hhpos]; congr 1; norm_num
    have hprod_le_I : ((S₀ * W * W : ℕ) : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ) := by
      have hle_nat : S₀ * W * W ≤ (2 * W) * S₀ * W := by
        calc S₀ * W * W = W * S₀ * W := by ring
          _ ≤ (2 * W) * S₀ * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right S₀ (by omega))
      exact (Nat.cast_le.mpr hle_nat).trans hprod_le
    have h2W_le_H : 2 * W ≤ H := by
      have h1 : (2 * W : ℝ) ≤ (h : ℝ) := by
        have hle_nat : 2 * W ≤ (2 * W) * S₀ * W := by
          calc 2 * W = (2 * W) * 1 * 1 := by ring
            _ ≤ (2 * W) * S₀ * W := Nat.mul_le_mul (Nat.mul_le_mul_left _ hS₀1) hW1
        have hle1 : (2 * W : ℝ) ≤ (((2 * W) * S₀ * W : ℕ) : ℝ) := by exact_mod_cast hle_nat
        have hle2 : (h : ℝ) ^ (3 / 50 : ℝ) ≤ (h : ℝ) := by
          calc (h : ℝ) ^ (3 / 50 : ℝ) ≤ (h : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh1) (by norm_num)
            _ = (h : ℝ) := Real.rpow_one _
        exact hle1.trans (hprod_le.trans hle2)
      have hhH_R : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh_le_H
      exact_mod_cast h1.trans hhH_R
    -- Step 6.3: Split S_g into smoothPart ≤ S₀ ∧ W < roughPart plus smooth-tail & small-rough-tail
    set S_g := (Ioo 0 h).filter (fun n' =>
      n'.Coprime h ∧ P_typ (h - n') ∧ Q_b n')
    set S_g_main := (Ioo 0 h).filter (fun n' =>
      n'.Coprime h ∧ P_typ (h - n') ∧ Q_b n' ∧
      ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n')
    have hSmain_sub : S_g_main ⊆ S_g := fun n' hn' => by
      rcases mem_filter.mp hn' with ⟨hI, h1, h2, h3, _, _⟩
      exact mem_filter.mpr ⟨hI, h1, h2, h3⟩
    have htrim_SR :
        |(∑ n' ∈ S_g, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)) -
         (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ))| ≤
        2 * (h : ℝ) / L ^ (A_eff + 4) := by
      have hdiff : (∑ n' ∈ S_g, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)) -
          (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)) =
          ∑ n' ∈ S_g \ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ) := by
        have := Finset.sum_sdiff hSmain_sub (f := fun n' => (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ))
        linarith
      rw [hdiff]
      have hsub_u : S_g \ S_g_main ⊆
          (Icc 1 h).filter (fun n' => S₀ ≤ ChowlaCore.smoothPart z n') ∪ Icc 1 (S₀ * W) := by
        intro n' hn'
        rcases mem_sdiff.mp hn' with ⟨h1, hnot⟩
        rcases mem_filter.mp h1 with ⟨hI, c1, c2, c3⟩
        rcases mem_Ioo.mp hI with ⟨h0, hlt⟩
        rw [mem_union]
        by_cases hS : S₀ ≤ ChowlaCore.smoothPart z n'
        · left; exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h0, hlt.le⟩, hS⟩
        · right
          have hWle : ChowlaCore.roughPart z n' ≤ W := by
            by_contra hWgt; push Not at hWgt
            exact hnot (mem_filter.mpr ⟨hI, c1, c2, c3, by omega, hWgt⟩)
          have hmul := ChowlaCore.smoothPart_mul_roughPart z n' h0
          have hSle : ChowlaCore.smoothPart z n' ≤ S₀ := by omega
          exact mem_Icc.mpr ⟨h0, by rw [← hmul]; exact Nat.mul_le_mul hSle hWle⟩
      have htri : |∑ n' ∈ S_g \ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)| ≤
          (((Icc 1 h).filter (fun n' => S₀ ≤ ChowlaCore.smoothPart z n')).card : ℝ) + ((S₀ * W : ℕ) : ℝ) := by
        calc _ ≤ ∑ n' ∈ S_g \ S_g_main, |(ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n' ∈ S_g \ S_g_main, (1 : ℝ) := sum_le_sum fun n' _ => by
              rw [abs_mul]
              have a1 := ChowlaLiouvilleTypeI.abs_liouville_real_le_one n'
              have a2 := ChowlaLiouvilleTypeI.abs_liouville_real_le_one (h - n')
              nlinarith only [a1, a2, abs_nonneg (ArithmeticFunction.liouville n' : ℝ), abs_nonneg (ArithmeticFunction.liouville (h - n') : ℝ)]
          _ = ((S_g \ S_g_main).card : ℝ) := by simp
          _ ≤ ((((Icc 1 h).filter (fun n' => S₀ ≤ ChowlaCore.smoothPart z n')).card + (Icc 1 (S₀ * W)).card : ℕ) : ℝ) := by
              exact_mod_cast (card_le_card hsub_u).trans (card_union_le _ _)
          _ = _ := by simp [Nat.card_Icc]
      -- Smooth tail bound via card_large_smoothPart_le
      have hsm_tail :
          (((Icc 1 h).filter (fun n' => S₀ ≤ ChowlaCore.smoothPart z n')).card : ℝ) ≤
          (h : ℝ) / L ^ (A_eff + 4) := by
        refine (ChowlaCore.card_large_smoothPart_le z S₀ h hz8 hS₀1).trans ?_
        have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
        have hlogz_le : Real.log (z : ℝ) ≤ L ^ (1 / 2 - ε / 16) := by
          have h1 : (z : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := Nat.floor_le (Real.exp_nonneg _)
          calc Real.log (z : ℝ) ≤ Real.log (Real.exp (L ^ (1 / 2 - ε / 16))) :=
                Real.log_le_log (Nat.cast_pos.mpr (by omega)) h1
            _ = L ^ (1 / 2 - ε / 16) := Real.log_exp _
        have hlogS0_ge : (1 / 2 : ℝ) * L ^ (1 - ε / 16) ≤ Real.log (S₀ : ℝ) := by
          have h1 : Real.exp ((1 / 2 : ℝ) * L ^ (1 - ε / 16)) ≤ (S₀ : ℝ) := by
            have hbig : (2 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 - ε / 16)) := by
              have : (1 : ℝ) ≤ (1 / 2 : ℝ) * L ^ (1 - ε / 16) := by
                have : (2 : ℝ) ≤ L ^ (1 - ε / 16) := by
                  calc (2 : ℝ) ≤ 1000 := by norm_num
                    _ ≤ L ^ (1 / 2 : ℝ) := hL_1_2
                    _ ≤ L ^ (1 - ε / 16) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
                linarith
              linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * L ^ (1 - ε / 16))]
            have hsq : 2 * Real.exp ((1 / 2 : ℝ) * L ^ (1 - ε / 16)) ≤ Real.exp (L ^ (1 - ε / 16)) := by
              calc 2 * Real.exp ((1 / 2 : ℝ) * L ^ (1 - ε / 16))
                  ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 - ε / 16)) * Real.exp ((1 / 2 : ℝ) * L ^ (1 - ε / 16)) :=
                    mul_le_mul_of_nonneg_right hbig (Real.exp_nonneg _)
                _ = Real.exp (L ^ (1 - ε / 16)) := by rw [← Real.exp_add]; congr 1; ring
            linarith
          calc (1 / 2 : ℝ) * L ^ (1 - ε / 16) = Real.log (Real.exp ((1 / 2 : ℝ) * L ^ (1 - ε / 16))) := (Real.log_exp _).symm
            _ ≤ Real.log (S₀ : ℝ) := Real.log_le_log (Real.exp_pos _) h1
        have hexp_neg : (S₀ : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) ≤ Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 2 : ℝ))) := by
          rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hS₀1)]
          refine Real.exp_le_exp.mpr ?_
          have hdiv : (1 / 4 : ℝ) * L ^ (1 / 2 : ℝ) ≤ Real.log (S₀ : ℝ) / (2 * Real.log (z : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            have hmul : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 - ε / 16) = L ^ (1 - ε / 16) := by
              rw [← Real.rpow_add hLpos]; congr 1; ring
            calc (1 / 4 : ℝ) * L ^ (1 / 2 : ℝ) * (2 * Real.log (z : ℝ))
                ≤ (1 / 4 : ℝ) * L ^ (1 / 2 : ℝ) * (2 * L ^ (1 / 2 - ε / 16)) := by gcongr
              _ = (1 / 2 : ℝ) * (L ^ (1 / 2 : ℝ) * L ^ (1 / 2 - ε / 16)) := by ring
              _ = (1 / 2 : ℝ) * L ^ (1 - ε / 16) := by rw [hmul]
              _ ≤ Real.log (S₀ : ℝ) := hlogS0_ge
          linarith [show Real.log (S₀ : ℝ) * -(1 / (2 * Real.log (z : ℝ))) = -(Real.log (S₀ : ℝ) / (2 * Real.log (z : ℝ))) by ring]
        have h6z : 6 + 6 * Real.log (z : ℝ) ≤ (1 / 8 : ℝ) * L ^ (1 / 2 : ℝ) := by
          have h1 : 6 * L ^ (1 / 2 - ε / 16) ≤ (6 / 200 : ℝ) * L ^ (1 / 2 : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left (show (200 : ℝ) ≤ L ^ (ε / 16) by
              have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              linarith) (Real.rpow_nonneg hLpos.le (1 / 2 - ε / 16))
            rw [← Real.rpow_add hLpos, show (1 / 2 - ε / 16) + ε / 16 = 1 / 2 by ring] at hmul
            linarith
          linarith
        have hprod_exp : (S₀ : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) * Real.exp (6 + 6 * Real.log (z : ℝ)) ≤
            1 / L ^ (A_eff + 4) := by
          calc _ ≤ Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 2 : ℝ))) * Real.exp ((1 / 8 : ℝ) * L ^ (1 / 2 : ℝ)) :=
                mul_le_mul hexp_neg (Real.exp_le_exp.mpr h6z) (Real.exp_nonneg _) (Real.exp_nonneg _)
            _ = Real.exp (-((1 / 8 : ℝ) * L ^ (1 / 2 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ 1 / L ^ (A_eff + 4) := by
                rw [Real.exp_neg, ← one_div]
                refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _) ?_
                have hLA : L ^ (A_eff + 4) ≤ 10 ^ 4 * L ^ (A_eff + 10) := by
                  have h1 := Real.rpow_le_rpow_of_exponent_le hL1 (show A_eff + 4 ≤ A_eff + 10 by linarith)
                  have hnn : 0 ≤ L ^ (A_eff + 10) := by positivity
                  linarith
                exact hLA.trans hE3
        calc (h : ℝ) * (S₀ : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) * Real.exp (6 + 6 * Real.log (z : ℝ))
            = (h : ℝ) * ((S₀ : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) * Real.exp (6 + 6 * Real.log (z : ℝ))) := by ring
          _ ≤ (h : ℝ) * (1 / L ^ (A_eff + 4)) := mul_le_mul_of_nonneg_left hprod_exp (Nat.cast_nonneg h)
          _ = (h : ℝ) / L ^ (A_eff + 4) := by ring
      -- Small rough part bound S₀ * W ≤ h^(3/50) ≤ h / L^(A_eff + 4)
      have hrg_tail : ((S₀ * W : ℕ) : ℝ) ≤ (h : ℝ) / L ^ (A_eff + 4) := by
        have hle_nat : S₀ * W ≤ (2 * W) * S₀ * W := by
          calc S₀ * W = 1 * S₀ * W := by ring
            _ ≤ (2 * W) * S₀ * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right S₀ (by omega))
        have h1 : ((S₀ * W : ℕ) : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ) :=
          (Nat.cast_le.mpr hle_nat).trans hprod_le
        have h2 : (h : ℝ) ^ (3 / 50 : ℝ) * L ^ (A_eff + 4) ≤ (h : ℝ) := by
          have hLA : L ^ (A_eff + 4) ≤ (h : ℝ) ^ (1 / 100 : ℝ) := by
            have hle : L ^ (A_eff + 4) ≤ 10 ^ 6 * L ^ (A_box + C_beta + A_eff + 20) := by
              have h1' := Real.rpow_le_rpow_of_exponent_le hL1 (show A_eff + 4 ≤ A_box + C_beta + A_eff + 20 by dsimp [A_box, C_beta]; linarith)
              have hnn : 0 ≤ L ^ (A_box + C_beta + A_eff + 20) := by positivity
              linarith
            exact hle.trans (hE2.trans hh_rpow_100)
          calc (h : ℝ) ^ (3 / 50 : ℝ) * L ^ (A_eff + 4)
              ≤ (h : ℝ) ^ (3 / 50 : ℝ) * (h : ℝ) ^ (1 / 100 : ℝ) :=
                mul_le_mul_of_nonneg_left hLA (by positivity)
            _ = (h : ℝ) ^ (7 / 100 : ℝ) := by rw [← Real.rpow_add hhpos]; congr 1; norm_num
            _ ≤ (h : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh1) (by norm_num)
            _ = (h : ℝ) := Real.rpow_one _
        exact h1.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)).mpr h2)
      exact htri.trans ((add_le_add hsm_tail hrg_tail).trans_eq (by ring))
    -- Step 6.3b: Excise non-squarefree z-rough part: liouville n' -> liouville(smoothPart) * moebius(roughPart)
    have hexc_nsq :
        |(∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)) -
         (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
           (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ))| ≤
        2 * (h : ℝ) / (z : ℝ) :=
      excise_non_sqfree_rough_bound (by omega) S_g_main (filter_subset _ _)
        (fun v => (ArithmeticFunction.liouville v : ℝ)) ChowlaLiouvilleTypeI.abs_liouville_real_le_one
    -- Step 6.4: Partition P_typ (h - n') into disjoint minimal 3k-patterns J ∈ powersetCard (3*k)
    have hpart_J :
        (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
          (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)) =
        ∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
          ∑ n' ∈ (Ioo 0 h).filter (fun n' =>
              n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
              ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
            (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
              (moebius (ChowlaCore.roughPart z n') : ℝ) *
              (if (∀ p ∈ g_sm, ¬ p ∣ h - n') ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (h - n')
               then (ArithmeticFunction.liouville (h - n') : ℝ) else 0) := by
      have hQb_inv : ∀ n' ∈ Ioo 0 h, Q_b n' ↔ Q_b (ChowlaCore.smoothPart z n') := fun n' hn' => by
        have hn1 : 1 ≤ n' := (mem_Ioo.mp hn').1
        have hmul := ChowlaCore.smoothPart_mul_roughPart z n' hn1
        dsimp only [Q_b, P_typ]
        refine imp_congr_right fun _ => not_congr ?_
        conv_lhs => rw [← hmul]
        exact typ_smooth_rough_iff hpool_le_z (ChowlaCore.roughPart_isRough z n')
      rw [Finset.sum_comm]
      have hinner : ∀ n' ∈ (Ioo 0 h).filter (fun n' =>
          n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
          ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
          (∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
            (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
              (moebius (ChowlaCore.roughPart z n') : ℝ) *
              (if (∀ p ∈ g_sm, ¬ p ∣ h - n') ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (h - n')
               then (ArithmeticFunction.liouville (h - n') : ℝ) else 0)) =
          if (∀ p ∈ g_sm, ¬ p ∣ h - n') ∧ P_typ (h - n') then
            (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
              (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)
          else 0 := by
        intro n' _
        by_cases hg_sub : ∀ p ∈ g_sm, ¬ p ∣ h - n'
        · have hphi := ChowlaCore.typ_eq_sum_phiJ (ChowlaPoolTypeI.poolB ε H) (3 * k) (by omega)
            (ChowlaPoolTypeI.hitH ε H) (h - n')
          have hrhs :
              (∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
                (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
                  (moebius (ChowlaCore.roughPart z n') : ℝ) *
                  (if (∀ p ∈ g_sm, ¬ p ∣ h - n') ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (h - n')
                   then (ArithmeticFunction.liouville (h - n') : ℝ) else 0)) =
              ((ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
                (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)) *
                ∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
                  if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (h - n') then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun J _ => ?_
            by_cases hJ : ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (h - n')
            · rw [if_pos ⟨hg_sub, hJ⟩, if_pos hJ]; ring
            · rw [if_neg (fun hc => hJ hc.2), if_neg hJ]; ring
          have hphi' :
              (if P_typ (h - n') then (1 : ℝ) else 0) =
              ∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
                if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (h - n') then (1 : ℝ) else 0 := hphi
          rw [hrhs, ← hphi']
          by_cases hP : P_typ (h - n')
          · rw [if_pos hP, if_pos ⟨hg_sub, hP⟩, mul_one]
          · rw [if_neg hP, if_neg (fun hc => hP hc.2), mul_zero]
        · rw [if_neg (fun hc => hg_sub hc.1)]
          refine sum_eq_zero fun J _ => ?_
          rw [if_neg (fun hc => hg_sub hc.1), mul_zero]
      rw [sum_congr rfl hinner, ← Finset.sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext n'; simp only [S_g_main, g_sm, mem_filter, Finset.notMem_empty, false_implies, implies_true, true_and]
      constructor
      · rintro ⟨hI, c1, c2, c3, c4, c5⟩
        exact ⟨⟨hI, c1, (hQb_inv n' hI).mp c3, c4, c5⟩, c2⟩
      · rintro ⟨⟨hI, c1, c3, c4, c5⟩, c2⟩
        exact ⟨hI, c1, c2, (hQb_inv n' hI).mpr c3, c4, c5⟩
    -- Step 6.5: Per-J bound ≤ h / L^(A_eff + 5) via Vaughan split + Type I + Type II
    have hper_J : ∀ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
        |∑ n' ∈ (Ioo 0 h).filter (fun n' =>
            n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
            ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
          (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
            (moebius (ChowlaCore.roughPart z n') : ℝ) *
            (if (∀ p ∈ g_sm, ¬ p ∣ h - n') ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (h - n')
             then (ArithmeticFunction.liouville (h - n') : ℝ) else 0)| ≤
        (h : ℝ) / L ^ (A_eff + 5) := by
      intro J hJ
      rcases mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
      have hJne : J.Nonempty := card_pos.mp (by omega)
      set m_max := J.max' hJne
      set Avoid : Finset ℕ := (range m_max) \ J
      have hAvoid_sub : Avoid ⊆ range (ChowlaPoolTypeI.poolB ε H) := fun j hj => by
        have hlt : j < m_max := mem_range.mp (mem_sdiff.mp hj).1
        have hmB : m_max < ChowlaPoolTypeI.poolB ε H := mem_range.mp (hJsub (Finset.max'_mem J hJne))
        exact mem_range.mpr (by omega)
      have hDisj : Disjoint J Avoid := Finset.disjoint_sdiff
      have hphi_iff : ∀ v : ℕ,
          ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J v ↔
          ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
           (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v)) := fun v => by
        unfold ChowlaCore.phiJ; constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun j hj => ?_⟩
          rcases mem_sdiff.mp hj with ⟨hjr, hjnot⟩
          exact h2 j ⟨m_max, Finset.max'_mem J hJne, mem_range.mp hjr⟩ hjnot
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun j ⟨m, hm, hjm⟩ hjnot => ?_⟩
          have hle : m ≤ m_max := Finset.le_max' J m hm
          exact h2 j (mem_sdiff.mpr ⟨mem_range.mpr (by omega), hjnot⟩)
      let F_J_R : ℕ → ℝ := fun v =>
        if (∀ p ∈ g_sm, ¬ p ∣ v) ∧ ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
          (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v)) then (ArithmeticFunction.liouville v : ℝ) else 0
      have hcongr_F :
          (∑ n' ∈ (Ioo 0 h).filter (fun n' =>
              n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
              ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
            (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
              (moebius (ChowlaCore.roughPart z n') : ℝ) *
              (if (∀ p ∈ g_sm, ¬ p ∣ h - n') ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (h - n')
               then (ArithmeticFunction.liouville (h - n') : ℝ) else 0)) =
          ∑ n' ∈ (Ioo 0 h).filter (fun n' =>
              n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
              ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
            (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
              (moebius (ChowlaCore.roughPart z n') : ℝ) * F_J_R (h - n') :=
        sum_congr rfl fun n' _ => by dsimp only [F_J_R]; simp only [hphi_iff]
      rw [hcongr_F]
      -- Vaughan smooth-rough split
      have hvaugh := vaughan_smooth_rough_split (S₀ := S₀) hh1 hW1 g_sm
        (fun p hp => ⟨(hg_sm_props p hp).1, (hg_sm_props p hp).2.2⟩) Q_b F_J_R
      dsimp only at hvaugh
      rw [hvaugh]
      -- Type I bound (adapt g_sm = ∅)
      have hTypeI_raw := hTypeI_all H h hH_tI hhdvd hh_lo J Avoid hJsub hJcard hAvoid_sub
      have hTypeI_g :
          let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
          ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime h → (q : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ) →
            N₁ ≤ N₂ → q * N₂ < h →
            |∑ m ∈ Ioc N₁ N₂,
              if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - q * m) ∧
                 ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - q * m)) ∧
                  (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - q * m)))
              then (ArithmeticFunction.liouville (h - q * m) : ℝ) else 0| ≤
              ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (h : ℝ) ^ (85 / 100 : ℝ) := by
        dsimp only
        intro q N₁ N₂ hq hqH hq_le hN hbound
        have hraw := hTypeI_raw q N₁ N₂ hq hqH hq_le hN hbound
        have hsum_eq :
            (∑ m ∈ Ioc N₁ N₂,
              if m.Coprime h ∧ (∀ p ∈ (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h), ¬ p ∣ m) ∧
                 (∀ p ∈ g_sm, ¬ p ∣ h - q * m) ∧
                 ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - q * m)) ∧
                  (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - q * m)))
              then (ArithmeticFunction.liouville (h - q * m) : ℝ) else 0) =
            (∑ m ∈ Ioc N₁ N₂,
              if m.Coprime h ∧ (∀ p ∈ (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h), ¬ p ∣ m) ∧
                 ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - q * m)) ∧
                  (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - q * m)))
              then (ArithmeticFunction.liouville (h - q * m) : ℝ) else 0) :=
          sum_congr rfl fun m _ => by
            simp only [g_sm, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
        rw [hsum_eq]
        exact hraw
      dsimp only at hTypeI_g
      have hTI := typeI_total_bound (ε := ε) (A_t := A_t) (k := k)
        (by omega) hh1 hS₀1 hW1 hLpos hS₀_le_H (by omega) hprod_le_I
        g_sm hg_sm_props Q_b J Avoid hJsub hJcard hAvoid_sub hTypeI_g
      dsimp only at hTI
      -- Build pool P, lam, J_ram from J
      obtain ⟨P, lam, J_ram, _hJram_sub, hV_eq, hV_bd, hpool, hlam_lo, hsep, hcard_lam, hlam_p, hFac_all⟩ :=
        build_pool_data_of_3k hε0 hε1 (by omega) hhdvd hk1 J hJ (hMertens_all H hH_m)
      have hFac := hFac_all g_sm hg_sm_H Avoid hDisj
      dsimp only at hFac
      let F_q : ℕ → ℂ := fun q =>
        if (∀ p ∈ g_sm, ¬ p ∣ q) ∧ ((∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH ε H j q) ∧
          (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j q)) then ((-1 : ℂ) ^ k) * ((ArithmeticFunction.liouville q : ℤ) : ℂ) else 0
      -- Verify auxiliary pool size bounds: p^2 ≤ W and a < 2^(⌊2*L⌋₊ + 1)
      have hp2_le_W : ∀ i : Fin k, ∀ p ∈ P.pool i, p ^ 2 ≤ W := fun i p hp => by
        have hpb := hpool i p hp
        have h1 : 2 * L ^ (1 / 2 - ε / 8) ≤ L / 100 := by
          have h200 : (200 : ℝ) ≤ L ^ (1 / 2 + ε / 8) := by
            calc (200 : ℝ) ≤ 1000 := by norm_num
              _ ≤ L ^ (1 / 2 : ℝ) := hL_1_2
              _ ≤ L ^ (1 / 2 + ε / 8) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have hmul := mul_le_mul_of_nonneg_left h200 (Real.rpow_nonneg hLpos.le (1 / 2 - ε / 8))
          rw [← Real.rpow_add hLpos, show (1 / 2 - ε / 8) + (1 / 2 + ε / 8) = 1 by ring, Real.rpow_one] at hmul
          linarith
        have h2 : ((p ^ 2 : ℕ) : ℝ) ≤ (W : ℝ) := by
          push_cast
          calc (p : ℝ) ^ 2 ≤ (Real.exp (L ^ (1 / 2 - ε / 8))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg p) hpb.2.2 2
            _ = Real.exp (2 * L ^ (1 / 2 - ε / 8)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
            _ ≤ Real.exp (L / 100) := Real.exp_le_exp.mpr h1
            _ ≤ (W : ℝ) := hh_rpow_50.trans hW_ge
        exact_mod_cast h2
      have ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ (⌊2 * L⌋₊ + 1) := fun a ha => by
        rcases mem_image.mp ha with ⟨tup, htup, rfl⟩
        have hmem := Fintype.mem_piFinset.mp htup
        have hprod_R : ((∏ i : Fin k, tup i : ℕ) : ℝ) ≤ Real.exp (L / 2) := by
          rw [Nat.cast_prod]
          have hle : ∏ i : Fin k, (tup i : ℝ) ≤ ∏ _i : Fin k, Real.exp (L ^ (1 / 2 - ε / 8)) := by
            gcongr with i _
            exact (hpool i _ (hmem i)).2.2
          refine hle.trans ?_
          rw [prod_const, card_fin, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have h1 : (k : ℝ) * L ^ (1 / 2 - ε / 8) ≤ L / 2 := by
            have hle2 : L ^ (1 / 2 - ε / 8) ≤ L ^ (1 - ε / 16) :=
              Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            have hmul := mul_le_mul_of_nonneg_left (show 200 * (k : ℝ) ≤ L ^ (ε / 16) by linarith only [hLeps16])
              (Real.rpow_nonneg hLpos.le (1 - ε / 16))
            rw [← Real.rpow_add hLpos, show (1 - ε / 16) + ε / 16 = 1 by ring, Real.rpow_one] at hmul
            have hkm : (k : ℝ) * L ^ (1 / 2 - ε / 8) ≤ (k : ℝ) * L ^ (1 - ε / 16) :=
              mul_le_mul_of_nonneg_left hle2 (Nat.cast_nonneg k)
            linarith only [hmul, hkm, hLpos]
          exact h1
        have h2pow : Real.exp L < ((2 ^ (⌊2 * L⌋₊ + 1) : ℕ) : ℝ) := by
          have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
              rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]; linarith only [Real.exp_one_lt_d9]
            have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
            calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
              _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
          have hgt : 2 * L < ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
          have hmul : L < ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 := by nlinarith only [hgt, hlog2_ge, hLpos]
          rw [← Real.log_pow (2 : ℝ) (⌊2 * L⌋₊ + 1)] at hmul
          have hexp := Real.exp_lt_exp.mpr hmul
          rw [Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (⌊2 * L⌋₊ + 1))] at hexp
          exact_mod_cast hexp
        have hltR : ((∏ i : Fin k, tup i : ℕ) : ℝ) < ((2 ^ (⌊2 * L⌋₊ + 1) : ℕ) : ℝ) :=
          hprod_R.trans_lt ((Real.exp_lt_exp.mpr (by linarith only [hLpos])).trans h2pow)
        exact_mod_cast hltR
      have hTdiv_ge : 2 ≤ ⌊L ^ C_beta⌋₊ := by
        have h1 : (2 : ℝ) ≤ L ^ C_beta :=
          (by linarith only [hL_1e6] : (2 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
            (Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [C_beta]; linarith only [hAeff10])))
        exact Nat.le_floor h1
      have hκW : 2 / (W : ℝ) ≤ 1 / L ^ A_box := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hW1) (Real.rpow_pos_of_pos hLpos _), one_mul]
        have h1 : 2 * L ^ A_box ≤ 10 ^ 6 * L ^ (A_box + C_beta + A_eff + 20) := by
          have hle := Real.rpow_le_rpow_of_exponent_le hL1 (show A_box ≤ A_box + C_beta + A_eff + 20 by dsimp [C_beta]; linarith only [hAeff10])
          have hnn : 0 ≤ L ^ (A_box + C_beta + A_eff + 20) := by positivity
          linarith only [hle, hnn]
        exact h1.trans (hE2.trans ((Real.exp_le_exp.mpr (by linarith only [hLpos] : L / 200 ≤ L / 100)).trans (hh_rpow_50.trans hW_ge)))
      have hpMin4 : 4 ≤ Real.exp (L ^ (ε / 8)) := by
        have hLA1 : (1 : ℝ) ≤ L ^ (A_box + C_beta + A_eff + 20) := Real.one_le_rpow hL1 (by dsimp [A_box, C_beta]; linarith only [hAeff10])
        have h4 : (4 : ℝ) ≤ 10 ^ 6 * ((k : ℝ) + 1) * L ^ (A_box + C_beta + A_eff + 20) := by
          have hk1' : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
          nlinarith only [hLA1, hk1']
        exact h4.trans hE1
      -- Invoke typeII_total_bound!
      have hTII := typeII_total_bound (ε := ε) (A0 := A0) (A_pos := A_pos) (A_t := A_t)
        (A_box := A_box) (C_beta := C_beta) (H := H) (h := h) (z := z) (S₀ := S₀) (W := W) (k := k)
        hε0 hH100 hh4 hh_le_H hS₀1 hS₀_le_H hW4 h2W_le_H hW_ge hprod_le
        (by dsimp [A_pos, A_box, C_beta]; linarith) (by dsimp [C_beta]; linarith) (by dsimp [A_box, C_beta]; linarith)
        (by linarith) hTdiv_ge hκW rfl P hV_bd
        (fun i p hp => ⟨(hpool i p hp).1, (hpool i p hp).2.1, hp2_le_W i p hp⟩)
        hpMin4 ha_lt g_sm hg_sm_props Q_b J Avoid hJsub hJcard hAvoid_sub
        F_q hFac.2.1 hFac.2.2.1 hFac.2.2.2 hTypeI_g
        (fun M N β j hWM hWN hMN hβ_bd hβ_cop _ =>
          hMaj_all H h M N P β j hH_maj hhdvd hh_lo (by omega) (by omega) hMN
            (hW_ge.trans (by exact_mod_cast hWM)) (hW_ge.trans (by exact_mod_cast hWN))
            hV_eq (fun i => (hV_bd i).1) hpool hβ_bd hβ_cop)
        (fun M N β j hWM hWN hMN hMN_lo hβ_bd hβ_cop _ =>
          hMin_all H h M N P lam
            (fun m => (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 z m)
            β j hH_min hhdvd hh_lo (by omega) (by omega) hMN_lo (by omega)
            (hW_ge.trans (by exact_mod_cast hWM)) (hW_ge.trans (by exact_mod_cast hWN))
            hV_eq hV_bd hpool hlam_lo hsep hcard_lam hlam_p
            (fun m _ => by
              rw [norm_mul, norm_mul]
              have h1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
              have h2 : ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
                rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
              have h3 : ‖GoldbachQuasiRh.q25 z m‖ ≤ 1 := by unfold GoldbachQuasiRh.q25; split_ifs <;> simp
              have h12 : ‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 :=
                (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
              exact (mul_le_mul h12 h3 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
            (fun m _ hnz => by
              have hc1 : m.Coprime h := by by_contra hnc; rw [if_neg hnc, zero_mul, zero_mul] at hnz; exact hnz rfl
              have hc2 : ∀ p ∈ m.primeFactors, z < p := by
                unfold GoldbachQuasiRh.q25 at hnz
                split_ifs at hnz with hc
                · exact hc
                · rw [mul_zero] at hnz; exact absurd rfl hnz
              exact ⟨hc1, hc2⟩)
            hβ_bd hβ_cop)
      dsimp only at hTII
      -- Cleanly bound EVERY term of hTI + hTII by (h : ℝ) / L^(A_eff + 5)
      set κ : ℝ := 1 / L ^ A_box
      set K : ℕ := ⌈Real.log (h : ℝ) / Real.log (1 + κ)⌉₊ + 1
      have hK_le : (K : ℝ) ≤ L ^ (A_box + 2) := by
        have hκ0 : 0 < κ := by dsimp [κ]; positivity
        have hκ1 : κ ≤ 1 := by
          dsimp [κ]; exact div_le_one_of_le₀ (Real.one_le_rpow hL1 (by dsimp [A_box, C_beta]; linarith)) (by positivity)
        have hlog1κ := kcl_log_one_add_ge_half hκ0 hκ1
        have hlogh_le : Real.log (h : ℝ) ≤ L := Real.log_le_log hhpos (by exact_mod_cast hh_le_H)
        have hdiv : Real.log (h : ℝ) / Real.log (1 + κ) ≤ 2 * L ^ (A_box + 1) := by
          calc Real.log (h : ℝ) / Real.log (1 + κ)
              ≤ L / (κ / 2) := div_le_div₀ hLpos.le hlogh_le (by positivity) hlog1κ
            _ = 2 * L * L ^ A_box := by dsimp [κ]; field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
            _ = 2 * L ^ (A_box + 1) := by
                rw [mul_assoc, mul_comm L (L ^ A_box)]
                conv_lhs => arg 2; arg 2; rw [← Real.rpow_one L]
                rw [← Real.rpow_add hLpos]
        have hceil : (K : ℝ) ≤ 2 * L ^ (A_box + 1) + 2 := by
          dsimp [K]; push_cast
          linarith [Nat.ceil_lt_add_one (show 0 ≤ Real.log (h : ℝ) / Real.log (1 + κ) by
            have := Real.log_nonneg (show (1 : ℝ) ≤ (h : ℝ) by exact_mod_cast hh1)
            have := Real.log_pos (show 1 < 1 + κ by linarith)
            positivity)]
        have h1 : 2 * L ^ (A_box + 1) + 2 ≤ 4 * L ^ (A_box + 1) := by
          have : (1 : ℝ) ≤ L ^ (A_box + 1) := Real.one_le_rpow hL1 (by dsimp [A_box, C_beta]; linarith)
          linarith
        have h2 : 4 * L ^ (A_box + 1) ≤ L ^ (A_box + 2) := by
          have heq : L ^ (A_box + 2) = L * L ^ (A_box + 1) := by
            conv_rhs => arg 1; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos]; congr 1; ring
          rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have h1L : 1 + L ≤ 2 * L := by linarith
      have hterm_TI1 : (h : ℝ) * (1 + L) ^ 3 / L ^ A_t ≤ (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by
        have h1 : (1 + L) ^ 3 ≤ 8 * L ^ (3 : ℝ) := by
          calc (1 + L) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ (by positivity) h1L 3
            _ = 8 * L ^ (3 : ℕ) := by ring
            _ = 8 * L ^ (3 : ℝ) := by rw [← Real.rpow_natCast L 3]; norm_num
        have h2 : 8 * L ^ (3 : ℝ) / L ^ A_t ≤ (1 / 16 : ℝ) / L ^ (A_eff + 5) := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _)]
          have hmul : L ^ (3 : ℝ) * L ^ (A_eff + 5) = L ^ (A_eff + 8) := by rw [← Real.rpow_add hLpos]; congr 1; ring
          rw [mul_assoc, hmul]
          have hL7 : (128 : ℝ) * L ^ (A_eff + 8) ≤ L ^ A_t := by
            have heq : L ^ A_t = L ^ (7 : ℝ) * L ^ (A_eff + 8) := by
              rw [← Real.rpow_add hLpos]; congr 1; dsimp [A_t]; ring
            rw [heq]
            have h128 : (128 : ℝ) ≤ L ^ (7 : ℝ) :=
              (by linarith : (128 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
            exact mul_le_mul_of_nonneg_right h128 (by positivity)
          linarith
        calc (h : ℝ) * (1 + L) ^ 3 / L ^ A_t
            ≤ (h : ℝ) * (8 * L ^ (3 : ℝ)) / L ^ A_t := by gcongr
          _ = (h : ℝ) * (8 * L ^ (3 : ℝ) / L ^ A_t) := by ring
          _ ≤ (h : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg h)
          _ = (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by ring
      have hterm_div : 4 * (h : ℝ) * (1 + L) ^ 7 / L ^ C_beta ≤ (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by
        have h1 : (1 + L) ^ 7 ≤ 128 * L ^ (7 : ℝ) := by
          calc (1 + L) ^ 7 ≤ (2 * L) ^ 7 := pow_le_pow_left₀ (by positivity) h1L 7
            _ = 128 * L ^ (7 : ℕ) := by ring
            _ = 128 * L ^ (7 : ℝ) := by rw [← Real.rpow_natCast L 7]; norm_num
        have h2 : 512 * L ^ (7 : ℝ) / L ^ C_beta ≤ (1 / 16 : ℝ) / L ^ (A_eff + 5) := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _)]
          have hmul : L ^ (7 : ℝ) * L ^ (A_eff + 5) = L ^ (A_eff + 12) := by rw [← Real.rpow_add hLpos]; congr 1; ring
          rw [mul_assoc, hmul]
          have hL3 : (8192 : ℝ) * L ^ (A_eff + 12) ≤ L ^ C_beta := by
            have heq : L ^ C_beta = L ^ (3 : ℝ) * L ^ (A_eff + 12) := by
              rw [← Real.rpow_add hLpos]; congr 1; dsimp [C_beta]; ring
            rw [heq]
            have h8k : (8192 : ℝ) ≤ L ^ (3 : ℝ) :=
              (by linarith : (8192 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
            exact mul_le_mul_of_nonneg_right h8k (by positivity)
          linarith
        calc 4 * (h : ℝ) * (1 + L) ^ 7 / L ^ C_beta
            ≤ 4 * (h : ℝ) * (128 * L ^ (7 : ℝ)) / L ^ C_beta := by gcongr
          _ = (h : ℝ) * (512 * L ^ (7 : ℝ) / L ^ C_beta) := by ring
          _ ≤ (h : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg h)
          _ = (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by ring
      have hterm_bnd :
          L ^ C_beta * (h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3) ≤
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by
        have h3h_le : 3 / (h : ℝ) ≤ κ := by
          dsimp [κ]
          rw [div_le_div_iff₀ hhpos (Real.rpow_pos_of_pos hLpos _), one_mul]
          have h1 : 3 * L ^ A_box ≤ 10 ^ 6 * L ^ (A_box + C_beta + A_eff + 20) := by
            have := Real.rpow_le_rpow_of_exponent_le hL1 (show A_box ≤ A_box + C_beta + A_eff + 20 by dsimp [C_beta]; linarith)
            have hnn : 0 ≤ L ^ (A_box + C_beta + A_eff + 20) := Real.rpow_nonneg hLpos.le _
            linarith
          exact h1.trans (hE2.trans ((Real.exp_le_exp.mpr (by linarith : L / 200 ≤ L / 2)).trans hh_ge_half))
        have hsq_in : (12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3 ≤ (16 * L ^ (2 - A_box / 2)) ^ 2 := by
          have h1 : (12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3 ≤ (13 * κ) * (8 * L ^ (3 : ℝ)) := by
            have h1L3 : (1 + L) ^ 3 ≤ 8 * L ^ (3 : ℝ) := by
              calc (1 + L) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ (by positivity) h1L 3
                _ = 8 * L ^ (3 : ℕ) := by ring
                _ = 8 * L ^ (3 : ℝ) := by rw [← Real.rpow_natCast L 3]; norm_num
            exact mul_le_mul (by linarith) h1L3 (by positivity) (by positivity)
          have h2 : (13 * κ) * (8 * L ^ (3 : ℝ)) = 104 * L ^ (3 - A_box) := by
            dsimp [κ]; rw [Real.rpow_sub hLpos]; ring
          have h3 : (16 * L ^ (2 - A_box / 2)) ^ 2 = 256 * L ^ (4 - A_box) := by
            rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hLpos.le]
            congr 1 <;> [norm_num; (congr 1; push_cast; ring)]
          rw [h2] at h1; rw [h3]
          have hL34 : L ^ (3 - A_box) ≤ L ^ (4 - A_box) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have hnn : 0 ≤ L ^ (4 - A_box) := by positivity
          linarith
        have hsqrt : Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3) ≤ 16 * L ^ (2 - A_box / 2) :=
          (Real.sqrt_le_sqrt hsq_in).trans_eq (Real.sqrt_sq (by positivity))
        have hpow_le : L ^ C_beta * (16 * L ^ (2 - A_box / 2)) ≤ (1 / 16 : ℝ) / L ^ (A_eff + 5) := by
          have heq : L ^ C_beta * (16 * L ^ (2 - A_box / 2)) = 16 * L ^ (-(A_eff + 13)) := by
            rw [mul_left_comm, ← Real.rpow_add hLpos]
            congr 2; dsimp [A_box, C_beta]; ring
          rw [heq, Real.rpow_neg hLpos.le, ← div_eq_mul_inv,
            div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _)]
          have hL8 : (256 : ℝ) * L ^ (A_eff + 5) ≤ L ^ (A_eff + 13) := by
            have heq2 : L ^ (A_eff + 13) = L ^ (8 : ℝ) * L ^ (A_eff + 5) := by
              rw [← Real.rpow_add hLpos]; congr 1; ring
            rw [heq2]
            have h256 : (256 : ℝ) ≤ L ^ (8 : ℝ) :=
              (by linarith : (256 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
            exact mul_le_mul_of_nonneg_right h256 (by positivity)
          linarith
        calc L ^ C_beta * (h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3)
            ≤ L ^ C_beta * (h : ℝ) * (16 * L ^ (2 - A_box / 2)) := by gcongr
          _ = (h : ℝ) * (L ^ C_beta * (16 * L ^ (2 - A_box / 2))) := by ring
          _ ≤ (h : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg h)
          _ = (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by ring
      have hterm_dyad :
          (K : ℝ) * (2 * L) *
            (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2) +
             8 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8)) +
             (h : ℝ) * L ^ (C_beta - A_pos - 5)) ≤
          (3 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by
        have hK2L : (K : ℝ) * (2 * L) ≤ 2 * L ^ (A_box + 3) := by
          have heq : L ^ (A_box + 2) * L = L ^ (A_box + 3) := by
            conv_lhs => arg 2; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos]; congr 1; ring
          calc (K : ℝ) * (2 * L) ≤ L ^ (A_box + 2) * (2 * L) := mul_le_mul_of_nonneg_right hK_le (by positivity)
            _ = 2 * (L ^ (A_box + 2) * L) := by ring
            _ = 2 * L ^ (A_box + 3) := by rw [heq]
        -- Subterm 1: main dyadic Ramare bound
        have hs1 : (2 * L ^ (A_box + 3)) * (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2)) ≤
            (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by
          have hfl : ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) ≤ 3 * L := by
            push_cast; linarith [Nat.floor_le (show 0 ≤ 2 * L by positivity)]
          have h1 : (2 * L ^ (A_box + 3)) * (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2)) ≤
              (h : ℝ) * ((36 * (3 : ℝ) ^ k) * L ^ (-(A_eff + 16))) := by
            have hpow : L ^ (A_box + 3) * L * L ^ (-A_pos / 2) = L ^ (-(A_eff + 16)) := by
              conv_lhs => arg 1; arg 2; rw [← Real.rpow_one L]
              rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
              congr 1; dsimp [A_pos]; ring
            calc _ ≤ (2 * L ^ (A_box + 3)) * (6 * (3 * L) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2)) := by gcongr
              _ = (h : ℝ) * ((36 * (3 : ℝ) ^ k) * (L ^ (A_box + 3) * L * L ^ (-A_pos / 2))) := by ring
              _ = (h : ℝ) * ((36 * (3 : ℝ) ^ k) * L ^ (-(A_eff + 16))) := by rw [hpow]
          have h2 : (36 * (3 : ℝ) ^ k) * L ^ (-(A_eff + 16)) ≤ (1 / 16 : ℝ) / L ^ (A_eff + 5) := by
            have h36 : 36 * (3 : ℝ) ^ k ≤ (1 / 16 : ℝ) * L := by linarith
            calc (36 * (3 : ℝ) ^ k) * L ^ (-(A_eff + 16))
                ≤ ((1 / 16 : ℝ) * L) * L ^ (-(A_eff + 16)) :=
                  mul_le_mul_of_nonneg_right h36 (by positivity)
              _ = (1 / 16 : ℝ) * (L * L ^ (-(A_eff + 16))) := by ring
              _ = (1 / 16 : ℝ) * L ^ (-(A_eff + 15)) := by
                  conv_lhs => arg 2; arg 1; rw [← Real.rpow_one L]
                  rw [← Real.rpow_add hLpos]; congr 2; ring
              _ ≤ (1 / 16 : ℝ) * L ^ (-(A_eff + 5)) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by norm_num)
              _ = (1 / 16 : ℝ) / L ^ (A_eff + 5) := by rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg h)).trans_eq (by ring))
        -- Subterm 2: p^2 excision
        have hs2 : (2 * L ^ (A_box + 3)) * (8 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8))) ≤
            (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by
          have h1 : 16 * (k : ℝ) * L ^ (A_box + 3) * L ^ C_beta / Real.exp (L ^ (ε / 8)) ≤ (1 / 16 : ℝ) / L ^ (A_eff + 5) := by
            rw [div_le_div_iff₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hLpos _)]
            have hpow : L ^ (A_box + 3) * L ^ C_beta * L ^ (A_eff + 5) ≤ L ^ (A_box + C_beta + A_eff + 20) := by
              rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
              exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            have hcoef : 256 * (k : ℝ) ≤ 10 ^ 6 * ((k : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
            have hmul : 256 * (k : ℝ) * (L ^ (A_box + 3) * L ^ C_beta * L ^ (A_eff + 5)) ≤ Real.exp (L ^ (ε / 8)) :=
              (mul_le_mul hcoef hpow (by positivity) (by positivity)).trans hE1
            linarith [show 16 * (k : ℝ) * L ^ (A_box + 3) * L ^ C_beta * L ^ (A_eff + 5) =
              (1 / 16 : ℝ) * (256 * (k : ℝ) * (L ^ (A_box + 3) * L ^ C_beta * L ^ (A_eff + 5))) by ring]
          calc _ = (h : ℝ) * (16 * (k : ℝ) * L ^ (A_box + 3) * L ^ C_beta / Real.exp (L ^ (ε / 8))) := by ring
            _ ≤ (h : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg h)
            _ = (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by ring
        -- Subterm 3: small-MN trivial bound
        have hs3 : (2 * L ^ (A_box + 3)) * ((h : ℝ) * L ^ (C_beta - A_pos - 5)) ≤
            (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by
          have h1 : 2 * L ^ (A_box + 3) * L ^ (C_beta - A_pos - 5) ≤ (1 / 16 : ℝ) / L ^ (A_eff + 5) := by
            rw [mul_assoc, ← Real.rpow_add hLpos]
            have hle : L ^ (A_box + 3 + (C_beta - A_pos - 5)) ≤ L ^ (-(A_eff + 6)) :=
              Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A_pos, A_box, C_beta]; linarith)
            calc 2 * L ^ (A_box + 3 + (C_beta - A_pos - 5))
                ≤ 2 * L ^ (-(A_eff + 6)) := mul_le_mul_of_nonneg_left hle (by norm_num)
              _ = (2 / L) * (1 / L ^ (A_eff + 5)) := by
                  rw [Real.rpow_neg hLpos.le, show A_eff + 6 = (A_eff + 5) + 1 by ring,
                    Real.rpow_add hLpos, Real.rpow_one]; ring
              _ ≤ (1 / 16 : ℝ) * (1 / L ^ (A_eff + 5)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  rw [div_le_iff₀ hLpos]; linarith
              _ = (1 / 16 : ℝ) / L ^ (A_eff + 5) := by ring
          calc _ = (h : ℝ) * (2 * L ^ (A_box + 3) * L ^ (C_beta - A_pos - 5)) := by ring
            _ ≤ (h : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg h)
            _ = (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by ring
        calc (K : ℝ) * (2 * L) * _
            ≤ (2 * L ^ (A_box + 3)) * _ := mul_le_mul_of_nonneg_right hK2L (by positivity)
          _ = (2 * L ^ (A_box + 3)) * (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2)) +
              (2 * L ^ (A_box + 3)) * (8 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8))) +
              (2 * L ^ (A_box + 3)) * ((h : ℝ) * L ^ (C_beta - A_pos - 5)) := by ring
          _ ≤ (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
              (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
              (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by
              exact add_le_add (add_le_add hs1 hs2) hs3
          _ = (3 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by ring
      have hterm_sing : (2 * L) * L ^ C_beta * ((h : ℝ) / (W : ℝ)) ≤ (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by
        have h1 : 2 * L * L ^ C_beta / (W : ℝ) ≤ (1 / 16 : ℝ) / L ^ (A_eff + 5) := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hW1) (Real.rpow_pos_of_pos hLpos _)]
          have hpow : L * L ^ C_beta * L ^ (A_eff + 5) ≤ L ^ (A_box + C_beta + A_eff + 20) := by
            conv_lhs => arg 1; arg 1; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A_box, C_beta]; linarith)
          have hW_big : 32 * (L * L ^ C_beta * L ^ (A_eff + 5)) ≤ (W : ℝ) :=
            (mul_le_mul (by norm_num) hpow (by positivity) (by positivity)).trans
              (hE2.trans ((Real.exp_le_exp.mpr (by linarith : L / 200 ≤ L / 100)).trans (hh_rpow_50.trans hW_ge)))
          linarith
        calc _ = (h : ℝ) * (2 * L * L ^ C_beta / (W : ℝ)) := by ring
          _ ≤ (h : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg h)
          _ = (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by ring
      have hterm_h91 : (1 + (K : ℝ)) * (h : ℝ) ^ (91 / 100 : ℝ) ≤ (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
        have h1K : 1 + (K : ℝ) ≤ 2 * L ^ (A_box + 2) := by
          have : (1 : ℝ) ≤ L ^ (A_box + 2) := Real.one_le_rpow hL1 (by dsimp [A_box, C_beta]; linarith)
          linarith
        have hLA : 32 * L ^ (A_box + 2) * L ^ (A_eff + 5) ≤ (h : ℝ) ^ (9 / 100 : ℝ) := by
          have hpow : L ^ (A_box + 2) * L ^ (A_eff + 5) ≤ L ^ (A_box + C_beta + A_eff + 20) := by
            rw [← Real.rpow_add hLpos]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [C_beta]; linarith)
          have h1 : 32 * L ^ (A_box + 2) * L ^ (A_eff + 5) ≤ (h : ℝ) ^ (1 / 100 : ℝ) := by
            rw [mul_assoc]
            exact (mul_le_mul (by norm_num) hpow (by positivity) (by positivity)).trans (hE2.trans hh_rpow_100)
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh1) (by norm_num))
        have hmul : (1 + (K : ℝ)) * (h : ℝ) ^ (91 / 100 : ℝ) * L ^ (A_eff + 5) ≤ (1 / 16 : ℝ) * (h : ℝ) := by
          calc (1 + (K : ℝ)) * (h : ℝ) ^ (91 / 100 : ℝ) * L ^ (A_eff + 5)
              ≤ (2 * L ^ (A_box + 2)) * (h : ℝ) ^ (91 / 100 : ℝ) * L ^ (A_eff + 5) := by gcongr
            _ = (1 / 16 : ℝ) * ((32 * L ^ (A_box + 2) * L ^ (A_eff + 5)) * (h : ℝ) ^ (91 / 100 : ℝ)) := by ring
            _ ≤ (1 / 16 : ℝ) * ((h : ℝ) ^ (9 / 100 : ℝ) * (h : ℝ) ^ (91 / 100 : ℝ)) := by gcongr
            _ = (1 / 16 : ℝ) * (h : ℝ) := by
                rw [← Real.rpow_add hhpos, show (9 / 100 : ℝ) + 91 / 100 = 1 by norm_num, Real.rpow_one]
        linarith
      -- Combine Type I + Type II bounds!
      have htri_vaugh :
          |-(∑ s ∈ (Icc 1 S₀).filter (fun s =>
              ChowlaCore.isSmooth z s ∧ s ≤ S₀ ∧ s.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ s) ∧ Q_b s),
            ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
              (ArithmeticFunction.liouville s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
                ∑ m ∈ Ioc 0 ((h - 1) / (s * d₁ * d₂)),
                  if m.Coprime h ∧ (∀ p ∈ (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h), ¬ p ∣ m) ∧ W < d₁ * d₂ * m
                  then F_J_R (h - (s * d₁ * d₂) * m) else 0) +
           (∑ m ∈ Ioc W h, ∑ n ∈ Ioc W h,
              if m * n < h then
                (if m.Coprime h ∧ ChowlaCore.isRough z m then (moebius m : ℝ) else 0) *
                (if n.Coprime h ∧
                    (ChowlaCore.isSmooth z (ChowlaCore.smoothPart z n) ∧
                     ChowlaCore.smoothPart z n ≤ S₀ ∧ (ChowlaCore.smoothPart z n).Coprime h ∧
                     (∀ p ∈ g_sm, ¬ p ∣ ChowlaCore.smoothPart z n) ∧ Q_b (ChowlaCore.smoothPart z n)) ∧
                    W < ChowlaCore.roughPart z n
                  then (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n) : ℝ) *
                    (-(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0))
                  else 0) * F_J_R (h - m * n) else 0)| ≤
          (h : ℝ) * (1 + L) ^ 3 / L ^ A_t + (h : ℝ) ^ (91 / 100 : ℝ) +
          (4 * (h : ℝ) * (1 + L) ^ 7 / L ^ C_beta +
           L ^ C_beta * (h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3) +
           (K : ℝ) * (2 * L) *
             (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2) +
              8 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8)) +
              (h : ℝ) * L ^ (C_beta - A_pos - 5)) +
           (2 * L) * L ^ C_beta * ((h : ℝ) / (W : ℝ)) +
           (h : ℝ) * (1 + L) ^ 3 / L ^ A_t + (K : ℝ) * (h : ℝ) ^ (91 / 100 : ℝ)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        exact add_le_add hTI hTII
      refine htri_vaugh.trans ?_
      have hpos_rhs : 0 ≤ (h : ℝ) / L ^ (A_eff + 5) := by positivity
      have h91 : (h : ℝ) ^ (91 / 100 : ℝ) + (K : ℝ) * (h : ℝ) ^ (91 / 100 : ℝ) =
          (1 + (K : ℝ)) * (h : ℝ) ^ (91 / 100 : ℝ) := by ring
      have hsum9 :
          (h : ℝ) * (1 + L) ^ 3 / L ^ A_t +
          (h : ℝ) * (1 + L) ^ 3 / L ^ A_t +
          4 * (h : ℝ) * (1 + L) ^ 7 / L ^ C_beta +
          L ^ C_beta * (h : ℝ) * Real.sqrt ((12 * κ + 3 / (h : ℝ)) * (1 + L) ^ 3) +
          (K : ℝ) * (2 * L) *
            (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (h : ℝ) * L ^ (-A_pos / 2) +
             8 * (k : ℝ) * L ^ C_beta * (h : ℝ) / Real.exp (L ^ (ε / 8)) +
             (h : ℝ) * L ^ (C_beta - A_pos - 5)) +
          (2 * L) * L ^ C_beta * ((h : ℝ) / (W : ℝ)) +
          (1 + (K : ℝ)) * (h : ℝ) ^ (91 / 100 : ℝ) ≤
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (3 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) := by
        exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hterm_TI1 hterm_TI1) hterm_div) hterm_bnd) hterm_dyad) hterm_sing) hterm_h91
      have hsum_eq :
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (3 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) +
          (1 / 16 : ℝ) * (h : ℝ) / L ^ (A_eff + 5) =
          (9 / 16 : ℝ) * ((h : ℝ) / L ^ (A_eff + 5)) := by ring
      linarith only [h91, hsum9, hsum_eq, hpos_rhs]
    -- Step 6.6: Sum hper_J over J ∈ powersetCard (3*k), then combine with htrim_SR + hexc_nsq
    have hmain_bound :
        |∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
          (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)| ≤
        (h : ℝ) / L ^ (A_eff + 4) := by
      rw [hpart_J]
      calc _ ≤ ∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
              |∑ n' ∈ (Ioo 0 h).filter (fun n' =>
                  n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
                  ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
                (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
                  (moebius (ChowlaCore.roughPart z n') : ℝ) *
                  (if (∀ p ∈ g_sm, ¬ p ∣ h - n') ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (h - n')
                   then (ArithmeticFunction.liouville (h - n') : ℝ) else 0)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k), ((h : ℝ) / L ^ (A_eff + 5)) :=
            sum_le_sum hper_J
        _ = (((range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k)).card : ℝ) * ((h : ℝ) / L ^ (A_eff + 5)) := by simp
        _ ≤ L * ((h : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_right hJ_card_le_L (by positivity)
        _ = (h : ℝ) / L ^ (A_eff + 4) := by
            have heq : L ^ (A_eff + 5) = L * L ^ (A_eff + 4) := by
              conv_rhs => arg 1; rw [← Real.rpow_one L]
              rw [← Real.rpow_add hLpos]; congr 1; ring
            rw [heq]; field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos (A_eff + 4)).ne']
    have htri1 :
        |∑ n' ∈ S_g, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)| ≤
        |(∑ n' ∈ S_g, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)) -
         (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ))| +
        |(∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)) -
         (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
           (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ))| +
        |∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
          (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)| := by
      have h1 := abs_add_le
        ((∑ n' ∈ S_g, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)) -
         (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)))
        (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ))
      rw [sub_add_cancel] at h1
      have h2 := abs_add_le
        ((∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)) -
         (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
           (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ)))
        (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
          (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (h - n') : ℝ))
      rw [sub_add_cancel] at h2
      linarith
    refine htri1.trans ?_
    calc _ ≤ 2 * (h : ℝ) / L ^ (A_eff + 4) + (h : ℝ) / L ^ (A_eff + 4) + (h : ℝ) / L ^ (A_eff + 4) := by
          exact add_le_add (add_le_add htrim_SR (hexc_nsq.trans hnsq_small)) hmain_bound
      _ = 4 * (h : ℝ) / L ^ (A_eff + 4) := by ring
  -- Step 7: Sum hper_g over g ≤ G₀ using sum_all_divisors_inv_le (≤ 64 * L)
  have hmain_g :
      |∑ g ∈ H.divisors.filter (fun g => g ≤ G₀),
        ∑ n' ∈ (Ioo 0 (H / g)).filter (fun n' =>
            n'.Coprime (H / g) ∧ P_typ (H / g - n') ∧ Q_b n'),
          (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (H / g - n') : ℝ)| ≤
      (1 / 2 : ℝ) * (H : ℝ) / L ^ A := by
    have hinv := sum_all_divisors_inv_le H (by omega)
    have hsum1 :
        |∑ g ∈ H.divisors.filter (fun g => g ≤ G₀),
          ∑ n' ∈ (Ioo 0 (H / g)).filter (fun n' =>
              n'.Coprime (H / g) ∧ P_typ (H / g - n') ∧ Q_b n'),
            (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (H / g - n') : ℝ)| ≤
        (4 * (H : ℝ) / L ^ (A_eff + 4)) *
          ∑ g ∈ H.divisors, (1 : ℝ) / (g : ℝ) := by
      calc _ ≤ ∑ g ∈ H.divisors.filter (fun g => g ≤ G₀),
                (4 * ((H / g : ℕ) : ℝ) / L ^ (A_eff + 4)) :=
              (abs_sum_le_sum_abs _ _).trans (sum_le_sum hper_g)
        _ ≤ ∑ g ∈ H.divisors.filter (fun g => g ≤ G₀),
                (4 * (H : ℝ) / L ^ (A_eff + 4)) * ((1 : ℝ) / (g : ℝ)) := by
              refine sum_le_sum fun g hg => ?_
              have hgH : g ∣ H := (Nat.mem_divisors.mp (mem_filter.mp hg).1).1
              have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgH (by omega)
              have hdiv : ((H / g : ℕ) : ℝ) ≤ (H : ℝ) / (g : ℝ) :=
                (le_div_iff₀ (Nat.cast_pos.mpr hgpos)).mpr (by exact_mod_cast Nat.div_mul_le_self H g)
              have h1 := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 4 / L ^ (A_eff + 4) by positivity)
              linarith [show 4 / L ^ (A_eff + 4) * ((H / g : ℕ) : ℝ) = 4 * ((H / g : ℕ) : ℝ) / L ^ (A_eff + 4) by ring,
                show 4 / L ^ (A_eff + 4) * ((H : ℝ) / (g : ℝ)) = (4 * (H : ℝ) / L ^ (A_eff + 4)) * ((1 : ℝ) / (g : ℝ)) by ring]
        _ ≤ ∑ g ∈ H.divisors,
                (4 * (H : ℝ) / L ^ (A_eff + 4)) * ((1 : ℝ) / (g : ℝ)) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = (4 * (H : ℝ) / L ^ (A_eff + 4)) * ∑ g ∈ H.divisors, (1 : ℝ) / (g : ℝ) :=
              (Finset.mul_sum _ _ _).symm
    refine hsum1.trans ?_
    calc (4 * (H : ℝ) / L ^ (A_eff + 4)) * ∑ g ∈ H.divisors, (1 : ℝ) / (g : ℝ)
        ≤ (4 * (H : ℝ) / L ^ (A_eff + 4)) * (64 * L) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (H : ℝ) * (256 * L / L ^ (A_eff + 4)) := by ring
      _ ≤ (H : ℝ) * ((1 / 2 : ℝ) / L ^ A) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg H)
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _)]
          have h1 : L * L ^ A ≤ L ^ (A_eff + 1) := by
            conv_lhs => arg 1; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have h2 : (512 : ℝ) * L ^ (A_eff + 1) ≤ L ^ (A_eff + 4) := by
            have heq : L ^ (A_eff + 4) = L ^ (3 : ℝ) * L ^ (A_eff + 1) := by
              rw [← Real.rpow_add hLpos]; congr 1; ring
            rw [heq]
            have h512 : (512 : ℝ) ≤ L ^ (3 : ℝ) :=
              (by linarith : (512 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
            exact mul_le_mul_of_nonneg_right h512 (by positivity)
          linarith [show 256 * L * L ^ A = 256 * (L * L ^ A) by ring]
      _ = (1 / 2 : ℝ) * (H : ℝ) / L ^ A := by ring
  -- Final triangle inequality!
  exact (abs_add_le _ _).trans ((add_le_add hmain_g htail_g).trans_eq (by ring))

end
end ChowlaLiouvilleTop

namespace KcLiouvilleParity
open Finset
open scoped Classical
noncomputable section

abbrev scale (H : ℕ) : ℝ := (Real.log (H : ℝ)) ^ ((1 / 2 : ℝ) / 8)

abbrev bandCount (H : ℕ) : ℕ :=
  ⌊((1 / 2 : ℝ) - (1 / 2 : ℝ) / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊

abbrev hits (H j n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧ Real.exp ((2 : ℝ) ^ j * scale H) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * scale H)) ∧ p ∣ n

abbrev indices (H n : ℕ) : Finset ℕ := (range (bandCount H)).filter (fun j => hits H j n)

abbrev typical (H k n : ℕ) : Prop := 3 * k ≤ (indices H n).card

abbrev exceptional (H k : ℕ) : Finset ℕ :=
  (Ioo 0 H).filter (fun n => ¬ typical H k n ∧ ¬ typical H k (H - n))

private lemma log_double {H : ℕ} (hH : 4 ≤ H) :
    Real.log (H : ℝ) ≤ Real.log ((2 * H : ℕ) : ℝ) ∧
    Real.log ((2 * H : ℕ) : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have hpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ H by exact_mod_cast (show 2 ≤ H by omega))
  push_cast
  rw [Real.log_mul (by norm_num) hpos.ne']
  constructor <;> linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private lemma scale_double {H : ℕ} (hH : 4 ≤ H) :
    scale H ≤ scale (2 * H) ∧ scale (2 * H) ≤ 2 * scale H := by
  obtain ⟨hl, hu⟩ := log_double hH
  have hp : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
  have hp' := hp.trans hl
  unfold scale
  constructor
  · exact Real.rpow_le_rpow hp hl (by norm_num)
  · calc
      _ ≤ (2 * Real.log (H : ℝ)) ^ ((1 / 2 : ℝ) / 8) := Real.rpow_le_rpow hp' hu (by norm_num)
      _ = (2 : ℝ) ^ ((1 / 2 : ℝ) / 8) * (Real.log (H : ℝ)) ^ ((1 / 2 : ℝ) / 8) :=
        Real.mul_rpow (by norm_num) hp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp _)
        calc _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
             _ = 2 := Real.rpow_one _

private lemma bands_double {H : ℕ} (hH : 4 ≤ H) : bandCount (2 * H) ≤ bandCount H + 1 := by
  obtain ⟨hl, hu⟩ := log_double hH
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1 : 1 ≤ Real.log (H : ℝ) := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < H by omega))).2
    have hn : (4 : ℝ) ≤ H := by exact_mod_cast hH
    linarith [Real.exp_one_lt_d9]
  have hp : 0 < Real.log (H : ℝ) := by linarith
  have hll := Real.log_le_log (hp.trans_le hl) hu
  rw [Real.log_mul (by norm_num) hp.ne'] at hll
  let c : ℝ := 1 / 2 - (1 / 2 : ℝ) / 4
  have h : c * Real.log (Real.log ((2 * H : ℕ) : ℝ)) / Real.log 2 ≤
      c * Real.log (Real.log (H : ℝ)) / Real.log 2 + 1 := by
    apply (div_le_iff₀ h2).2
    rw [add_mul, div_mul_cancel₀ _ h2.ne', one_mul]
    dsimp [c]
    linarith
  have hbase : 0 ≤ c * Real.log (Real.log (H : ℝ)) / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num [c]) (Real.log_nonneg h1)) h2.le
  simpa only [bandCount, Nat.floor_add_one hbase] using Nat.floor_mono h

private lemma hits_double {H j n : ℕ} (hH : 4 ≤ H) (hit : hits (2 * H) j (2 * n)) :
    hits H j n ∨ hits H (j + 1) n := by
  obtain ⟨p, hp, hpH, hbot, htop, hpn⟩ := hit
  have hcop : ¬ p ∣ H := fun hd => hpH (dvd_mul_of_dvd_right hd _)
  have hn : p ∣ n := (hp.dvd_mul.mp hpn).resolve_left (fun hd => hpH (dvd_mul_of_dvd_left hd _))
  obtain ⟨sl, su⟩ := scale_double hH
  have hj : 0 ≤ (2 : ℝ) ^ j := by positivity
  by_cases hmid : (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * scale H))
  · exact Or.inl ⟨p, hp, hcop, (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left sl hj)).trans_lt hbot, hmid, hn⟩
  · right
    refine ⟨p, hp, hcop, ?_, htop.trans (Real.exp_le_exp.mpr ?_), hn⟩
    · convert lt_of_not_ge hmid using 2
      rw [pow_succ]
      ring
    · rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left su hj]

private lemma index_count_double {H n : ℕ} (hH : 4 ≤ H) :
    (indices (2 * H) (2 * n)).card ≤ 2 * (indices H n).card + 2 := by
  let A := indices H n
  let b := bandCount H
  have cover : indices (2 * H) (2 * n) ⊆ (A ∪ A.image (fun i => i - 1)) ∪ {b - 1, b} := by
    intro j hj
    obtain ⟨hj, hit⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hj
    have hb := bands_double hH
    by_cases hjb : j + 1 < b
    · apply mem_union_left
      rcases hits_double hH hit with hold | hnext
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega : j < b), hold⟩)
      · apply mem_union_right
        exact mem_image.mpr ⟨j + 1, mem_filter.mpr ⟨mem_range.mpr hjb, hnext⟩, by omega⟩
    · apply mem_union_right
      simp only [mem_insert, mem_singleton]
      dsimp [b] at *
      omega
  have hc := card_le_card cover
  have hu := card_union_le (A ∪ A.image (fun i => i - 1)) ({b - 1, b} : Finset ℕ)
  have ha := card_union_le A (A.image (fun i => i - 1))
  have hi : (A.image (fun i => i - 1)).card ≤ A.card := card_image_le
  have ht : ({b - 1, b} : Finset ℕ).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le (b - 1) ({b} : Finset ℕ)
  change _ ≤ 2 * A.card + 2
  omega

private lemma typical_descends {H k n : ℕ} (hH : 4 ≤ H)
    (h : typical (2 * H) (2 * k + 2) (2 * n)) : typical H k n := by
  unfold typical at *
  have hc := index_count_double (n := n) hH
  omega

theorem exceptional_card_double {H : ℕ} (hH : 4 ≤ H) (k : ℕ) :
    (exceptional H k).card ≤ (exceptional (2 * H) (2 * k + 2)).card := by
  have hi : Function.Injective (fun n : ℕ => 2 * n) := by
    intro u v huv
    change 2 * u = 2 * v at huv
    omega
  rw [← card_image_of_injective (exceptional H k) hi]
  apply card_le_card
  intro m hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  obtain ⟨hn, h₁, h₂⟩ := mem_filter.mp hn
  obtain ⟨hn0, hnH⟩ := mem_Ioo.mp hn
  apply mem_filter.mpr
  refine ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, fun h => h₁ (typical_descends hH h), ?_⟩
  rw [← Nat.mul_sub]
  exact fun h => h₂ (typical_descends hH h)

end
end KcLiouvilleParity

namespace KcLiouvilleParity
open Finset
open scoped Classical
noncomputable section
private lemma sum_Ioo_involution {H : ℕ} (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P n), f n * f (H - n)) =
      ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n)), f n * f (H - n) := by
  refine Finset.sum_bij (fun n _ => H - n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simpa [Nat.sub_sub_self (le_of_lt hn.1.2)] using hn.2
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ioo] at ha hb
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
    refine ⟨H - m, ?_, Nat.sub_sub_self (le_of_lt hm.1.2)⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, hm.2⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hn
    rw [Nat.sub_sub_self (le_of_lt hn.1.2), mul_comm]
private lemma three_way_reflected_bound {H : ℕ} (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (P : ℕ → Prop) [DecidablePred P] {B₁ B₂ B₃ : ℝ}
    (h1 : |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n)), f n * f (H - n)| ≤ B₁)
    (h2 : |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)| ≤ B₂)
    (h3 : (((Finset.Ioo 0 H).filter (fun n => ¬ P n ∧ ¬ P (H - n))).card : ℝ) ≤ B₃) :
    |∑ n ∈ Finset.Ioo 0 H, f n * f (H - n)| ≤ B₁ + B₂ + B₃ := by
  classical
  let I := Finset.Ioo 0 H
  have hsplit1 :
      (∑ n ∈ I, f n * f (H - n)) =
        (∑ n ∈ I.filter P, f n * f (H - n)) +
          ∑ n ∈ I.filter (fun n => ¬ P n), f n * f (H - n) :=
    (Finset.sum_filter_add_sum_filter_not I P (fun n => f n * f (H - n))).symm
  have hsplit2 :
      (∑ n ∈ I.filter (fun n => ¬ P n), f n * f (H - n)) =
        (∑ n ∈ (I.filter (fun n => ¬ P n)).filter (fun n => P (H - n)), f n * f (H - n)) +
          ∑ n ∈ (I.filter (fun n => ¬ P n)).filter (fun n => ¬ P (H - n)), f n * f (H - n) :=
    (Finset.sum_filter_add_sum_filter_not (I.filter (fun n => ¬ P n))
      (fun n => P (H - n)) (fun n => f n * f (H - n))).symm
  have hf2 :
      (I.filter (fun n => ¬ P n)).filter (fun n => P (H - n)) =
        I.filter (fun n => P (H - n) ∧ ¬ P n) := by
    ext n; simp only [Finset.mem_filter]; tauto
  have hf3 :
      (I.filter (fun n => ¬ P n)).filter (fun n => ¬ P (H - n)) =
        I.filter (fun n => ¬ P n ∧ ¬ P (H - n)) := by
    ext n; simp only [Finset.mem_filter]; tauto
  rw [hsplit1, hsplit2, hf2, hf3, sum_Ioo_involution f P]
  have hterm3 :
      |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)| ≤ B₃ := by
    calc
      |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)|
          ≤ ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), |f n * f (H - n)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul]
            have h1' := hf n
            have h2' := hf (H - n)
            nlinarith [abs_nonneg (f n), abs_nonneg (f (H - n))]
      _ = ((I.filter (fun n => ¬ P n ∧ ¬ P (H - n))).card : ℝ) := by simp
      _ ≤ B₃ := h3
  calc
    |(∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)) +
        ((∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)) +
          ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n))|
        ≤ |∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)| +
            |(∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)) +
              ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)| :=
          abs_add_le _ _
    _ ≤ |∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)| +
          (|∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)| +
            |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)|) := by
          gcongr; exact abs_add_le _ _
    _ ≤ B₁ + (B₂ + B₃) := by linarith
    _ = B₁ + B₂ + B₃ := by ring
private lemma abs_liouville_real_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    simp

private def selected {α : Type*} (s : Finset α) (P : α → Prop) : Finset α :=
  @Finset.filter α P (fun a => Classical.propDecidable (P a)) s

private theorem filter_eq_selected {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    s.filter P = selected s P := by
  unfold selected
  congr

end
end KcLiouvilleParity

open KcLiouvilleParity
open scoped Classical

theorem Conjectures.Goldbach.KcRadicalChowlaLiouville : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    ∀ As : ℝ, 1 ≤ As → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      rad N ≤ (Real.log (N : ℝ)) ^ As →
      |∑ n ∈ Finset.range N, ((ArithmeticFunction.liouville n : ℤ) : ℝ) *
        ((ArithmeticFunction.liouville (N - n) : ℤ) : ℝ)| ≤ ε * (N : ℝ)) := by
  classical
  dsimp only
  intro _ _ ε hε
  obtain ⟨k, hk, C, hC, H₁, hH₁, good⟩ :=
    ChowlaLiouvilleTop.kcl_typical_all (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (1 - (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨D, hD, H₂, hH₂, bad⟩ :=
    Conjectures.Goldbach.ChowlaReflectedExceptionalPairs (1 / 2 : ℝ) (by norm_num)
      (by norm_num) (2 * k + 2) (by omega)
  let E := 2 * C + 2 * D
  have hE : 0 < E := by dsimp [E]; positivity
  let T := max (max H₁ H₂) ⌈Real.exp ((E / ε) ^ 2)⌉₊
  refine ⟨T, by dsimp [T]; omega, ?_⟩
  intro H hHT _
  have h₁ : H₁ ≤ H := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hHT
  have h₂ : H₂ ≤ H := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hHT
  have hH : 4 ≤ H := hH₁.trans h₁
  have hpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  let L := Real.log (H : ℝ)
  let e : ℝ := 1 - 1 / 2
  have hLp : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hden : 0 < L ^ e := Real.rpow_pos_of_pos hLp _
  have double_even : Even (2 * H) := ⟨H, by omega⟩
  have hb := bad (2 * H) (by omega) double_even
  have hbad : ((exceptional (2 * H) (2 * k + 2)).card : ℝ) ≤
      D * ((2 * H : ℕ) : ℝ) / (Real.log ((2 * H : ℕ) : ℝ)) ^ e := by
    simpa only [exceptional, typical, indices, hits, bandCount, scale, e,
      KcLiouvilleParity.filter_eq_selected] using hb
  have hsub : ((exceptional H k).card : ℝ) ≤ ((exceptional (2 * H) (2 * k + 2)).card : ℝ) :=
    by exact_mod_cast exceptional_card_double hH k
  have hexc : ((exceptional H k).card : ℝ) ≤ 2 * D * (H : ℝ) / L ^ e := by
    apply (hsub.trans hbad).trans
    push_cast
    rw [show D * (2 * (H : ℝ)) = 2 * D * H by ring]
    apply div_le_div_of_nonneg_left (by positivity) hden
    apply Real.rpow_le_rpow hLp.le _ (by norm_num [e])
    simpa [L] using (KcLiouvilleParity.log_double hH).1
  have ht : ∀ b : Bool, |∑ n ∈ (Finset.Ioo 0 H).filter (fun n =>
    typical H k (H - n) ∧ (b = true → ¬ typical H k n)),
    (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)| ≤
      C * H / L ^ e := by
    intro b
    have hraw := good H h₁ b
    simpa only [typical, indices, hits, bandCount, scale, L, e,
      KcLiouvilleParity.filter_eq_selected] using hraw
  have hfalse := ht false
  have htrue := ht true
  simp only [Bool.false_eq_true, false_implies, and_true] at hfalse
  simp only [eq_self, true_implies] at htrue
  have hsum := KcLiouvilleParity.three_way_reflected_bound (H := H)
    (fun n => (ArithmeticFunction.liouville n : ℝ)) KcLiouvilleParity.abs_liouville_real_le_one
    (typical H k) hfalse htrue hexc
  have heq : (∑ n ∈ Finset.Ioo 0 H,
    (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)) =
    ∑ n ∈ Finset.range H,
    (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ) := by
    apply Finset.sum_subset
    · intro n hn
      exact Finset.mem_range.mpr (Finset.mem_Ioo.mp hn).2
    · intro n hn hm
      have hn' := Finset.mem_range.mp hn
      have hz : n = 0 := by
        by_contra h
        exact hm (Finset.mem_Ioo.mpr ⟨by omega, hn'⟩)
      simp [hz]
  rw [heq] at hsum
  have hbound : (E / ε) ^ 2 ≤ L := by
    apply (Real.le_log_iff_exp_le hpos).2
    apply (Nat.le_ceil _).trans
    exact_mod_cast ((le_max_right _ _).trans hHT : ⌈Real.exp ((E / ε) ^ 2)⌉₊ ≤ H)
  have hs : E / ε ≤ L ^ e := by
    rw [show e = (1 / 2 : ℝ) by norm_num [e], ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hbound
  have hc : E ≤ L ^ e * ε := (div_le_iff₀ hε).mp hs
  calc
    _ ≤ C * (H : ℝ) / L ^ e + C * H / L ^ e + 2 * D * H / L ^ e := hsum
    _ = (E * (H : ℝ)) / L ^ e := by dsimp [E]; ring
    _ ≤ ε * H := (div_le_iff₀ hden).2 (by nlinarith only [mul_le_mul_of_nonneg_right hc hpos.le])
