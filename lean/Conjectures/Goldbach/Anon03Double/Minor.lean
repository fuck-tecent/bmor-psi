import Conjectures.Goldbach.Anon03Double.MinorPrice
import Conjectures.Goldbach.Anon03Double.Reconstruct

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaLiouvilleUniformShifts.CuMinor.
The determinant here is b(mn+h) minus a(rs+h). We identify the positive
energy with the plus-sign operator in MoebiusShiftedPrimesLargeShift.
-/

open Finset Complex ADouble.Min
open scoped BigOperators Classical

namespace ADouble
open MinorGrid

noncomputable section

/-! ### Part 4: Top-level `minor_arc_chowla_bound` -/

private lemma cV_bound_local (cfg : GoldbachMod8b.Mod8bDynCfg) {Cα Cβ : ℝ} (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ)
    (hα : ∀ m ∈ Ioc cfg.M (2 * cfg.M), ‖cfg.α m‖ ≤ Cα)
    (hβ : ∀ n ∈ Ioc cfg.N (2 * cfg.N), ‖cfg.β n‖ ≤ Cβ) (v : cfg.PhysBaseV) :
    ‖cfg.cV v‖ ≤ Cα * Cβ := by
  unfold GoldbachMod8b.Mod8bDynCfg.cV; dsimp only
  split_ifs with hc
  · rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hα _ hc.2.2.2.1) (hβ _ hc.2.2.2.2) (norm_nonneg _) hCα
  · rw [norm_zero]; exact mul_nonneg hCα hCβ

set_option maxHeartbeats 1200000 in
/-- Uniform minor-arc bound for `1 ≤ h ≤ X`. The weights `β` only require a size
bound and coprimality with `h` on their support. -/
theorem minor_arc_chowla_bound {ε A_pos C_alpha C_beta : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hApos : 0 < A_pos) (hCa : 0 ≤ C_alpha) (hCb : 0 ≤ C_beta) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A0 : ℝ, 1 ≤ A0 ∧ ∃ H₀ : ℕ, 100 ≤ H₀ ∧
      ∀ (H X h M N : ℕ) (P : GoldbachQuasiRh.PrimePoolData k) (lam : Fin k → ℝ) (α β : ℕ → ℂ) (j : ℤ),
        H₀ ≤ H → 1 ≤ h → h ≤ X → X ≤ H →
        (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
        1 ≤ M → 1 ≤ N →
        (X : ℝ) / (Real.log (H : ℝ)) ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) → M * N ≤ 2 * X →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ) → (X : ℝ) ^ (1 / 50 : ℝ) ≤ (N : ℝ) →
        (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) →
        (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i ∧ P.V i ≤ 3) →
        (∀ i : Fin k, ∀ p ∈ P.pool i,
          p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
        (∀ i : Fin k, (Real.log (H : ℝ)) ^ (ε / 8) ≤ lam i) →
        (∀ i1 i2 : Fin k, i1 < i2 → 8 * lam i1 ≤ lam i2) →
        (∀ i : Fin k, ((P.pool i).card : ℝ) ≤ Real.exp (2 * lam i)) →
        (∀ i : Fin k, ∀ p ∈ P.pool i, Real.exp (lam i) ≤ (p : ℝ)) →
        (∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ C_alpha) →
        (∀ m ∈ Ioc M (2 * M), α m ≠ 0 →
          m.Coprime h ∧ ∀ p ∈ m.primeFactors, ⌊Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 16))⌋₊ < p) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        ‖minorSum P h M N α β j A0 (Real.log (H : ℝ))‖ ≤
          ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_pos) := by
  let δ0 : ℝ := 1 / 50
  let C_exp : ℝ := C_beta + 1
  let E0 : ℝ := A_pos + 4 * C_exp + 2
  let A0 : ℝ := E0 + 7
  let k : ℕ := ⌈(32 / ε) * (2 * (E0 + 5) + 2)⌉₊ + 5
  let c_crude : ℝ := (k : ℝ) + 3 * A0 + 2
  have hk5 : 5 ≤ k := by dsimp [k]; omega
  have hk1 : 1 ≤ k := by omega
  have hCexp_nn : 0 ≤ C_exp := by dsimp [C_exp]; linarith
  have hE0_nn : 0 ≤ E0 := by dsimp [E0]; linarith
  have hA0_ge1 : 1 ≤ A0 := by dsimp [A0]; linarith
  have hc_crude_gt : (1 / 2 - ε / 32) * (k : ℝ) + 3 * A0 < c_crude := by
    dsimp [c_crude]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith only [hε0, this]
  have hR1a_exp : (1 / 2 - ε / 32) + 2 * (E0 + 5) < (k : ℝ) * (ε / 32) := by
    have hceil : (32 / ε) * (2 * (E0 + 5) + 2) ≤ (⌈(32 / ε) * (2 * (E0 + 5) + 2)⌉₊ : ℝ) := Nat.le_ceil _
    have hk_ge : (32 / ε) * (2 * (E0 + 5) + 2) ≤ (k : ℝ) := by dsimp [k]; push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right hk_ge (show 0 ≤ ε / 32 by linarith)
    rw [show (32 / ε) * (2 * (E0 + 5) + 2) * (ε / 32) = 2 * (E0 + 5) + 2 by field_simp [hε0.ne']] at hmul
    linarith
  obtain ⟨C_rem, hCrem, hRem_thm⟩ := GoldbachMod8b.qff (δ0 := δ0) (by norm_num) (by norm_num)
  obtain ⟨C_br, hCbr, hBr_thm⟩ := GoldbachMod8b.qjj (δ0 := δ0) (by norm_num) (by norm_num)
  obtain ⟨L0, hL0_100, hAsym⟩ := qne_eps (k := k) (ε := ε) (δ0 := δ0)
    (C_alpha := C_alpha) (C_beta := C_beta) (A_pos := A_pos) (C_exp := C_exp) (E0 := E0) (A0 := A0)
    (c_crude := c_crude) (C_rem := C_rem) (C_br := C_br) (C_hat := GoldbachMod8b.q4y.C_hat)
    hε0 hε1 (by norm_num) hCb hApos.le (by dsimp [C_exp]; linarith) hE0_nn (by linarith)
    hc_crude_gt hR1a_exp hCrem hCbr GoldbachMod8b.q4y.hC_hat
  let H₀ : ℕ := max 100 (⌈Real.exp (max L0 1000)⌉₊ + 1)
  refine ⟨k, hk1, A0, hA0_ge1, H₀, le_max_left _ _, ?_⟩
  intro H X h M N P lam α β j hH hh1 hhX hXH hX_lo hM1 hN1 hMN_lo hMN_hi hM_ge hN_ge
    hV_eq hV_bd hpool hlam_lo hsep hcard_lam hlam_p hα_bd hα_rough hβ_bd hβ_cop
  set L : ℝ := Real.log (H : ℝ)
  set Y : ℝ := (2 : ℝ) ^ j
  set Z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
  have hYpos : 0 < Y := by dsimp [Y]; positivity
  -- Case 1: jv j vanishes on all of prodSet P → minorSum = 0
  by_cases hex_jv : ∃ a0 ∈ prodSet P, GoldbachVaughan.jv j a0 ≠ 0
  · -- Case 2: Nonempty jv-support
    have hL_ge : max L0 1000 ≤ L := by
      have h1 : (⌈Real.exp (max L0 1000)⌉₊ : ℝ) < (H : ℝ) := by
        have : ⌈Real.exp (max L0 1000)⌉₊ + 1 ≤ H := (le_max_right _ _).trans hH
        exact_mod_cast (by omega : ⌈Real.exp (max L0 1000)⌉₊ < H)
      have h2 : Real.exp (max L0 1000) ≤ (H : ℝ) := (Nat.le_ceil _).trans h1.le
      calc max L0 1000 = Real.log (Real.exp (max L0 1000)) := (Real.log_exp _).symm
        _ ≤ Real.log (H : ℝ) := Real.log_le_log (Real.exp_pos _) h2
    have hL0_le : L0 ≤ L := (le_max_left _ _).trans hL_ge
    have hL1000 : 1000 ≤ L := (le_max_right _ _).trans hL_ge
    have hLpos : 0 < L := by linarith only [hL1000]
    have hL1 : 1 ≤ L := by linarith only [hL1000]
    have hL2 : 2 ≤ L := by linarith only [hL1000]
    have hLA0_ge1 : 1 ≤ L ^ A0 := Real.one_le_rpow hL1 (by linarith only [hA0_ge1])
    have ho := hAsym L hL0_le
    -- The grid uses exp(L/2) ≤ X ≤ exp(L) even when h = 1.
    have hX_ge_half : Real.exp (L / 2) ≤ (X : ℝ) := by
      have hH_eq : (H : ℝ) = Real.exp L := (Real.exp_log (by exact_mod_cast (by omega : 0 < H))).symm
      have h35 : L ^ (3 / 5 : ℝ) ≤ L / 2 := by
        have h4 : (2 : ℝ) ^ (5 : ℕ) ≤ L ^ (2 : ℕ) := by nlinarith only [hL1000]
        have h2 : (2 : ℝ) ≤ L ^ (2 / 5 : ℝ) := by
          have := Real.rpow_le_rpow (by positivity) h4 (show (0 : ℝ) ≤ 1 / 5 by norm_num)
          rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast L 2, ← Real.rpow_mul hLpos.le] at this
          norm_num at this; exact this
        have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hLpos.le (3 / 5 : ℝ))
        rw [← Real.rpow_add hLpos, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one] at hmul
        linarith
      calc Real.exp (L / 2) ≤ Real.exp (L - L ^ (3 / 5 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp L * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [sub_eq_add_neg, Real.exp_add]
        _ = (H : ℝ) * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [hH_eq]
        _ ≤ (X : ℝ) := hX_lo

    have hX_le_expL : (X : ℝ) ≤ Real.exp L := by
      calc (X : ℝ) ≤ (H : ℝ) := by exact_mod_cast hXH
        _ = Real.exp L := (Real.exp_log (by exact_mod_cast (by omega : 0 < H))).symm
    -- Y bounds from hex_jv
    have hY_bounds : (1 / 4 : ℝ) * Real.exp (5 * L ^ (ε / 8)) ≤ Y ∧
        Y ≤ Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) := by
      obtain ⟨a0, ha0_mem, ha0_jv⟩ := hex_jv
      have ha0_v := GoldbachVaughan.q0v ha0_jv
      rw [prodSet_eq_image_q01] at ha0_mem
      obtain ⟨ta0, _, rfl⟩ := mem_image.mp ha0_mem
      have hlo : Real.exp ((k : ℝ) * L ^ (ε / 8)) ≤ ((∏ i : Fin k, (ta0 i).1 : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        calc Real.exp ((k : ℝ) * L ^ (ε / 8)) = (Real.exp (L ^ (ε / 8))) ^ k := Real.exp_nat_mul _ k
          _ = ∏ _i : Fin k, Real.exp (L ^ (ε / 8)) := by simp
          _ ≤ ∏ i : Fin k, ((ta0 i).1 : ℝ) := by gcongr with i _; exact (hpool i _ (ta0 i).2).2.1.le
      have hhi : ((∏ i : Fin k, (ta0 i).1 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) := by
        rw [Nat.cast_prod]
        calc ∏ i : Fin k, ((ta0 i).1 : ℝ) ≤ ∏ _i : Fin k, Real.exp (L ^ (1 / 2 - ε / 8)) := by
              gcongr with i _; exact (hpool i _ (ta0 i).2).2.2
          _ = (Real.exp (L ^ (1 / 2 - ε / 8))) ^ k := by simp
          _ = Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) := (Real.exp_nat_mul _ k).symm
      have h5k : Real.exp (5 * L ^ (ε / 8)) ≤ Real.exp ((k : ℝ) * L ^ (ε / 8)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk5) (by positivity))
      exact ⟨by linarith [ha0_v.2.2, hlo, h5k], by linarith [ha0_v.2.1, hhi]⟩
    have hYhi2 : Y ≤ Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - ε / 8)) :=
      hY_bounds.2.trans (Real.exp_le_exp.mpr (by nlinarith only [Nat.cast_nonneg (α := ℝ) k, Real.rpow_nonneg hLpos.le (1 / 2 - ε / 8)]))
    have hY_big : 4 * (L ^ A0) ^ 5 ≤ Y := by
      have h5 : (L ^ A0) ^ 5 = L ^ (5 * A0) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
      rw [h5]; linarith only [hY_bounds.1, ho.hY_big]
    have hY1 : 1 ≤ Y := by have : (1 : ℝ) ≤ (L ^ A0) ^ 5 := one_le_pow₀ hLA0_ge1; linarith only [this, hY_big]
    -- Parameter choices: J_aux, R_pow, D_cnt, pMin, pMax
    let J_aux : ℕ := ⌈L ^ (ε / 32)⌉₊
    let R_pow : ℕ := Nat.log 2 ⌊L ^ (1 / 2 - ε / 16)⌋₊
    let R : ℕ := 2 ^ R_pow
    let pMax : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 8))⌋₊
    let D_cnt : ℕ := ⌈(2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2⌉₊ + 2
    let pMin : ℝ := Real.exp (L ^ (ε / 8))
    -- The grid and its power savings are measured on scale X.
    let x_ag : ℝ := (X : ℝ)
    let G : GoldbachMod8b.Mod8bGrid := gridOf x_ag δ0
    have hJ1_ge : L ^ (ε / 32) ≤ (J_aux + 1 : ℝ) := (Nat.le_ceil _).trans (by linarith)
    have hJ_le_2 : (J_aux : ℝ) ≤ 2 * L ^ (ε / 32) := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ (ε / 32))).le; linarith only [this, ho.hLγ2]
    have hJ1_le : (J_aux + 1 : ℝ) ≤ 2 * L ^ (ε / 32) := by
      have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ (ε / 32))).le
      have h2 : (2 : ℝ) ≤ L ^ (ε / 32) := ho.hLγ2
      dsimp only [J_aux]; linarith only [hlt, h2]
    have hJ_le_L : (J_aux : ℝ) ≤ L := by
      have h1 : L ^ (ε / 32) ≤ L ^ (1 / 2 - 3 * ε / 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith only [hJ_le_2, h1, ho.hD_cnt, hk1R, Real.rpow_nonneg hLpos.le (1 / 2 - 3 * ε / 32)]
    have hR_le : (R : ℝ) ≤ L ^ (1 / 2 - ε / 16) := by
      have hfl_pos : 1 ≤ ⌊L ^ (1 / 2 - ε / 16)⌋₊ := Nat.le_floor (by linarith only [ho.hLρ32])
      have h1 : R ≤ ⌊L ^ (1 / 2 - ε / 16)⌋₊ := Nat.pow_log_le_self 2 (by omega)
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    have hR_lo : L ^ (1 / 2 - ε / 16) / 4 ≤ (R : ℝ) := by
      have h1 : ⌊L ^ (1 / 2 - ε / 16)⌋₊ < 2 ^ (R_pow + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h1R : (⌊L ^ (1 / 2 - ε / 16)⌋₊ : ℝ) < 2 * (R : ℝ) := by
        have : ((⌊L ^ (1 / 2 - ε / 16)⌋₊ : ℕ) : ℝ) < ((2 ^ (R_pow + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat] at this; exact this
      have hfl := Nat.lt_floor_add_one (L ^ (1 / 2 - ε / 16))
      linarith only [h1R, hfl, ho.hLρ32]
    have hR16 : 16 ≤ R := by
      have h1 : (8 : ℝ) ≤ (R : ℝ) := by linarith only [hR_lo, ho.hLρ32]
      have h16 : (16 : ℝ) ≤ (R : ℝ) := by
        have hfl_ge : 32 ≤ ⌊L ^ (1 / 2 - ε / 16)⌋₊ := Nat.le_floor ho.hLρ32
        have hlog5 : 5 ≤ R_pow := Nat.le_log_of_pow_le (by norm_num) (by omega)
        have hpow : 2 ^ 5 ≤ R := Nat.pow_le_pow_right (by norm_num) hlog5
        exact_mod_cast (by omega : 16 ≤ R)
      exact_mod_cast h16
    have hR_α : L ^ (ε / 8) ≤ (R : ℝ) := by linarith only [hR_lo, ho.hR_α]
    have hDcnt_le_L : (D_cnt : ℝ) ≤ L := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2 ≤ 4 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        have hnn : 0 ≤ (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) := by positivity
        nlinarith only [hlog2, hnn]
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2)).le
      have h1 : (1 : ℝ) ≤ L ^ (1 / 2 - 3 * ε / 32) := Real.one_le_rpow hL1 (by linarith)
      dsimp only [D_cnt]; push_cast; linarith only [hceil, hdiv, ho.hD_cnt, h1]
    have hp_le_pMax : ∀ i : Fin k, ∀ p ∈ P.pool i, p ≤ pMax := fun i p hp => Nat.le_floor (hpool i p hp).2.2
    have hpMax_le1 : (pMax : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 8)) := Nat.floor_le (Real.exp_nonneg _)
    have hpMax_le : (pMax : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) :=
      hpMax_le1.trans (Real.exp_le_exp.mpr (by linarith only [Real.rpow_nonneg hLpos.le (1 / 2 - ε / 8)]))
    have hPcard_le : ((∏ i : Fin k, (P.pool i).card : ℕ) : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - ε / 8)) := by
      have h1 : ∀ i : Fin k, (P.pool i).card ≤ pMax := fun i => by
        have hsub : P.pool i ⊆ Icc 1 pMax := fun p hp => mem_Icc.mpr ⟨(P.prime_mem i p hp).one_le, hp_le_pMax i p hp⟩
        exact (card_le_card hsub).trans (by simp)
      have h2 : ∏ i : Fin k, (P.pool i).card ≤ pMax ^ k :=
        (Finset.prod_le_prod fun i _ => h1 i).trans_eq (by simp)
      calc ((∏ i : Fin k, (P.pool i).card : ℕ) : ℝ) ≤ (pMax : ℝ) ^ k := by exact_mod_cast h2
        _ ≤ (Real.exp (L ^ (1 / 2 - ε / 8))) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hpMax_le1 k
        _ = Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) := (Real.exp_nat_mul _ k).symm
        _ ≤ Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - ε / 8)) :=
            Real.exp_le_exp.mpr (by nlinarith only [Nat.cast_nonneg (α := ℝ) k, Real.rpow_nonneg hLpos.le (1 / 2 - ε / 8)])
    have hpool_le_Z : ∀ i : Fin k, ∀ p ∈ P.pool i, p ≤ Z := fun i p hp =>
      Nat.le_floor ((hpool i p hp).2.2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))))
    have h5Y_lt_Z : 5 * Y < (Z : ℝ) := by
      have hfl := Nat.lt_floor_add_one (Real.exp (L ^ (1 / 2 - ε / 16)))
      have h1 : 5 * Y + 2 ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := by linarith only [hY_bounds.2, ho.hZ_cut]
      linarith only [h1, hfl]
    have hpMax_D : ∀ (S : (i : Fin k) → Finset ℕ),
        (∀ i : Fin k, S i ⊆ P.pool i ∧ (S i).card = J_aux) →
        ((∏ i : Fin k, ∏ p ∈ S i, p : ℕ) : ℝ) < (2 : ℝ) ^ D_cnt := by
      intro S hS
      have hprod : ∏ i : Fin k, ∏ p ∈ S i, p ≤ pMax ^ (k * J_aux) := by
        have hper : ∀ i : Fin k, ∏ p ∈ S i, p ≤ pMax ^ J_aux := fun i =>
          (Finset.prod_le_prod fun p hp => hp_le_pMax i p ((hS i).1 hp)).trans_eq (by rw [prod_const, (hS i).2])
        calc ∏ i : Fin k, ∏ p ∈ S i, p ≤ ∏ _i : Fin k, pMax ^ J_aux := Finset.prod_le_prod fun i _ => hper i
          _ = (pMax ^ J_aux) ^ k := by simp
          _ = pMax ^ (k * J_aux) := by rw [← pow_mul, mul_comm]
      have h1 : ((∏ i : Fin k, ∏ p ∈ S i, p : ℕ) : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := by
        have hadd : L ^ (ε / 32) * L ^ (1 / 2 - ε / 8) = L ^ (1 / 2 - 3 * ε / 32) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        calc ((∏ i : Fin k, ∏ p ∈ S i, p : ℕ) : ℝ) ≤ (pMax : ℝ) ^ (k * J_aux) := by exact_mod_cast hprod
          _ ≤ (Real.exp (L ^ (1 / 2 - ε / 8))) ^ (k * J_aux) := pow_le_pow_left₀ (Nat.cast_nonneg _) hpMax_le1 _
          _ = Real.exp (((k * J_aux : ℕ) : ℝ) * L ^ (1 / 2 - ε / 8)) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := by
              apply Real.exp_le_exp.mpr; push_cast
              have hJ : (J_aux : ℝ) * L ^ (1 / 2 - ε / 8) ≤ 2 * L ^ (1 / 2 - 3 * ε / 32) :=
                calc _ ≤ (2 * L ^ (ε / 32)) * L ^ (1 / 2 - ε / 8) := mul_le_mul_of_nonneg_right hJ_le_2 (by positivity)
                  _ = 2 * L ^ (1 / 2 - 3 * ε / 32) := by rw [mul_assoc, hadd]
              have := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg (α := ℝ) k); linarith only [this]
      have h2 : Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) < (2 : ℝ) ^ D_cnt := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hceil := Nat.le_ceil ((2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2)
        have hlt : (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) < (D_cnt : ℝ) * Real.log 2 := by
          have hmul := (div_le_iff₀ hlog2).mp hceil
          dsimp only [D_cnt]; push_cast; nlinarith only [hmul, hlog2]
        calc Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32))
            < Real.exp ((D_cnt : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hlt
          _ = (2 : ℝ) ^ D_cnt := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      exact h1.trans_lt h2
    have hlog2N : (Nat.log 2 (2 * N) : ℝ) ≤ 8 * L := by
      have h2N : (2 * N : ℕ) ≤ 4 * X := by have : N ≤ M * N := Nat.le_mul_of_pos_left N hM1; omega
      have hpow : (2 : ℝ) ^ Nat.log 2 (2 * N) ≤ 4 * Real.exp L :=
        (by exact_mod_cast (Nat.pow_log_le_self 2 (by omega : 2 * N ≠ 0)).trans h2N : (2 : ℝ) ^ Nat.log 2 (2 * N) ≤ 4 * (X : ℝ)).trans
          (by linarith only [hX_le_expL])
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_ne_zero L), Real.log_exp] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      nlinarith only [hlog, hlog2, hlog4, hL1000]
    -- The shift stays h in the energy and the coprimality restrictions.
    let cfgOf : ℕ → GoldbachMod8b.Mod8bDynCfg := fun D_idx =>
      { x := 16, h := h, k := k, M := M, N := N, J_aux := J_aux, R_pow := R_pow, D_idx := D_idx,
        hx := le_rfl, hh := hh1, hk := hk1, hM := hM1, hN := hN1, P := P,
        hV_eq := hV_eq, hPoolCopH := fun i p hp => (hpool i p hp).1,
        j := j, A0 := A0, L := L, hL := hL2,
        b := GoldbachMod8b.q4y, α := α, β := β }
    have hqf2 := qf2_chowla (J_aux := J_aux) (R_pow := R_pow) (D_cnt := D_cnt) (Z := Z)
      hh1 hk1 hM1 hN1 P hV_eq (fun i p hp => (hpool i p hp).1) α β j
      (A0 := A0) (L := L) (Cα := max C_alpha 1) (Cβ := L ^ C_beta) (pMin := pMin) (Vmin := 1 / 8)
      hL2 hLA0_ge1 (by positivity) (by positivity) (Real.exp_pos _) (by norm_num)
      hpool_le_Z h5Y_lt_Z hpMax_D hlog2N (fun i p hp => (hpool i p hp).2.1.le) (fun i => (hV_bd i).1)
      (fun m hm => (hα_bd m hm).trans (le_max_left _ _)) hβ_bd hα_rough hβ_cop
    dsimp only at hqf2
    -- Bound the reconstruction error via qkx_chowla
    have hrecon_le :
        16 * Y ^ 2 * ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * (1 / 8 : ℝ)))) *
          ((max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2 *
            (4 * ((4 * ((M * N : ℕ) : ℝ) / Y) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
              ((4 * (M * N) : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 2) +
            (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) * (88 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3))) +
        16 * Y ^ 2 * ((k : ℝ) / (pMin * (1 / 8 : ℝ))) *
          ((max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2 *
            (4 * ((4 * ((M * N : ℕ) : ℝ) / Y) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
              ((4 * (M * N) : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 2))) +
        11264 * ((k : ℝ) / (pMin * (1 / 8 : ℝ))) * ((M * N : ℕ) : ℝ) * Y * (max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2 *
          ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
        45056 * (k : ℝ) * (max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2 * ((M * N : ℕ) : ℝ) * Y *
          ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin ≤
        (1 / 4 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos) := by
      have hMN1 : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM1 hN1
      have hpMin1 : 1 ≤ pMin := Real.one_le_exp (by positivity)
      have hY_le_MN : Y ≤ ((M * N : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : Real.exp (L / 2 - (A_pos + 5) * Real.log L) ≤ ((M * N : ℕ) : ℝ) := by
          have hpow : L ^ (A_pos + 5) = Real.exp ((A_pos + 5) * Real.log L) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
          calc Real.exp (L / 2 - (A_pos + 5) * Real.log L)
              = Real.exp (L / 2) / Real.exp ((A_pos + 5) * Real.log L) := Real.exp_sub _ _
            _ = Real.exp (L / 2) / L ^ (A_pos + 5) := by rw [hpow]
            _ ≤ (X : ℝ) / L ^ (A_pos + 5) := div_le_div_of_nonneg_right hX_ge_half (by positivity)
            _ ≤ ((M * N : ℕ) : ℝ) := hMN_lo
        have h2 : Real.exp (L / 16) ≤ ((M * N : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          have hexp_le : L / 4 ≤ L / 2 - (A_pos + 5) * Real.log L := by
            have hk_nn : 0 ≤ (k : ℝ) * L ^ (1 / 2 - ε / 8) := by positivity
            linarith only [ho.hY_MN, hk_nn, hL1000]
          calc Real.exp (L / 16) = (Real.exp (L / 4)) ^ (1 / 4 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
            _ ≤ (Real.exp (L / 2 - (A_pos + 5) * Real.log L)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.exp_nonneg _) (Real.exp_le_exp.mpr hexp_le) (by norm_num)
            _ ≤ ((M * N : ℕ) : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.exp_nonneg _) h1 (by norm_num)
        have h3 : (k : ℝ) * L ^ (1 / 2 - ε / 8) ≤ L / 16 := by
          have hlog_nn : 0 ≤ (A_pos + 5) * Real.log L := mul_nonneg (by linarith) (Real.log_nonneg hL1)
          linarith only [ho.hY_MN, hlog_nn]
        exact hY_bounds.2.trans ((Real.exp_le_exp.mpr h3).trans h2)
      have hlog_4MN : 1 + Real.log (4 * ((M * N : ℕ) : ℝ)) ≤ 4 * L := by
        have h1 : 4 * ((M * N : ℕ) : ℝ) ≤ 8 * Real.exp L := by
          have : ((M * N : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hMN_hi
          linarith only [this, hX_le_expL]
        have hlog := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) (Real.exp_ne_zero L), Real.log_exp] at hlog
        have hlog8 : Real.log 8 ≤ 3 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        linarith only [hlog, hlog8, hL1000]
      have hsqrt_beat : (1 + (k : ℝ)) ^ 2 * (1 + (max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2) *
          ((10 : ℝ) ^ (10 : ℕ)) * L ^ (3 * A0 + 6 + A_pos) ≤ Real.sqrt pMin := by
        have hsq : Real.sqrt pMin = Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8)) := by
          dsimp [pMin]; rw [← Real.exp_half]; ring_nf
        rw [hsq]
        have hL2Cb : (L ^ C_beta) ^ 2 = L ^ (2 * C_beta) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
        have hL2Cb1 : 1 ≤ L ^ (2 * C_beta) := Real.one_le_rpow hL1 (by linarith)
        have h1 : 1 + (max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2 ≤ (1 + (max C_alpha 1) ^ 2) * L ^ (2 * C_beta) := by
          rw [hL2Cb]; nlinarith only [hL2Cb1]
        have hadd : L ^ (2 * C_beta) * L ^ (3 * A0 + 6 + A_pos) = L ^ (2 * C_beta + 3 * A0 + 6 + A_pos) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        calc _ ≤ (1 + (k : ℝ)) ^ 2 * ((1 + (max C_alpha 1) ^ 2) * L ^ (2 * C_beta)) * ((10 : ℝ) ^ (10 : ℕ)) * L ^ (3 * A0 + 6 + A_pos) := by gcongr
          _ = (1 + (k : ℝ)) ^ 2 * (1 + (max C_alpha 1) ^ 2) * ((10 : ℝ) ^ (10 : ℕ)) * (L ^ (2 * C_beta) * L ^ (3 * A0 + 6 + A_pos)) := by ring
          _ = (1 + (k : ℝ)) ^ 2 * (1 + (max C_alpha 1) ^ 2) * ((10 : ℝ) ^ (10 : ℕ)) * L ^ (2 * C_beta + 3 * A0 + 6 + A_pos) := by rw [hadd]
          _ ≤ Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8)) := ho.hRecon
      have hqkx := qkx_chowla (L := L) (Y := Y) (MN := ((M * N : ℕ) : ℝ)) (pMin := pMin)
        (Cα := max C_alpha 1) (Cβ := L ^ C_beta) (A0 := A0) (A_pos := A_pos) (k := k) (J_aux := J_aux)
        hL2 hY1 hMN1 hpMin1 (by positivity) (by positivity) hLA0_ge1 hApos.le hY_le_MN hlog_4MN hJ_le_L hsqrt_beat
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hqkx
    -- Apply qh4_eps to each D_idx ∈ range D_cnt
    have hper_D : ∀ D_idx ∈ range D_cnt,
        ‖GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
          (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
          ((cfgOf D_idx).D : ℂ)‖ ≤
        (1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos - 1) := by
      intro D_idx hDmem
      have hDlt : D_idx < D_cnt := mem_range.mp hDmem
      have hD1 : (1 : ℝ) ≤ (cfgOf D_idx).D := by
        unfold GoldbachMod8b.Mod8bDynCfg.D; dsimp only [cfgOf]; exact one_le_pow₀ (by norm_num)
      have hD_le : (cfgOf D_idx).D ≤ Real.exp (6 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := by
        unfold GoldbachMod8b.Mod8bDynCfg.D; dsimp only [cfgOf]
        have h1 : (2 : ℝ) ^ D_idx ≤ (2 : ℝ) ^ D_cnt := pow_le_pow_right₀ (by norm_num) hDlt.le
        have hlog2 : Real.log 2 ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith only [Real.add_one_le_exp (1 : ℝ)]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2)).le
        have hexp_le : (D_cnt : ℝ) * Real.log 2 ≤ 6 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) := by
          have h1' : (1 : ℝ) ≤ L ^ (1 / 2 - 3 * ε / 32) := Real.one_le_rpow hL1 (by linarith)
          have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hmul : (⌈(2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤
              2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) + Real.log 2 := by
            have := mul_le_mul_of_nonneg_right hceil hlog2_pos.le
            rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at this; exact this
          dsimp only [D_cnt]; push_cast; nlinarith only [hmul, hlog2, h1', hk1R]
        calc (2 : ℝ) ^ D_idx ≤ (2 : ℝ) ^ D_cnt := h1
          _ = Real.exp ((D_cnt : ℝ) * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          _ ≤ Real.exp (6 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := Real.exp_le_exp.mpr hexp_le
      have hDY_le : (cfgOf D_idx).D * (cfgOf D_idx).Y ≤ Real.exp (7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := by
        have hβ_le : L ^ (1 / 2 - ε / 8) ≤ L ^ (1 / 2 - 3 * ε / 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have hY_le' : (cfgOf D_idx).Y ≤ Real.exp ((k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) :=
          hY_bounds.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hβ_le (Nat.cast_nonneg _)))
        calc (cfgOf D_idx).D * (cfgOf D_idx).Y
            ≤ Real.exp (6 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) * Real.exp ((k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) :=
              mul_le_mul hD_le hY_le' (cfgOf D_idx).Y_pos.le (Real.exp_nonneg _)
          _ = Real.exp (7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := by rw [← Real.exp_add]; congr 1; ring
      have hDY_rpow : ((cfgOf D_idx).D * (cfgOf D_idx).Y) ^ (1 / (2 * ((cfgOf D_idx).R : ℝ))) ≤ 2 := by
        have hRpos : (0 : ℝ) < ((cfgOf D_idx).R : ℝ) := by exact_mod_cast (by omega : 0 < R)
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv : 7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) / (2 * ((cfgOf D_idx).R : ℝ)) ≤ Real.log 2 := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) ≤ (1 / 4 : ℝ) * L ^ (1 / 2 - ε / 16) := by
            have hnn : 0 ≤ (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) := by positivity
            linarith only [ho.hR_DY, hnn]
          have h2 : (1 / 4 : ℝ) * L ^ (1 / 2 - ε / 16) ≤ ((cfgOf D_idx).R : ℝ) := by
            unfold GoldbachMod8b.Mod8bDynCfg.R; dsimp only [cfgOf]; linarith only [hR_lo]
          nlinarith only [h1, h2, hlog2, hRpos]
        calc ((cfgOf D_idx).D * (cfgOf D_idx).Y) ^ (1 / (2 * ((cfgOf D_idx).R : ℝ)))
            ≤ (Real.exp (7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32))) ^ (1 / (2 * ((cfgOf D_idx).R : ℝ))) :=
              Real.rpow_le_rpow (by have := (cfgOf D_idx).D_pos; have := (cfgOf D_idx).Y_pos; positivity) hDY_le (by positivity)
          _ = Real.exp (7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) / (2 * ((cfgOf D_idx).R : ℝ))) := by
              rw [← Real.exp_mul, mul_one_div]
          _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hdiv
          _ = 2 := Real.exp_log (by norm_num)
      have hx16 : 16 ≤ x_ag := by
        have h1 : (16 : ℝ) ≤ Real.exp (L / 2) := by
          have := Real.add_one_le_exp (L / 2); linarith only [this, hL1000]
        exact h1.trans hX_ge_half
      have hxδ_ge2 : 2 ≤ x_ag ^ δ0 := by
        have h1 : Real.exp (L / 100) ≤ x_ag ^ δ0 := by
          calc Real.exp (L / 100) = (Real.exp (L / 2)) ^ δ0 := by dsimp [δ0]; rw [← Real.exp_mul]; congr 1; ring
            _ ≤ x_ag ^ δ0 := Real.rpow_le_rpow (Real.exp_nonneg _) hX_ge_half (by norm_num)
        linarith only [Real.add_one_le_exp (L / 100), hL1000, h1]
      have hxA : x_ag ^ δ0 ≤ (cfgOf D_idx).A_box := by
        unfold GoldbachMod8b.Mod8bDynCfg.A_box; dsimp only [cfgOf]
        have hD1' : (1 : ℝ) ≤ (2 : ℝ) ^ D_idx := one_le_pow₀ (by norm_num)
        have hDY1 : 1 ≤ (2 : ℝ) ^ D_idx * (2 : ℝ) ^ j := by nlinarith only [hD1', hY1]
        have : (M : ℝ) ≤ (2 : ℝ) ^ D_idx * (2 : ℝ) ^ j * (M : ℝ) := by nlinarith only [hDY1, Nat.cast_nonneg (α := ℝ) M]
        exact hM_ge.trans this
      have hxB : x_ag ^ δ0 ≤ (cfgOf D_idx).B_box := hN_ge
      -- The support of the dyadic weight forces Y > L^(A_pos+5),
      -- so the lower bound on MN gives h ≤ X < YMN.
      have hhAB : ((cfgOf D_idx).h : ℝ) < (cfgOf D_idx).A_box * (cfgOf D_idx).B_box := by
        unfold GoldbachMod8b.Mod8bDynCfg.A_box GoldbachMod8b.Mod8bDynCfg.B_box; dsimp only [cfgOf]
        have hY_gt : L ^ (A_pos + 5) < Y := by
          have h1 : L ^ (A_pos + 5) ≤ (L ^ A0) ^ 5 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A0, E0, C_exp]; linarith)
          linarith only [h1, hY_big, Real.rpow_pos_of_pos hLpos (A_pos + 5)]
        have hMNc : (M : ℝ) * (N : ℝ) = ((M * N : ℕ) : ℝ) := by push_cast; rfl
        have h1 : (h : ℝ) < Y * ((M * N : ℕ) : ℝ) := by
          have hpos : 0 < (X : ℝ) / L ^ (A_pos + 5) := div_pos (Nat.cast_pos.mpr (hh1.trans hhX)) (Real.rpow_pos_of_pos hLpos _)
          calc (h : ℝ) ≤ (X : ℝ) := by exact_mod_cast hhX
            _ = L ^ (A_pos + 5) * ((X : ℝ) / L ^ (A_pos + 5)) := by field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
            _ < Y * ((X : ℝ) / L ^ (A_pos + 5)) := mul_lt_mul_of_pos_right hY_gt hpos
            _ ≤ Y * ((M * N : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hMN_lo hYpos.le
        have h2 : Y * ((M * N : ℕ) : ℝ) ≤ (2 : ℝ) ^ D_idx * Y * (M : ℝ) * (N : ℝ) := by
          rw [← hMNc]; have hMNnn : 0 ≤ (M : ℝ) * (N : ℝ) := by positivity
          have hD1' : (1 : ℝ) ≤ (2 : ℝ) ^ D_idx := one_le_pow₀ (by norm_num)
          have : Y ≤ (2 : ℝ) ^ D_idx * Y := by nlinarith only [hD1', hYpos]
          nlinarith only [this, hMNnn]
        exact h1.trans_le h2
      have hpMin_ge : Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8)) ≤ pMin :=
        Real.exp_le_exp.mpr (by linarith only [Real.rpow_nonneg hLpos.le (ε / 8)])
      have hlam_min : ∀ i, L ^ (ε / 8) ≤ lam i := hlam_lo
      have hlam_lo' : (1 / 2 : ℝ) * L ^ (ε / 8) ≤ L ^ (ε / 8) := by linarith only [Real.rpow_nonneg hLpos.le (ε / 8)]
      have hcV_bd : ∀ v ∈ (cfgOf D_idx).physGoodV, ‖(cfgOf D_idx).cV v‖ ≤ max C_alpha 1 * L ^ C_beta := fun v _ =>
        cV_bound_local (cfgOf D_idx) (by positivity) (by positivity)
          (fun m hm => (hα_bd m hm).trans (le_max_left _ _)) hβ_bd v
      exact qh4_eps (cfgOf D_idx) G lam (pMax := pMax) (ε := ε) (x_ag := x_ag) (δ0 := δ0)
        (C_alpha := C_alpha) (C_beta := C_beta) (A_pos := A_pos) (C_exp := C_exp) (E0 := E0)
        (c_crude := c_crude) (C_rem := C_rem) (C_br := C_br) (pMin := pMin) (lamMin := L ^ (ε / 8))
        hε0 hε1 ho (by norm_num) (by norm_num) hCa hCb hApos.le hCexp_nn hE0_nn (by linarith)
        (by dsimp [c_crude]; linarith) hCrem hCbr rfl rfl rfl hx16 hX_ge_half
        (by dsimp [x_ag, cfgOf]; exact_mod_cast (show h ≤ 2 * X by omega))
        (hxδ_ge2.trans hxA) (hxδ_ge2.trans hxB) hxA hxB hhAB hR16 hR_le hR_α hJ1_ge hJ1_le
        hD1 hY_bounds.1 hYhi2 hDY_le hDY_rpow (fun i => (hV_bd i).1) (fun i => (hV_bd i).2)
        hpMin_ge (fun i p => (hpool i p.1 p.2).2.1.le) hpMax_le hp_le_pMax hPcard_le
        (fun i => (Real.rpow_nonneg hLpos.le _).trans (hlam_lo i)) hsep hcard_lam
        (fun i p => hlam_p i p.1 p.2) hlam_min hlam_lo' hcV_bd hRem_thm hBr_thm
    -- Combine hqf2 + hrecon_le + ∑ D_idx, hper_D
    have hsumD_le :
        ‖∑ D_idx ∈ range D_cnt,
          GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
            (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
            ((cfgOf D_idx).D : ℂ)‖ ≤
        (1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos) := by
      have hL_mul : L * L ^ (-A_pos - 1) = L ^ (-A_pos) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos]; congr 1; ring
      calc _ ≤ ∑ D_idx ∈ range D_cnt,
              ‖GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
                (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
                ((cfgOf D_idx).D : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _D_idx ∈ range D_cnt, ((1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos - 1)) := sum_le_sum hper_D
        _ = (D_cnt : ℝ) * ((1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos - 1)) := by simp
        _ ≤ L * ((1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos - 1)) :=
            mul_le_mul_of_nonneg_right hDcnt_le_L (by positivity)
        _ = (1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * (L * L ^ (-A_pos - 1)) := by ring
        _ = (1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos) := by rw [hL_mul]
    have htri : ‖minorSum P h M N α β j A0 L‖ ≤
        ‖minorSum P h M N α β j A0 L -
          ∑ D_idx ∈ range D_cnt,
            GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
              (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
              ((cfgOf D_idx).D : ℂ)‖ +
        ‖∑ D_idx ∈ range D_cnt,
          GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
            (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
            ((cfgOf D_idx).D : ℂ)‖ := by
      have := norm_add_le (minorSum P h M N α β j A0 L -
        ∑ D_idx ∈ range D_cnt,
          GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
            (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
            ((cfgOf D_idx).D : ℂ))
        (∑ D_idx ∈ range D_cnt,
          GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
            (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
            ((cfgOf D_idx).D : ℂ))
      rwa [sub_add_cancel] at this
    have hnn_rhs : 0 ≤ ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos) := by positivity
    linarith only [htri, hqf2, hrecon_le, hsumD_le, hnn_rhs]
  · -- Trivial case: jv j vanishes everywhere on prodSet P
    push Not at hex_jv
    have h0 : minorSum P h M N α β j A0 L = 0 := by
      unfold minorSum ramareEnergy majSumGen; dsimp only
      have h1 : (∑ a ∈ prodSet P, ∑ b ∈ prodSet P, (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
          ∑ q ∈ Icc (-((⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1 : ℕ) : ℤ)) (((⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1 : ℕ) : ℤ)),
            ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q then
                α m * star (α r) * β n * star (β s) else 0) = 0 :=
        sum_eq_zero fun a ha => sum_eq_zero fun _ _ => by simp [hex_jv a ha]
      have h2 : (∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
            α m * star (α r) * β n * star (β s) *
            GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)) = 0 :=
        sum_eq_zero fun a ha => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
          sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp [hex_jv a ha]
      rw [h1, h2]; ring
    rw [h0, norm_zero]
    have hLnn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by have : 100 ≤ H := (le_max_left _ _).trans hH; omega : 1 ≤ H))
    positivity

end
end ADouble
