import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuTotal
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuTypeI
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuTypeTotal
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuVaughan
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuPool
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuGcd
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

-- Adapted from ChowlaLiouvilleTop.kcl_typical_all in KcRadicalChowlaLiouville.
-- The terminal point X and the shift h are independent here.
-- All shifted weights use natural subtraction; the Liouville value at zero vanishes.
open Finset ArithmeticFunction ChowlaLiouvilleTop
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU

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
theorem typical_core
    (hMajorArc : ∀ (_hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ε A0 C_beta A_maj : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1)
    (_hA0 : 1 ≤ A0) (_hCb : 0 ≤ C_beta) (_hAmaj : 1 ≤ A_maj) {k : ℕ} (_hk : 1 ≤ k),
    ∃ H₀ : ℕ, 100 ≤ H₀ ∧
      ∀ (H X h M N : ℕ) (P : GoldbachQuasiRh.PrimePoolData k) (β : ℕ → ℂ) (j : ℤ),
        H₀ ≤ H → h ∣ H → 1 ≤ h → h ≤ X → X ≤ H →
        (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
        1 ≤ M → 1 ≤ N → M * N ≤ X →
        (X : ℝ) / (Real.log (H : ℝ)) ^ (A_maj + 5) ≤ ((M * N : ℕ) : ℝ) →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ) →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (N : ℝ) →
        (∀ i : Fin k, ∃ j₀, P.pool i = ChowlaPoolTypeI.poolH ε H j₀) →
        (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) →
        (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i) →
        (∀ i : Fin k, ∀ p ∈ P.pool i,
          p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        ‖ChowlaMajor.majSum P h M N ⌊Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 16))⌋₊ j A0 (Real.log (H : ℝ)) β‖ ≤
          (X : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_maj))
    (hMinorArc : ∀ {ε A_pos C_alpha C_beta : ℝ}
    (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hApos : 0 < A_pos) (_hCa : 0 ≤ C_alpha) (_hCb : 0 ≤ C_beta),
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
        ‖ChowlaMinor.minorSum P h M N α β j A0 (Real.log (H : ℝ))‖ ≤
          ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_pos))
    :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
        let L := Real.log (H : ℝ)
        let typ := fun n : ℕ => 3 * k ≤ ((range (ChowlaPoolTypeI.poolB ε H)).filter
          (fun j => ChowlaPoolTypeI.hitH ε H j n)).card
        ∀ (X h : ℕ), h ∣ H → 1 ≤ h → h ≤ X → X ≤ H →
          (H : ℝ) * Real.exp (-(L ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
        ∀ b : Bool,
          |∑ n ∈ (Ioo 0 X).filter (fun n =>
            n.Coprime h ∧ typ (n - h) ∧ (b = true → ¬ typ n)),
            (liouville n : ℝ) * (liouville (n - h) : ℝ)| ≤
            4 * (X : ℝ) / L ^ (max A 10 + 4) := by
  intro ε hε0 hε1 A _hA
  -- Step 0: Derive GRH (q7f (1/2)) from New.grh
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun Q _ χ z _ hpos hlt hzero =>
    (New.zeros_on_line New.grh Q χ z hpos hlt hzero).le
  -- Step 1: Non-circular exponent hierarchy
  let A_eff : ℝ := max A 10
  have hAeff10 : 10 ≤ A_eff := le_max_right _ _
  let C_beta : ℝ := A_eff + 15
  let A_box : ℝ := 2 * C_beta + 2 * A_eff + 30
  let A_pos : ℝ := 2 * A_box + 2 * A_eff + 40
  let A_t : ℝ := A_eff + 15
  -- Step 2: Obtain k, A0, and module thresholds in exact non-circular order
  obtain ⟨k, hk1, A0, hA0_ge1, H₀_min, _, hMin_all⟩ :=
    hMinorArc (ε := ε) (A_pos := A_pos) (C_alpha := 1) (C_beta := C_beta)
      hε0 hε1 (by dsimp [A_pos, A_box, C_beta]; linarith) zero_le_one (by dsimp [C_beta]; linarith)
  obtain ⟨H₀_maj, _, hMaj_all⟩ :=
    hMajorArc hGRH (ε := ε) (A0 := A0) (C_beta := C_beta) (A_maj := A_pos)
      hε0 hε1 hA0_ge1 (by dsimp [C_beta]; linarith) (by dsimp [A_pos, A_box, C_beta]; linarith) hk1
  obtain ⟨H₀_tI, _, hTypeI_all⟩ :=
    CU.typeI_phiJ_liouville_bound hGRH (ε := ε) (A_t := A_t) hε0 hε1 (by dsimp [A_t]; linarith) k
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
  obtain ⟨u_e5, _, hue5⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := (2 : ℝ) ^ (3 * k)) (α := (3 * k : ℝ)) (c := 1) (β := 1)
    (by positivity) zero_lt_one zero_lt_one
  let L_poly : ℝ := max (max (64 ^ 10 : ℝ) (10 ^ 6 * (3 : ℝ) ^ k))
    (max (Real.exp u_e5) ((200 * ((k : ℝ) + 1)) ^ (16 / ε)))
  let L_thr : ℝ := max (max (max L_e1 L_e2) L_e3) L_poly
  let H₀ : ℕ := max (max (max H₀_min H₀_maj) (max H₀_tI H_m)) (max 100 (⌈Real.exp L_thr⌉₊ + 1))
  refine ⟨k, hk1, H₀, by dsimp [H₀]; omega, fun H hH => ?_⟩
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
  have hL_e3 : L_e3 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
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
  -- Number of 3k-patterns J is at most L.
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
  -- Global parameters z and S₀
  set z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
  set S₀ : ℕ := ⌊Real.exp (L ^ (1 - ε / 16))⌋₊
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
  intro X h hhdvd hh hle hXH hXlo b
  let P_typ : ℕ → Prop := fun v =>
    3 * k ≤ ((range (ChowlaPoolTypeI.poolB ε H)).filter (fun j => ChowlaPoolTypeI.hitH ε H j v)).card
  let Q_b : ℕ → Prop := fun v => b = true → ¬ P_typ v
  -- The scale of X supplies the estimates for the short variables.
  have hX_ge_half : Real.exp (L / 2) ≤ (X : ℝ) := by
    calc Real.exp (L / 2) ≤ Real.exp (L - L ^ (3 / 5 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp L * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [← Real.exp_add]; ring_nf
      _ = (H : ℝ) * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [← hH_exp]
      _ ≤ (X : ℝ) := hXlo
  have hX_rpow_100 : Real.exp (L / 200) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 : Real.exp (L / 200) = (Real.exp (L / 2)) ^ (1 / 100 : ℝ) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [h1]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hX_ge_half (by norm_num)
  have hX_rpow_50 : Real.exp (L / 100) ≤ (X : ℝ) ^ (1 / 50 : ℝ) := by
    have h1 : Real.exp (L / 100) = (Real.exp (L / 2)) ^ (1 / 50 : ℝ) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [h1]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hX_ge_half (by norm_num)
  have hX4 : 4 ≤ X := by
    have : (4 : ℝ) ≤ (X : ℝ) :=
      (by linarith [Real.add_one_le_exp (L / 2)] : (4 : ℝ) ≤ Real.exp (L / 2)).trans hX_ge_half
    exact_mod_cast this
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  -- Step 4.1: Empty g_sm and z-rough non-squarefree excision bound 2 * X / z ≤ X / L^(A_eff + 4)
  set g_sm : Finset ℕ := ∅
  have hg_sm_props : ∀ p ∈ g_sm, p.Prime ∧ p.Coprime h ∧ p ≤ z := fun p hp => absurd hp (Finset.notMem_empty p)
  have hg_sm_H : ∀ p ∈ g_sm, p.Prime ∧ p ∣ H := fun p hp => absurd hp (Finset.notMem_empty p)
  have hnsq_small : 2 * (X : ℝ) / (z : ℝ) ≤ (X : ℝ) / L ^ (A_eff + 4) := by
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
    calc 2 * (X : ℝ) / (z : ℝ) = (X : ℝ) * (2 / (z : ℝ)) := by ring
      _ ≤ (X : ℝ) * (1 / L ^ (A_eff + 4)) := mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg X)
      _ = (X : ℝ) / L ^ (A_eff + 4) := by ring
  -- Step 4.2: Set W = ⌈X^(1/50)⌉₊ and excise smoothPart > S₀ and roughPart ≤ W
  set W : ℕ := ⌈(X : ℝ) ^ (1 / 50 : ℝ)⌉₊
  have hW_ge : (X : ℝ) ^ (1 / 50 : ℝ) ≤ (W : ℝ) := Nat.le_ceil _
  have hW4 : 4 ≤ W := by
    have h1 : (4 : ℝ) ≤ Real.exp (L / 100) := by linarith [Real.add_one_le_exp (L / 100)]
    have h2 : (4 : ℝ) ≤ (W : ℝ) := h1.trans (hX_rpow_50.trans hW_ge)
    exact_mod_cast h2
  have hW1 : 1 ≤ W := by omega
  have hW_le_2 : (W : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 50 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ) := Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (X : ℝ) ^ (1 / 50 : ℝ) by positivity)]
  have h8S0_le : 8 * (S₀ : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ) := by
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
      _ ≤ (X : ℝ) ^ (1 / 50 : ℝ) := hX_rpow_50
  have hprod_le : (((2 * W) * S₀ * W : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ) := by
    push_cast
    calc 2 * (W : ℝ) * (S₀ : ℝ) * (W : ℝ)
        ≤ 2 * (2 * (X : ℝ) ^ (1 / 50 : ℝ)) * (S₀ : ℝ) * (2 * (X : ℝ) ^ (1 / 50 : ℝ)) := by gcongr
      _ = (8 * (S₀ : ℝ)) * ((X : ℝ) ^ (1 / 50 : ℝ) * (X : ℝ) ^ (1 / 50 : ℝ)) := by ring
      _ ≤ (X : ℝ) ^ (1 / 50 : ℝ) * ((X : ℝ) ^ (1 / 50 : ℝ) * (X : ℝ) ^ (1 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_right h8S0_le (by positivity)
      _ = (X : ℝ) ^ (3 / 50 : ℝ) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
  have hprod_le_I : ((S₀ * W * W : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ) := by
    have hle_nat : S₀ * W * W ≤ (2 * W) * S₀ * W := by
      calc S₀ * W * W = W * S₀ * W := by ring
        _ ≤ (2 * W) * S₀ * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right S₀ (by omega))
    exact (Nat.cast_le.mpr hle_nat).trans hprod_le
  have h2W_le_H : 2 * W ≤ H := by
    have h1 : (2 * W : ℝ) ≤ (X : ℝ) := by
      have hle_nat : 2 * W ≤ (2 * W) * S₀ * W := by
        calc 2 * W = (2 * W) * 1 * 1 := by ring
          _ ≤ (2 * W) * S₀ * W := Nat.mul_le_mul (Nat.mul_le_mul_left _ hS₀1) hW1
      have hle1 : (2 * W : ℝ) ≤ (((2 * W) * S₀ * W : ℕ) : ℝ) := by exact_mod_cast hle_nat
      have hle2 : (X : ℝ) ^ (3 / 50 : ℝ) ≤ (X : ℝ) := by
        calc (X : ℝ) ^ (3 / 50 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _
      exact hle1.trans (hprod_le.trans hle2)
    have hXH_R : (X : ℝ) ≤ (H : ℝ) := by exact_mod_cast hXH
    exact_mod_cast h1.trans hXH_R
  -- Step 4.3: Split S_g into smoothPart ≤ S₀ ∧ W < roughPart plus smooth-tail & small-rough-tail
  set S_g := (Ioo 0 X).filter (fun n' =>
    n'.Coprime h ∧ P_typ (n' - h) ∧ Q_b n')
  set S_g_main := (Ioo 0 X).filter (fun n' =>
    n'.Coprime h ∧ P_typ (n' - h) ∧ Q_b n' ∧
    ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n')
  have hSmain_sub : S_g_main ⊆ S_g := fun n' hn' => by
    rcases mem_filter.mp hn' with ⟨hI, h1, h2, h3, _, _⟩
    exact mem_filter.mpr ⟨hI, h1, h2, h3⟩
  have htrim_SR :
      |(∑ n' ∈ S_g, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)) -
       (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ))| ≤
      2 * (X : ℝ) / L ^ (A_eff + 4) := by
    have hdiff : (∑ n' ∈ S_g, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)) -
        (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)) =
        ∑ n' ∈ S_g \ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ) := by
      have := Finset.sum_sdiff hSmain_sub (f := fun n' => (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ))
      linarith
    rw [hdiff]
    have hsub_u : S_g \ S_g_main ⊆
        (Icc 1 X).filter (fun n' => S₀ ≤ ChowlaCore.smoothPart z n') ∪ Icc 1 (S₀ * W) := by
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
    have htri : |∑ n' ∈ S_g \ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)| ≤
        (((Icc 1 X).filter (fun n' => S₀ ≤ ChowlaCore.smoothPart z n')).card : ℝ) + ((S₀ * W : ℕ) : ℝ) := by
      calc _ ≤ ∑ n' ∈ S_g \ S_g_main, |(ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n' ∈ S_g \ S_g_main, (1 : ℝ) := sum_le_sum fun n' _ => by
            rw [abs_mul]
            have a1 := ChowlaLiouvilleTypeI.abs_liouville_real_le_one n'
            have a2 := ChowlaLiouvilleTypeI.abs_liouville_real_le_one (n' - h)
            nlinarith only [a1, a2, abs_nonneg (ArithmeticFunction.liouville n' : ℝ), abs_nonneg (ArithmeticFunction.liouville (n' - h) : ℝ)]
        _ = ((S_g \ S_g_main).card : ℝ) := by simp
        _ ≤ ((((Icc 1 X).filter (fun n' => S₀ ≤ ChowlaCore.smoothPart z n')).card + (Icc 1 (S₀ * W)).card : ℕ) : ℝ) := by
            exact_mod_cast (card_le_card hsub_u).trans (card_union_le _ _)
        _ = _ := by simp [Nat.card_Icc]
    -- Smooth tail bound via card_large_smoothPart_le
    have hsm_tail :
        (((Icc 1 X).filter (fun n' => S₀ ≤ ChowlaCore.smoothPart z n')).card : ℝ) ≤
        (X : ℝ) / L ^ (A_eff + 4) := by
      refine (ChowlaCore.card_large_smoothPart_le z S₀ X hz8 hS₀1).trans ?_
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
      calc (X : ℝ) * (S₀ : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) * Real.exp (6 + 6 * Real.log (z : ℝ))
          = (X : ℝ) * ((S₀ : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) * Real.exp (6 + 6 * Real.log (z : ℝ))) := by ring
        _ ≤ (X : ℝ) * (1 / L ^ (A_eff + 4)) := mul_le_mul_of_nonneg_left hprod_exp (Nat.cast_nonneg X)
        _ = (X : ℝ) / L ^ (A_eff + 4) := by ring
    -- Small rough part bound S₀ * W ≤ X^(3/50) ≤ X / L^(A_eff + 4)
    have hrg_tail : ((S₀ * W : ℕ) : ℝ) ≤ (X : ℝ) / L ^ (A_eff + 4) := by
      have hle_nat : S₀ * W ≤ (2 * W) * S₀ * W := by
        calc S₀ * W = 1 * S₀ * W := by ring
          _ ≤ (2 * W) * S₀ * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right S₀ (by omega))
      have h1 : ((S₀ * W : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ) :=
        (Nat.cast_le.mpr hle_nat).trans hprod_le
      have h2 : (X : ℝ) ^ (3 / 50 : ℝ) * L ^ (A_eff + 4) ≤ (X : ℝ) := by
        have hLA : L ^ (A_eff + 4) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
          have hle : L ^ (A_eff + 4) ≤ 10 ^ 6 * L ^ (A_box + C_beta + A_eff + 20) := by
            have h1' := Real.rpow_le_rpow_of_exponent_le hL1 (show A_eff + 4 ≤ A_box + C_beta + A_eff + 20 by dsimp [A_box, C_beta]; linarith)
            have hnn : 0 ≤ L ^ (A_box + C_beta + A_eff + 20) := by positivity
            linarith
          exact hle.trans (hE2.trans hX_rpow_100)
        calc (X : ℝ) ^ (3 / 50 : ℝ) * L ^ (A_eff + 4)
            ≤ (X : ℝ) ^ (3 / 50 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left hLA (by positivity)
          _ = (X : ℝ) ^ (7 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
          _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _
      exact h1.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)).mpr h2)
    exact htri.trans ((add_le_add hsm_tail hrg_tail).trans_eq (by ring))
  -- Step 4.3b: Excise non-squarefree z-rough part: liouville n' -> liouville(smoothPart) * moebius(roughPart)
  have hexc_nsq :
      |(∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)) -
       (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
         (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ))| ≤
      2 * (X : ℝ) / (z : ℝ) :=
    CU.excise_non_sqfree_rough_bound (h := h) (by omega) S_g_main (filter_subset _ _)
      (fun v => (ArithmeticFunction.liouville v : ℝ)) ChowlaLiouvilleTypeI.abs_liouville_real_le_one
  -- Step 4.4: Partition P_typ (n' - h) into disjoint minimal 3k-patterns J ∈ powersetCard (3*k)
  have hpart_J :
      (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
        (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)) =
      ∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
        ∑ n' ∈ (Ioo 0 X).filter (fun n' =>
            n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
            ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
          (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
            (moebius (ChowlaCore.roughPart z n') : ℝ) *
            (if (∀ p ∈ g_sm, ¬ p ∣ n' - h) ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (n' - h)
             then (ArithmeticFunction.liouville (n' - h) : ℝ) else 0) := by
    have hQb_inv : ∀ n' ∈ Ioo 0 X, Q_b n' ↔ Q_b (ChowlaCore.smoothPart z n') := fun n' hn' => by
      have hn1 : 1 ≤ n' := (mem_Ioo.mp hn').1
      have hmul := ChowlaCore.smoothPart_mul_roughPart z n' hn1
      dsimp only [Q_b, P_typ]
      refine imp_congr_right fun _ => not_congr ?_
      conv_lhs => rw [← hmul]
      exact typ_smooth_rough_iff hpool_le_z (ChowlaCore.roughPart_isRough z n')
    rw [Finset.sum_comm]
    have hinner : ∀ n' ∈ (Ioo 0 X).filter (fun n' =>
        n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
        ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
        (∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
          (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
            (moebius (ChowlaCore.roughPart z n') : ℝ) *
            (if (∀ p ∈ g_sm, ¬ p ∣ n' - h) ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (n' - h)
             then (ArithmeticFunction.liouville (n' - h) : ℝ) else 0)) =
        if (∀ p ∈ g_sm, ¬ p ∣ n' - h) ∧ P_typ (n' - h) then
          (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
            (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)
        else 0 := by
      intro n' _
      by_cases hg_sub : ∀ p ∈ g_sm, ¬ p ∣ n' - h
      · have hphi := ChowlaCore.typ_eq_sum_phiJ (ChowlaPoolTypeI.poolB ε H) (3 * k) (by omega)
          (ChowlaPoolTypeI.hitH ε H) (n' - h)
        have hrhs :
            (∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
              (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
                (moebius (ChowlaCore.roughPart z n') : ℝ) *
                (if (∀ p ∈ g_sm, ¬ p ∣ n' - h) ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (n' - h)
                 then (ArithmeticFunction.liouville (n' - h) : ℝ) else 0)) =
            ((ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
              (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)) *
              ∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
                if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (n' - h) then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun J _ => ?_
          by_cases hJ : ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (n' - h)
          · rw [ite_eq_left ⟨hg_sub, hJ⟩, ite_eq_left hJ]; ring
          · rw [ite_eq_right (fun hc => hJ hc.2), ite_eq_right hJ]; ring
        have hphi' :
            (if P_typ (n' - h) then (1 : ℝ) else 0) =
            ∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
              if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (n' - h) then (1 : ℝ) else 0 := hphi
        rw [hrhs, ← hphi']
        by_cases hP : P_typ (n' - h)
        · rw [ite_eq_left hP, ite_eq_left ⟨hg_sub, hP⟩, mul_one]
        · rw [ite_eq_right hP, ite_eq_right (fun hc => hP hc.2), mul_zero]
      · rw [ite_eq_right (fun hc => hg_sub hc.1)]
        refine sum_eq_zero fun J _ => ?_
        rw [ite_eq_right (fun hc => hg_sub hc.1), mul_zero]
    rw [sum_congr rfl hinner, ← Finset.sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext n'; simp only [S_g_main, g_sm, mem_filter, Finset.notMem_empty, false_implies, implies_true, true_and]
    constructor
    · rintro ⟨hI, c1, c2, c3, c4, c5⟩
      exact ⟨⟨hI, c1, (hQb_inv n' hI).mp c3, c4, c5⟩, c2⟩
    · rintro ⟨⟨hI, c1, c3, c4, c5⟩, c2⟩
      exact ⟨hI, c1, c2, (hQb_inv n' hI).mpr c3, c4, c5⟩
  -- Step 4.5: Per-J bound ≤ X / L^(A_eff + 5) via Vaughan split + Type I + Type II
  have hper_J : ∀ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
      |∑ n' ∈ (Ioo 0 X).filter (fun n' =>
          n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
          ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
        (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
          (moebius (ChowlaCore.roughPart z n') : ℝ) *
          (if (∀ p ∈ g_sm, ¬ p ∣ n' - h) ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (n' - h)
           then (ArithmeticFunction.liouville (n' - h) : ℝ) else 0)| ≤
      (X : ℝ) / L ^ (A_eff + 5) := by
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
        (∑ n' ∈ (Ioo 0 X).filter (fun n' =>
            n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
            ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
          (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
            (moebius (ChowlaCore.roughPart z n') : ℝ) *
            (if (∀ p ∈ g_sm, ¬ p ∣ n' - h) ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (n' - h)
             then (ArithmeticFunction.liouville (n' - h) : ℝ) else 0)) =
        ∑ n' ∈ (Ioo 0 X).filter (fun n' =>
            n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
            ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
          (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
            (moebius (ChowlaCore.roughPart z n') : ℝ) * F_J_R (n' - h) :=
      sum_congr rfl fun n' _ => by dsimp only [F_J_R]; simp only [hphi_iff]
    rw [hcongr_F]
    -- Vaughan smooth-rough split
    have hvaugh := CU.vaughan_smooth_rough_split (S₀ := S₀) hX1 hh hle hW1 g_sm
      (fun p hp => ⟨(hg_sm_props p hp).1, (hg_sm_props p hp).2.2⟩) Q_b F_J_R
    dsimp only at hvaugh
    rw [hvaugh]
    -- Type I bound (adapt g_sm = ∅)
    have hTypeI_raw := hTypeI_all H X h hH_tI hhdvd hh hle hXH hXlo J Avoid hJsub hJcard hAvoid_sub
    have hTypeI_g :
        let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
        ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime h → (q : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ) →
          N₁ ≤ N₂ → q * N₂ < X →
          |∑ m ∈ Ioc N₁ N₂,
            if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ g_sm, ¬ p ∣ q * m - h) ∧
               ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (q * m - h)) ∧
                (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * m - h)))
            then (ArithmeticFunction.liouville (q * m - h) : ℝ) else 0| ≤
            ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (X : ℝ) ^ (85 / 100 : ℝ) := by
      dsimp only
      intro q N₁ N₂ hq hqH hq_le hN hbound
      have hraw := hTypeI_raw q N₁ N₂ hq hqH hq_le hN hbound
      have hsum_eq :
          (∑ m ∈ Ioc N₁ N₂,
            if m.Coprime h ∧ (∀ p ∈ (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h), ¬ p ∣ m) ∧
               (∀ p ∈ g_sm, ¬ p ∣ q * m - h) ∧
               ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (q * m - h)) ∧
                (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * m - h)))
            then (ArithmeticFunction.liouville (q * m - h) : ℝ) else 0) =
          (∑ m ∈ Ioc N₁ N₂,
            if m.Coprime h ∧ (∀ p ∈ (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h), ¬ p ∣ m) ∧
               ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (q * m - h)) ∧
                (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * m - h)))
            then (ArithmeticFunction.liouville (q * m - h) : ℝ) else 0) :=
        sum_congr rfl fun m _ => by
          simp only [g_sm, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
      rw [hsum_eq]
      exact hraw
    dsimp only at hTypeI_g
    have hTI := CU.typeI_total_bound (ε := ε) (A_t := A_t) (k := k)
      (by omega) hX1 hh hle hS₀1 hW1 hLpos hS₀_le_H (by omega) hprod_le_I
      g_sm hg_sm_props Q_b J Avoid hJsub hJcard hAvoid_sub hTypeI_g
    dsimp only at hTI
    -- Build pool P, lam, J_ram from J
    obtain ⟨P, lam, J_ram, _hJram_sub, hpool_eq, hV_eq, hV_bd, hpool, hlam_lo, hsep, hcard_lam, hlam_p, hFac_all⟩ :=
      CU.build_pool_data_of_3k hε0 hε1 (by omega) hhdvd hk1 J hJ (hMertens_all H hH_m)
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
          _ ≤ (W : ℝ) := hX_rpow_50.trans hW_ge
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
      exact h1.trans (hE2.trans ((Real.exp_le_exp.mpr (by linarith only [hLpos] : L / 200 ≤ L / 100)).trans (hX_rpow_50.trans hW_ge)))
    have hpMin4 : 4 ≤ Real.exp (L ^ (ε / 8)) := by
      have hLA1 : (1 : ℝ) ≤ L ^ (A_box + C_beta + A_eff + 20) := Real.one_le_rpow hL1 (by dsimp [A_box, C_beta]; linarith only [hAeff10])
      have h4 : (4 : ℝ) ≤ 10 ^ 6 * ((k : ℝ) + 1) * L ^ (A_box + C_beta + A_eff + 20) := by
        have hk1' : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
        nlinarith only [hLA1, hk1']
      exact h4.trans hE1
    -- Apply typeII_total_bound.
    have hTII := CU.typeII_total_bound (ε := ε) (A0 := A0) (A_pos := A_pos) (A_t := A_t)
      (A_box := A_box) (C_beta := C_beta) (H := H) (h := h) (z := z) (S₀ := S₀) (W := W) (k := k)
      hε0 hH100 hX4 hh hle hXH hS₀1 hS₀_le_H hW4 h2W_le_H hW_ge hprod_le
      (by dsimp [A_pos, A_box, C_beta]; linarith) (by dsimp [C_beta]; linarith) (by dsimp [A_box, C_beta]; linarith)
      (by linarith) hTdiv_ge hκW rfl P hV_bd
      (fun i p hp => ⟨(hpool i p hp).1, (hpool i p hp).2.1, hp2_le_W i p hp⟩)
      hpMin4 ha_lt g_sm hg_sm_props Q_b J Avoid hJsub hJcard hAvoid_sub
      F_q hFac.2.1 hFac.2.2.1 hFac.2.2.2 hTypeI_g
      (fun M N β j hWM hWN hMN hMN_lo hβ_bd hβ_cop _ =>
        hMaj_all H X h M N P β j hH_maj hhdvd hh hle hXH hXlo (by omega) (by omega) hMN hMN_lo
          (hW_ge.trans (by exact_mod_cast hWM)) (hW_ge.trans (by exact_mod_cast hWN))
          hpool_eq hV_eq (fun i => (hV_bd i).1) hpool hβ_bd hβ_cop)
      (fun M N β j hWM hWN hMN hMN_lo hβ_bd hβ_cop _ =>
        hMin_all H X h M N P lam
          (fun m => (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 z m)
          β j hH_min hh hle hXH hXlo (by omega) (by omega) hMN_lo (by omega)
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
            have hc1 : m.Coprime h := by by_contra hnc; rw [ite_eq_right hnc, zero_mul, zero_mul] at hnz; exact hnz rfl
            have hc2 : ∀ p ∈ m.primeFactors, z < p := by
              unfold GoldbachQuasiRh.q25 at hnz
              split_ifs at hnz with hc
              · exact hc
              · rw [mul_zero] at hnz; exact absurd rfl hnz
            exact ⟨hc1, hc2⟩)
          hβ_bd hβ_cop)
    dsimp only at hTII
    -- Bound each term of hTI + hTII by (X : ℝ) / L^(A_eff + 5)
    set κ : ℝ := 1 / L ^ A_box
    set K : ℕ := ⌈Real.log (X : ℝ) / Real.log (1 + κ)⌉₊ + 1
    have hK_le : (K : ℝ) ≤ L ^ (A_box + 2) := by
      have hκ0 : 0 < κ := by dsimp [κ]; positivity
      have hκ1 : κ ≤ 1 := by
        dsimp [κ]; exact div_le_one_of_le₀ (Real.one_le_rpow hL1 (by dsimp [A_box, C_beta]; linarith)) (by positivity)
      have hlog1κ := kcl_log_one_add_ge_half hκ0 hκ1
      have hlogh_le : Real.log (X : ℝ) ≤ L := Real.log_le_log hXpos (by exact_mod_cast hXH)
      have hdiv : Real.log (X : ℝ) / Real.log (1 + κ) ≤ 2 * L ^ (A_box + 1) := by
        calc Real.log (X : ℝ) / Real.log (1 + κ)
            ≤ L / (κ / 2) := div_le_div₀ hLpos.le hlogh_le (by positivity) hlog1κ
          _ = 2 * L * L ^ A_box := by dsimp [κ]; field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
          _ = 2 * L ^ (A_box + 1) := by
              rw [mul_assoc, mul_comm L (L ^ A_box)]
              conv_lhs => arg 2; arg 2; rw [← Real.rpow_one L]
              rw [← Real.rpow_add hLpos]
      have hceil : (K : ℝ) ≤ 2 * L ^ (A_box + 1) + 2 := by
        dsimp [K]; push_cast
        linarith [Nat.ceil_lt_add_one (show 0 ≤ Real.log (X : ℝ) / Real.log (1 + κ) by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX1)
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
    have hterm_TI1 : (X : ℝ) * (1 + L) ^ 3 / L ^ A_t ≤ (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by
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
      calc (X : ℝ) * (1 + L) ^ 3 / L ^ A_t
          ≤ (X : ℝ) * (8 * L ^ (3 : ℝ)) / L ^ A_t := by gcongr
        _ = (X : ℝ) * (8 * L ^ (3 : ℝ) / L ^ A_t) := by ring
        _ ≤ (X : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg X)
        _ = (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by ring
    have hterm_div : 4 * (X : ℝ) * (1 + L) ^ 7 / L ^ C_beta ≤ (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by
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
      calc 4 * (X : ℝ) * (1 + L) ^ 7 / L ^ C_beta
          ≤ 4 * (X : ℝ) * (128 * L ^ (7 : ℝ)) / L ^ C_beta := by gcongr
        _ = (X : ℝ) * (512 * L ^ (7 : ℝ) / L ^ C_beta) := by ring
        _ ≤ (X : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg X)
        _ = (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by ring
    have hterm_bnd :
        L ^ C_beta * (X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) ≤
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by
      have h3h_le : 3 / (X : ℝ) ≤ κ := by
        dsimp [κ]
        rw [div_le_div_iff₀ hXpos (Real.rpow_pos_of_pos hLpos _), one_mul]
        have h1 : 3 * L ^ A_box ≤ 10 ^ 6 * L ^ (A_box + C_beta + A_eff + 20) := by
          have := Real.rpow_le_rpow_of_exponent_le hL1 (show A_box ≤ A_box + C_beta + A_eff + 20 by dsimp [C_beta]; linarith)
          have hnn : 0 ≤ L ^ (A_box + C_beta + A_eff + 20) := Real.rpow_nonneg hLpos.le _
          linarith
        exact h1.trans (hE2.trans ((Real.exp_le_exp.mpr (by linarith : L / 200 ≤ L / 2)).trans hX_ge_half))
      have hsq_in : (12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3 ≤ (16 * L ^ (2 - A_box / 2)) ^ 2 := by
        have h1 : (12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3 ≤ (13 * κ) * (8 * L ^ (3 : ℝ)) := by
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
      have hsqrt : Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) ≤ 16 * L ^ (2 - A_box / 2) :=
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
      calc L ^ C_beta * (X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3)
          ≤ L ^ C_beta * (X : ℝ) * (16 * L ^ (2 - A_box / 2)) := by gcongr
        _ = (X : ℝ) * (L ^ C_beta * (16 * L ^ (2 - A_box / 2))) := by ring
        _ ≤ (X : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg X)
        _ = (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by ring
    have hterm_dyad :
        (K : ℝ) * (2 * L) *
          (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) +
           8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) +
           (X : ℝ) * L ^ (C_beta - A_pos - 5)) ≤
        (3 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by
      have hK2L : (K : ℝ) * (2 * L) ≤ 2 * L ^ (A_box + 3) := by
        have heq : L ^ (A_box + 2) * L = L ^ (A_box + 3) := by
          conv_lhs => arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]; congr 1; ring
        calc (K : ℝ) * (2 * L) ≤ L ^ (A_box + 2) * (2 * L) := mul_le_mul_of_nonneg_right hK_le (by positivity)
          _ = 2 * (L ^ (A_box + 2) * L) := by ring
          _ = 2 * L ^ (A_box + 3) := by rw [heq]
      -- Subterm 1: main dyadic Ramare bound
      have hs1 : (2 * L ^ (A_box + 3)) * (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2)) ≤
          (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by
        have hfl : ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) ≤ 3 * L := by
          push_cast; linarith [Nat.floor_le (show 0 ≤ 2 * L by positivity)]
        have h1 : (2 * L ^ (A_box + 3)) * (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2)) ≤
            (X : ℝ) * ((36 * (3 : ℝ) ^ k) * L ^ (-(A_eff + 16))) := by
          have hpow : L ^ (A_box + 3) * L * L ^ (-A_pos / 2) = L ^ (-(A_eff + 16)) := by
            conv_lhs => arg 1; arg 2; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
            congr 1; dsimp [A_pos]; ring
          calc _ ≤ (2 * L ^ (A_box + 3)) * (6 * (3 * L) * (3 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2)) := by gcongr
            _ = (X : ℝ) * ((36 * (3 : ℝ) ^ k) * (L ^ (A_box + 3) * L * L ^ (-A_pos / 2))) := by ring
            _ = (X : ℝ) * ((36 * (3 : ℝ) ^ k) * L ^ (-(A_eff + 16))) := by rw [hpow]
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
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg X)).trans_eq (by ring))
      -- Subterm 2: p^2 excision
      have hs2 : (2 * L ^ (A_box + 3)) * (8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8))) ≤
          (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by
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
        calc _ = (X : ℝ) * (16 * (k : ℝ) * L ^ (A_box + 3) * L ^ C_beta / Real.exp (L ^ (ε / 8))) := by ring
          _ ≤ (X : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg X)
          _ = (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by ring
      -- Subterm 3: small-MN trivial bound
      have hs3 : (2 * L ^ (A_box + 3)) * ((X : ℝ) * L ^ (C_beta - A_pos - 5)) ≤
          (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by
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
        calc _ = (X : ℝ) * (2 * L ^ (A_box + 3) * L ^ (C_beta - A_pos - 5)) := by ring
          _ ≤ (X : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg X)
          _ = (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by ring
      calc (K : ℝ) * (2 * L) * _
          ≤ (2 * L ^ (A_box + 3)) * _ := mul_le_mul_of_nonneg_right hK2L (by positivity)
        _ = (2 * L ^ (A_box + 3)) * (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2)) +
            (2 * L ^ (A_box + 3)) * (8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8))) +
            (2 * L ^ (A_box + 3)) * ((X : ℝ) * L ^ (C_beta - A_pos - 5)) := by ring
        _ ≤ (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
            (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
            (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by
            exact add_le_add (add_le_add hs1 hs2) hs3
        _ = (3 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by ring
    have hterm_sing : (2 * L) * L ^ C_beta * ((X : ℝ) / (W : ℝ)) ≤ (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by
      have h1 : 2 * L * L ^ C_beta / (W : ℝ) ≤ (1 / 16 : ℝ) / L ^ (A_eff + 5) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hW1) (Real.rpow_pos_of_pos hLpos _)]
        have hpow : L * L ^ C_beta * L ^ (A_eff + 5) ≤ L ^ (A_box + C_beta + A_eff + 20) := by
          conv_lhs => arg 1; arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A_box, C_beta]; linarith)
        have hW_big : 32 * (L * L ^ C_beta * L ^ (A_eff + 5)) ≤ (W : ℝ) :=
          (mul_le_mul (by norm_num) hpow (by positivity) (by positivity)).trans
            (hE2.trans ((Real.exp_le_exp.mpr (by linarith : L / 200 ≤ L / 100)).trans (hX_rpow_50.trans hW_ge)))
        linarith
      calc _ = (X : ℝ) * (2 * L * L ^ C_beta / (W : ℝ)) := by ring
        _ ≤ (X : ℝ) * ((1 / 16 : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg X)
        _ = (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by ring
    have hterm_h91 : (1 + (K : ℝ)) * (X : ℝ) ^ (91 / 100 : ℝ) ≤ (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      have h1K : 1 + (K : ℝ) ≤ 2 * L ^ (A_box + 2) := by
        have : (1 : ℝ) ≤ L ^ (A_box + 2) := Real.one_le_rpow hL1 (by dsimp [A_box, C_beta]; linarith)
        linarith
      have hLA : 32 * L ^ (A_box + 2) * L ^ (A_eff + 5) ≤ (X : ℝ) ^ (9 / 100 : ℝ) := by
        have hpow : L ^ (A_box + 2) * L ^ (A_eff + 5) ≤ L ^ (A_box + C_beta + A_eff + 20) := by
          rw [← Real.rpow_add hLpos]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [C_beta]; linarith)
        have h1 : 32 * L ^ (A_box + 2) * L ^ (A_eff + 5) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
          rw [mul_assoc]
          exact (mul_le_mul (by norm_num) hpow (by positivity) (by positivity)).trans (hE2.trans hX_rpow_100)
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num))
      have hmul : (1 + (K : ℝ)) * (X : ℝ) ^ (91 / 100 : ℝ) * L ^ (A_eff + 5) ≤ (1 / 16 : ℝ) * (X : ℝ) := by
        calc (1 + (K : ℝ)) * (X : ℝ) ^ (91 / 100 : ℝ) * L ^ (A_eff + 5)
            ≤ (2 * L ^ (A_box + 2)) * (X : ℝ) ^ (91 / 100 : ℝ) * L ^ (A_eff + 5) := by gcongr
          _ = (1 / 16 : ℝ) * ((32 * L ^ (A_box + 2) * L ^ (A_eff + 5)) * (X : ℝ) ^ (91 / 100 : ℝ)) := by ring
          _ ≤ (1 / 16 : ℝ) * ((X : ℝ) ^ (9 / 100 : ℝ) * (X : ℝ) ^ (91 / 100 : ℝ)) := by gcongr
          _ = (1 / 16 : ℝ) * (X : ℝ) := by
              rw [← Real.rpow_add hXpos, show (9 / 100 : ℝ) + 91 / 100 = 1 by norm_num, Real.rpow_one]
      linarith
    -- Combine Type I + Type II bounds.
    have htri_vaugh :
        |-(∑ s ∈ (Icc 1 S₀).filter (fun s =>
            ChowlaCore.isSmooth z s ∧ s ≤ S₀ ∧ s.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ s) ∧ Q_b s),
          ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            (ArithmeticFunction.liouville s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
              ∑ m ∈ Ioc 0 ((X - 1) / (s * d₁ * d₂)),
                if m.Coprime h ∧ (∀ p ∈ (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h), ¬ p ∣ m) ∧ W < d₁ * d₂ * m
                then F_J_R ((s * d₁ * d₂) * m - h) else 0) +
         (∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X,
            if m * n < X then
              (if m.Coprime h ∧ ChowlaCore.isRough z m then (moebius m : ℝ) else 0) *
              (if n.Coprime h ∧
                  (ChowlaCore.isSmooth z (ChowlaCore.smoothPart z n) ∧
                   ChowlaCore.smoothPart z n ≤ S₀ ∧ (ChowlaCore.smoothPart z n).Coprime h ∧
                   (∀ p ∈ g_sm, ¬ p ∣ ChowlaCore.smoothPart z n) ∧ Q_b (ChowlaCore.smoothPart z n)) ∧
                  W < ChowlaCore.roughPart z n
                then (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n) : ℝ) *
                  (-(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0))
                else 0) * F_J_R (m * n - h) else 0)| ≤
        (X : ℝ) * (1 + L) ^ 3 / L ^ A_t + (X : ℝ) ^ (91 / 100 : ℝ) +
        (4 * (X : ℝ) * (1 + L) ^ 7 / L ^ C_beta +
         L ^ C_beta * (X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) +
         (K : ℝ) * (2 * L) *
           (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) +
            8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) +
            (X : ℝ) * L ^ (C_beta - A_pos - 5)) +
         (2 * L) * L ^ C_beta * ((X : ℝ) / (W : ℝ)) +
         (X : ℝ) * (1 + L) ^ 3 / L ^ A_t + (K : ℝ) * (X : ℝ) ^ (91 / 100 : ℝ)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      exact add_le_add hTI hTII
    refine htri_vaugh.trans ?_
    have hpos_rhs : 0 ≤ (X : ℝ) / L ^ (A_eff + 5) := by positivity
    have h91 : (X : ℝ) ^ (91 / 100 : ℝ) + (K : ℝ) * (X : ℝ) ^ (91 / 100 : ℝ) =
        (1 + (K : ℝ)) * (X : ℝ) ^ (91 / 100 : ℝ) := by ring
    have hsum9 :
        (X : ℝ) * (1 + L) ^ 3 / L ^ A_t +
        (X : ℝ) * (1 + L) ^ 3 / L ^ A_t +
        4 * (X : ℝ) * (1 + L) ^ 7 / L ^ C_beta +
        L ^ C_beta * (X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) +
        (K : ℝ) * (2 * L) *
          (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) +
           8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) +
           (X : ℝ) * L ^ (C_beta - A_pos - 5)) +
        (2 * L) * L ^ C_beta * ((X : ℝ) / (W : ℝ)) +
        (1 + (K : ℝ)) * (X : ℝ) ^ (91 / 100 : ℝ) ≤
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (3 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) := by
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hterm_TI1 hterm_TI1) hterm_div) hterm_bnd) hterm_dyad) hterm_sing) hterm_h91
    have hsum_eq :
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (3 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) +
        (1 / 16 : ℝ) * (X : ℝ) / L ^ (A_eff + 5) =
        (9 / 16 : ℝ) * ((X : ℝ) / L ^ (A_eff + 5)) := by ring
    linarith only [h91, hsum9, hsum_eq, hpos_rhs]
  -- Step 4.6: Sum hper_J over J ∈ powersetCard (3*k), then combine with htrim_SR + hexc_nsq
  have hmain_bound :
      |∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
        (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)| ≤
      (X : ℝ) / L ^ (A_eff + 4) := by
    rw [hpart_J]
    calc _ ≤ ∑ J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k),
            |∑ n' ∈ (Ioo 0 X).filter (fun n' =>
                n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Q_b (ChowlaCore.smoothPart z n') ∧
                ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
              (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
                (moebius (ChowlaCore.roughPart z n') : ℝ) *
                (if (∀ p ∈ g_sm, ¬ p ∣ n' - h) ∧ ChowlaCore.phiJ (ChowlaPoolTypeI.hitH ε H) J (n' - h)
                 then (ArithmeticFunction.liouville (n' - h) : ℝ) else 0)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _J ∈ (range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k), ((X : ℝ) / L ^ (A_eff + 5)) :=
          sum_le_sum hper_J
      _ = (((range (ChowlaPoolTypeI.poolB ε H)).powersetCard (3 * k)).card : ℝ) * ((X : ℝ) / L ^ (A_eff + 5)) := by simp
      _ ≤ L * ((X : ℝ) / L ^ (A_eff + 5)) := mul_le_mul_of_nonneg_right hJ_card_le_L (by positivity)
      _ = (X : ℝ) / L ^ (A_eff + 4) := by
          have heq : L ^ (A_eff + 5) = L * L ^ (A_eff + 4) := by
            conv_rhs => arg 1; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos]; congr 1; ring
          rw [heq]; field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos (A_eff + 4)).ne']
  have htri1 :
      |∑ n' ∈ S_g, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)| ≤
      |(∑ n' ∈ S_g, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)) -
       (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ))| +
      |(∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)) -
       (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
         (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ))| +
      |∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
        (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)| := by
    have h1 := abs_add_le
      ((∑ n' ∈ S_g, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)) -
       (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)))
      (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ))
    rw [sub_add_cancel] at h1
    have h2 := abs_add_le
      ((∑ n' ∈ S_g_main, (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)) -
       (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
         (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ)))
      (∑ n' ∈ S_g_main, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
        (moebius (ChowlaCore.roughPart z n') : ℝ) * (ArithmeticFunction.liouville (n' - h) : ℝ))
    rw [sub_add_cancel] at h2
    linarith
  refine htri1.trans ?_
  calc _ ≤ 2 * (X : ℝ) / L ^ (A_eff + 4) + (X : ℝ) / L ^ (A_eff + 4) + (X : ℝ) / L ^ (A_eff + 4) := by
        exact add_le_add (add_le_add htrim_SR (hexc_nsq.trans hnsq_small)) hmain_bound
    _ = 4 * (X : ℝ) / L ^ (A_eff + 4) := by ring

end CU
