import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIJacobiDualFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamParamFI

/-!
# Seam Range L² Bound for the 2D Jacobi Line Operator (FI 1998)

Instantiates `seam_master_parametric_bound` (from `TypeIIDispersionSeamParamFI`) with
explicit power-law parameters and `DualLineOperator.primal_jacobi_line_l2_heath_brown_FI`
to close the seam range `L^(99/100) ≤ D ≤ L^(101/100)` with a power saving `L^(-1/1000)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Helper asymptotic lemmas -/

/-- For `a > 0`, `C > 0`, and `b > 0`, there exists `L₀` such that `C ≤ (L : ℝ) ^ b` for `L ≥ L₀`. -/
private lemma exists_threshold_const_le_rpow {C b : ℝ} (hb : 0 < b) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → C ≤ (L : ℝ) ^ b := by
  obtain ⟨L₀, hL₀⟩ := exists_threshold_log_pow_le_rpow (C := max C 1) (k := 0) (δ := b) hb
  refine ⟨max L₀ 2, fun L hL => ?_⟩
  have h1 := hL₀ L (le_trans (le_max_left _ _) hL)
  simp only [pow_zero, mul_one] at h1
  exact (le_max_left C 1).trans h1

/-- Floor bounds for `⌊(L : ℝ) ^ a⌋₊` once `(L : ℝ) ^ a ≥ 4`. -/
private lemma floor_rpow_bounds {L : ℕ} {a : ℝ} (h4 : 4 ≤ (L : ℝ) ^ a) :
    2 ≤ ⌊(L : ℝ) ^ a⌋₊ ∧
    (1 / 2 : ℝ) * (L : ℝ) ^ a ≤ (⌊(L : ℝ) ^ a⌋₊ : ℝ) ∧
    (⌊(L : ℝ) ^ a⌋₊ : ℝ) ≤ (L : ℝ) ^ a := by
  have hnn : 0 ≤ (L : ℝ) ^ a := by linarith
  have h2 : 2 ≤ ⌊(L : ℝ) ^ a⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hle : (⌊(L : ℝ) ^ a⌋₊ : ℝ) ≤ (L : ℝ) ^ a := Nat.floor_le hnn
  have hgt : (L : ℝ) ^ a - 1 < (⌊(L : ℝ) ^ a⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  exact ⟨h2, by linarith, hle⟩

/-- Elementary bound `(Nat.log 2 n + 1 : ℝ) ≤ 2 * Real.log (n : ℝ) + 2` for `1 ≤ n`. -/
private lemma nat_log2_add_one_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) + 2 := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hnat_nn : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hmul : (Nat.log 2 n : ℝ) * (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog2 hnat_nn).trans hlog
  push_cast
  linarith

/-- For `L ≥ 2`, `Real.log (2 * (L : ℝ) ^ 2) + 1 ≤ 3 * Real.log (L : ℝ) + 2`. -/
private lemma log_two_sq_add_one_le {L : ℕ} (hL : 2 ≤ L) :
    Real.log (2 * (L : ℝ) ^ 2) + 1 ≤ 3 * Real.log (L : ℝ) + 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h2L : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hle : 2 * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := by nlinarith
  have hlog : Real.log (2 * (L : ℝ) ^ 2) ≤ Real.log ((L : ℝ) ^ 3) :=
    Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

/-- For `1 ≤ L`, `(L : ℝ) ^ a * (L : ℝ) ^ b = (L : ℝ) ^ (a + b)` convenience wrapper. -/
private lemma nat_rpow_mul {L : ℕ} (hL : 1 ≤ L) (a b : ℝ) :
    (L : ℝ) ^ a * (L : ℝ) ^ b = (L : ℝ) ^ (a + b) :=
  (Real.rpow_add (by exact_mod_cast (by omega : 0 < L)) a b).symm

/-- For `1 ≤ L`, `(L : ℝ) ^ a / (L : ℝ) ^ b = (L : ℝ) ^ (a - b)` convenience wrapper. -/
private lemma nat_rpow_div {L : ℕ} (hL : 1 ≤ L) (a b : ℝ) :
    (L : ℝ) ^ a / (L : ℝ) ^ b = (L : ℝ) ^ (a - b) :=
  (Real.rpow_sub (by exact_mod_cast (by omega : 0 < L)) a b).symm

/-- For `1 ≤ L`, `Real.sqrt ((L : ℝ) ^ a) = (L : ℝ) ^ (a / 2)`. -/
private lemma nat_sqrt_rpow {L : ℕ} (hL : 1 ≤ L) (a : ℝ) :
    Real.sqrt ((L : ℝ) ^ a) = (L : ℝ) ^ (a / 2) := by
  have hLpos : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos]
  congr 1; ring

set_option maxHeartbeats 1200000 in
/-- Bound for the `B_max` hypothesis of `seam_master_parametric_bound` with `B_max = L^(168/100)`. -/
private lemma seam_Bmax_helper {C_hb : ℝ} (hC_hb : 0 < C_hb) :
    ∃ L₀ : ℕ, ∀ {L D : ℕ}, L₀ ≤ L →
      (L : ℝ) ^ (99 / 100 : ℝ) ≤ (D : ℝ) → (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) →
      ∀ {p : ℕ}, (L : ℝ) ^ (1 / 8 : ℝ) < (p : ℝ) → (p : ℝ) ≤ 2 * (L : ℝ) ^ (1 / 8 : ℝ) →
      let B₁ := ⌊(L : ℝ) ^ (1 / 150 : ℝ)⌋₊
      let B_u := ⌊(L : ℝ) ^ (1 / 30 : ℝ)⌋₊
      let R_small := ⌊(L : ℝ) ^ (35 / 100 : ℝ)⌋₊
      let D₀ := ⌊(L : ℝ) ^ (14 / 100 : ℝ)⌋₊
      let W : ℝ := (L : ℝ) ^ (1 / 50 : ℝ)
      let R_hi := Nat.ceil (2 * (L : ℝ) ^ 2 * W / ((p : ℝ) ^ 2 * (D : ℝ)))
      let M := 4 * B₁ * L / p + 2
      ∀ R : ℕ, R_small / (2 * (B₁ * B₁ ^ 4 * B_u)) ≤ R → R ≤ R_hi → 1 ≤ R →
        let L_f := 2 * M + 2
        let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ (1 / 1000 : ℝ)
        let M_qls : ℝ := (D₀ : ℝ) +
          4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
            ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
        8 * (B₁ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
            48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
        4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((B₁ : ℝ) / (R : ℝ)) * M_qls ≤
          (L : ℝ) ^ (168 / 100 : ℝ) := by
  obtain ⟨L1, hL1⟩ := exists_threshold_const_le_rpow (C := 16) (b := (1 / 150 : ℝ)) (by norm_num)
  obtain ⟨L2, hL2⟩ := exists_threshold_log_pow_le_rpow (C := 10 ^ 8 * (C_hb + 1)) (k := 2)
    (δ := (1 / 100 : ℝ)) (by norm_num)
  refine ⟨max (max L1 L2) 16, fun {L D} hL hDlo hDhi {p} hplo hphi => ?_⟩
  intro B₁ B_u R_small D₀ W R_hi M R hRlo hRhi hR1
  intro L_f K M_qls
  have hL16 : 16 ≤ L := (le_max_right _ _).trans hL
  have hL1' : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1'
  have hL1_ge : 16 ≤ (L : ℝ) ^ (1 / 150 : ℝ) := hL1 L ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hB1 := floor_rpow_bounds (L := L) (a := (1 / 150 : ℝ)) (by linarith)
  have hBu := floor_rpow_bounds (L := L) (a := (1 / 30 : ℝ))
    (by linarith [Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 150 : ℝ) ≤ 1 / 30)])
  have hRs := floor_rpow_bounds (L := L) (a := (35 / 100 : ℝ))
    (by linarith [Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 150 : ℝ) ≤ 35 / 100)])
  have hD0 := floor_rpow_bounds (L := L) (a := (14 / 100 : ℝ))
    (by linarith [Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 150 : ℝ) ≤ 14 / 100)])
  have hL2_ge := hL2 L ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hlogL_ge1 : 1 ≤ Real.log (L : ℝ) := by
    have h3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 3 ≤ L)
    have : Real.exp 1 ≤ (L : ℝ) := le_trans Real.exp_one_lt_d9.le (by linarith)
    exact (Real.le_log_iff_exp_le hLpos).mpr this
  have hlog2_ge1 : 1 ≤ (Real.log (L : ℝ) + 2) ^ 2 := by nlinarith
  have hC_rpow : 10 ^ 8 * (C_hb + 1) ≤ (L : ℝ) ^ (1 / 100 : ℝ) := by
    have hnn : 0 ≤ 10 ^ 8 * (C_hb + 1) := by positivity
    nlinarith
  -- Upper bound on `R_hi` and `R`: `R ≤ R_hi ≤ 3 * L^(78/100)`
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans (Real.rpow_pos_of_pos hLpos _) hplo
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hDlo
  have hRhi_le : (R_hi : ℝ) ≤ 3 * (L : ℝ) ^ (78 / 100 : ℝ) := by
    have hq_le : 2 * (L : ℝ) ^ 2 * W / ((p : ℝ) ^ 2 * (D : ℝ)) ≤ 2 * (L : ℝ) ^ (78 / 100 : ℝ) := by
      have hp2_lo : (L : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hplo.le 2
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le] at hsq
        norm_num at hsq; exact hsq
      have hden_lo : (L : ℝ) ^ (124 / 100 : ℝ) ≤ (p : ℝ) ^ 2 * (D : ℝ) := by
        calc (L : ℝ) ^ (124 / 100 : ℝ)
            = (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (99 / 100 : ℝ) := by rw [nat_rpow_mul hL1']; congr 1; norm_num
          _ ≤ (p : ℝ) ^ 2 * (D : ℝ) := mul_le_mul hp2_lo hDlo (Real.rpow_nonneg hLpos.le _) (sq_nonneg _)
      have hnum_eq : 2 * (L : ℝ) ^ 2 * W = 2 * (L : ℝ) ^ (202 / 100 : ℝ) := by
        dsimp only [W]
        rw [show (L : ℝ) ^ 2 = (L : ℝ) ^ (2 : ℝ) by norm_cast, mul_assoc, nat_rpow_mul hL1']
        congr 2; norm_num
      rw [hnum_eq, div_le_iff₀ (mul_pos (pow_pos hp_pos 2) hD_pos)]
      calc 2 * (L : ℝ) ^ (202 / 100 : ℝ)
          = 2 * (L : ℝ) ^ (78 / 100 : ℝ) * (L : ℝ) ^ (124 / 100 : ℝ) := by
            rw [mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
        _ ≤ 2 * (L : ℝ) ^ (78 / 100 : ℝ) * ((p : ℝ) ^ 2 * (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_lo (by positivity)
    have hceil : (R_hi : ℝ) < 2 * (L : ℝ) ^ 2 * W / ((p : ℝ) ^ 2 * (D : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ (L : ℝ) ^ (78 / 100 : ℝ) := Real.one_le_rpow hL1R (by norm_num)
    linarith
  have hR_le : (R : ℝ) ≤ 3 * (L : ℝ) ^ (78 / 100 : ℝ) := le_trans (by exact_mod_cast hRhi) hRhi_le
  -- Lower bound on `R`: `(1/8) * L^(17/60) ≤ R`
  have hR_lo : (1 / 8 : ℝ) * (L : ℝ) ^ (17 / 60 : ℝ) ≤ (R : ℝ) := by
    have hden_le : (2 * (B₁ * B₁ ^ 4 * B_u) : ℝ) ≤ 2 * (L : ℝ) ^ (1 / 15 : ℝ) := by
      have h1 : (B₁ : ℝ) ^ 5 ≤ (L : ℝ) ^ (1 / 30 : ℝ) := by
        calc (B₁ : ℝ) ^ 5 ≤ ((L : ℝ) ^ (1 / 150 : ℝ)) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB1.2.2 5
          _ = (L : ℝ) ^ (1 / 30 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
      have h2 : (B₁ : ℝ) * (B₁ : ℝ) ^ 4 * (B_u : ℝ) ≤ (L : ℝ) ^ (1 / 15 : ℝ) := by
        calc (B₁ : ℝ) * (B₁ : ℝ) ^ 4 * (B_u : ℝ)
            = (B₁ : ℝ) ^ 5 * (B_u : ℝ) := by ring
          _ ≤ (L : ℝ) ^ (1 / 30 : ℝ) * (L : ℝ) ^ (1 / 30 : ℝ) :=
              mul_le_mul h1 hBu.2.2 (Nat.cast_nonneg _) (Real.rpow_nonneg hLpos.le _)
          _ = (L : ℝ) ^ (1 / 15 : ℝ) := by rw [nat_rpow_mul hL1']; congr 1; norm_num
      linarith
    have hden_posN : 0 < 2 * (B₁ * B₁ ^ 4 * B_u) := by
      have hB1p : 0 < B₁ := by omega
      have hBup : 0 < B_u := by omega
      positivity
    have hdiv_ge : (R_small : ℝ) / ((2 * (B₁ * B₁ ^ 4 * B_u) : ℕ) : ℝ) - 1 <
        ((R_small / (2 * (B₁ * B₁ ^ 4 * B_u)) : ℕ) : ℝ) := by
      have hlt : R_small < (R_small / (2 * (B₁ * B₁ ^ 4 * B_u)) + 1) * (2 * (B₁ * B₁ ^ 4 * B_u)) := by
        have := Nat.div_add_mod R_small (2 * (B₁ * B₁ ^ 4 * B_u))
        have := Nat.mod_lt R_small hden_posN
        nlinarith
      have hltR : (R_small : ℝ) < (((R_small / (2 * (B₁ * B₁ ^ 4 * B_u)) : ℕ) : ℝ) + 1) *
          ((2 * (B₁ * B₁ ^ 4 * B_u) : ℕ) : ℝ) := by exact_mod_cast hlt
      have hdposR : (0 : ℝ) < ((2 * (B₁ * B₁ ^ 4 * B_u) : ℕ) : ℝ) := by exact_mod_cast hden_posN
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdposR]
      exact hltR
    have hfrac_ge : (1 / 4 : ℝ) * (L : ℝ) ^ (17 / 60 : ℝ) ≤
        (R_small : ℝ) / ((2 * (B₁ * B₁ ^ 4 * B_u) : ℕ) : ℝ) := by
      have hdposR : (0 : ℝ) < ((2 * (B₁ * B₁ ^ 4 * B_u) : ℕ) : ℝ) := by exact_mod_cast hden_posN
      rw [le_div_iff₀ hdposR]
      have hden_le' : ((2 * (B₁ * B₁ ^ 4 * B_u) : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ (1 / 15 : ℝ) := by
        push_cast; exact hden_le
      calc (1 / 4 : ℝ) * (L : ℝ) ^ (17 / 60 : ℝ) * ((2 * (B₁ * B₁ ^ 4 * B_u) : ℕ) : ℝ)
          ≤ (1 / 4 : ℝ) * (L : ℝ) ^ (17 / 60 : ℝ) * (2 * (L : ℝ) ^ (1 / 15 : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le' (by positivity)
        _ = (1 / 2 : ℝ) * ((L : ℝ) ^ (17 / 60 : ℝ) * (L : ℝ) ^ (1 / 15 : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (L : ℝ) ^ (35 / 100 : ℝ) := by rw [nat_rpow_mul hL1']; congr 2; norm_num
        _ ≤ (R_small : ℝ) := hRs.2.1
    have h17_ge8 : 8 ≤ (L : ℝ) ^ (17 / 60 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 150 : ℝ) ≤ 17 / 60)
      linarith
    have hRloR : ((R_small / (2 * (B₁ * B₁ ^ 4 * B_u)) : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRlo
    linarith
  -- Bounds on `M` and `L_f`: `L^(529/600) ≤ M ≤ 5 * L^(529/600)`
  have hM_lo : (L : ℝ) ^ (529 / 600 : ℝ) ≤ (M : ℝ) := by
    have hp_posN : 0 < p := Nat.cast_pos.mp hp_pos
    have hdiv_ge : (4 * (B₁ : ℝ) * (L : ℝ)) / (p : ℝ) - 1 < ((4 * B₁ * L / p : ℕ) : ℝ) := by
      have hlt : 4 * B₁ * L < (4 * B₁ * L / p + 1) * p := by
        have := Nat.div_add_mod (4 * B₁ * L) p
        have := Nat.mod_lt (4 * B₁ * L) hp_posN
        nlinarith
      have hltR : 4 * (B₁ : ℝ) * (L : ℝ) < (((4 * B₁ * L / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos]; exact hltR
    have hq_ge : (L : ℝ) ^ (529 / 600 : ℝ) ≤ 4 * (B₁ : ℝ) * (L : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      calc (L : ℝ) ^ (529 / 600 : ℝ) * (p : ℝ)
          ≤ (L : ℝ) ^ (529 / 600 : ℝ) * (2 * (L : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hphi (Real.rpow_nonneg hLpos.le _)
        _ = 2 * ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 8 : ℝ)) := by ring
        _ = 2 * ((L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ)) := by
            rw [nat_rpow_mul hL1']
            have h1 : (L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) = (L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
            rw [h1, nat_rpow_mul hL1']; congr 2; norm_num
        _ = 4 * ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) * (L : ℝ) := by ring
        _ ≤ 4 * (B₁ : ℝ) * (L : ℝ) := by
            have := mul_le_mul_of_nonneg_left hB1.2.1 (by norm_num : (0 : ℝ) ≤ 4)
            exact mul_le_mul_of_nonneg_right this hLpos.le
    dsimp only [M]; push_cast; linarith
  have hM_le : (M : ℝ) ≤ 5 * (L : ℝ) ^ (529 / 600 : ℝ) := by
    have hdiv_le : ((4 * B₁ * L / p : ℕ) : ℝ) ≤ 4 * (B₁ : ℝ) * (L : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      exact_mod_cast Nat.div_mul_le_self (4 * B₁ * L) p
    have hq_le : 4 * (B₁ : ℝ) * (L : ℝ) / (p : ℝ) ≤ 4 * (L : ℝ) ^ (529 / 600 : ℝ) := by
      rw [div_le_iff₀ hp_pos]
      calc 4 * (B₁ : ℝ) * (L : ℝ)
          ≤ 4 * (L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB1.2.2 (by norm_num)) hLpos.le
        _ = (4 * (L : ℝ) ^ (529 / 600 : ℝ)) * (L : ℝ) ^ (1 / 8 : ℝ) := by
            have h1 : (L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) = (L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
            rw [mul_assoc, h1, nat_rpow_mul hL1', mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
        _ ≤ (4 * (L : ℝ) ^ (529 / 600 : ℝ)) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hplo.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
    have hge2 : (2 : ℝ) ≤ (L : ℝ) ^ (529 / 600 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 150 : ℝ) ≤ 529 / 600)
      linarith
    dsimp only [M]; push_cast; linarith
  have hLf_lo : 2 * (L : ℝ) ^ (529 / 600 : ℝ) ≤ (L_f : ℝ) := by dsimp only [L_f]; push_cast; linarith
  have hLf_le : (L_f : ℝ) ≤ 12 * (L : ℝ) ^ (529 / 600 : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (L : ℝ) ^ (529 / 600 : ℝ) := Real.one_le_rpow hL1R (by norm_num)
    dsimp only [L_f]; push_cast; linarith
  have hLf12R : (L_f : ℝ) + 12 * (R : ℝ) ≤ 48 * (L : ℝ) ^ (529 / 600 : ℝ) := by
    have h78_le : (L : ℝ) ^ (78 / 100 : ℝ) ≤ (L : ℝ) ^ (529 / 600 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
    linarith
  have hD06_le : (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ)) ≤ (L_f : ℝ) := by
    have hD06 : (D₀ : ℝ) ^ 6 ≤ (L : ℝ) ^ (84 / 100 : ℝ) := by
      calc (D₀ : ℝ) ^ 6 ≤ ((L : ℝ) ^ (14 / 100 : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD0.2.2 6
        _ = (L : ℝ) ^ (84 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
    have h84_le : (L : ℝ) ^ (84 / 100 : ℝ) ≤ (L : ℝ) ^ (529 / 600 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
    have hLf_pos : (0 : ℝ) < (L_f : ℝ) := by linarith [Real.rpow_pos_of_pos hLpos (529 / 600 : ℝ)]
    rw [div_le_iff₀ (by positivity)]
    have hLf_ge1 : (1 : ℝ) ≤ (L_f : ℝ) := by
      have := Real.one_le_rpow hL1R (by norm_num : (0 : ℝ) ≤ 529 / 600); linarith
    nlinarith
  -- Bound `K ≤ L^(2/1000)` and `(Nat.log 2 M + 1) ≤ 3 * (Real.log L + 1)`
  have hK_le : K ≤ (L : ℝ) ^ (2 / 1000 : ℝ) := by
    dsimp only [K]
    have hMR : (M : ℝ) * (2 * (R : ℝ)) ≤ (L : ℝ) ^ (2 : ℝ) := by
      have hprod : (M : ℝ) * (2 * (R : ℝ)) ≤ 30 * (L : ℝ) ^ (997 / 600 : ℝ) := by
        calc (M : ℝ) * (2 * (R : ℝ))
            ≤ (5 * (L : ℝ) ^ (529 / 600 : ℝ)) * (2 * (3 * (L : ℝ) ^ (78 / 100 : ℝ))) :=
              mul_le_mul hM_le (by linarith) (by positivity) (by positivity)
          _ = 30 * ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (78 / 100 : ℝ)) := by ring
          _ = 30 * (L : ℝ) ^ (997 / 600 : ℝ) := by rw [nat_rpow_mul hL1']; congr 2; norm_num
      have h30_le : (30 : ℝ) ≤ (L : ℝ) ^ (1 / 100 : ℝ) := by linarith
      have h997_le : 30 * (L : ℝ) ^ (997 / 600 : ℝ) ≤ (L : ℝ) ^ (2 : ℝ) := by
        calc 30 * (L : ℝ) ^ (997 / 600 : ℝ)
            ≤ (L : ℝ) ^ (1 / 100 : ℝ) * (L : ℝ) ^ (997 / 600 : ℝ) :=
              mul_le_mul_of_nonneg_right h30_le (Real.rpow_nonneg hLpos.le _)
          _ = (L : ℝ) ^ (1003 / 600 : ℝ) := by rw [nat_rpow_mul hL1']; congr 1; norm_num
          _ ≤ (L : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
      exact hprod.trans h997_le
    calc ((M : ℝ) * (2 * (R : ℝ))) ^ (1 / 1000 : ℝ)
        ≤ ((L : ℝ) ^ (2 : ℝ)) ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hMR (by norm_num)
      _ = (L : ℝ) ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_mul hLpos.le]; congr 1; norm_num
  have hlogM_le : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 4 * (Real.log (L : ℝ) + 1) := by
    have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
    have h1 := nat_log2_add_one_le_two_log hM1
    have hM_le_L : (M : ℝ) ≤ (L : ℝ) ^ (2 : ℝ) := by
      have h5 : (5 : ℝ) ≤ (L : ℝ) ^ (1 / 100 : ℝ) := by linarith
      calc (M : ℝ) ≤ 5 * (L : ℝ) ^ (529 / 600 : ℝ) := hM_le
        _ ≤ (L : ℝ) ^ (1 / 100 : ℝ) * (L : ℝ) ^ (529 / 600 : ℝ) :=
            mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hLpos.le _)
        _ = (L : ℝ) ^ (535 / 600 : ℝ) := by rw [nat_rpow_mul hL1']; congr 1; norm_num
        _ ≤ (L : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
    have hlogM : Real.log (M : ℝ) ≤ 2 * Real.log (L : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      calc Real.log (M : ℝ) ≤ Real.log ((L : ℝ) ^ (2 : ℝ)) := Real.log_le_log hMpos hM_le_L
        _ = 2 * Real.log (L : ℝ) := by rw [Real.log_rpow hLpos]
    linarith
  -- Piece 1: `8 * B₁ * (2 / D₀) * (L_f + 12 R)^2 ≤ (1/4) * L^(168/100)`
  have hP1 : 8 * (B₁ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2) ≤
      (1 / 4 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) := by
    have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := lt_of_lt_of_le (by positivity) hD0.2.1
    have hinvD0 : 2 / (D₀ : ℝ) ≤ 4 / (L : ℝ) ^ (14 / 100 : ℝ) := by
      rw [div_le_div_iff₀ hD0_pos (Real.rpow_pos_of_pos hLpos _)]
      have hD0lo : (1 / 2 : ℝ) * (L : ℝ) ^ (14 / 100 : ℝ) ≤ (D₀ : ℝ) := hD0.2.1
      linarith
    have hsq : ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 ≤ 2304 * (L : ℝ) ^ (529 / 300 : ℝ) := by
      calc ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2
          ≤ (48 * (L : ℝ) ^ (529 / 600 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hLf12R 2
        _ = 2304 * ((L : ℝ) ^ (529 / 600 : ℝ)) ^ 2 := by ring
        _ = 2304 * (L : ℝ) ^ (529 / 300 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 2; norm_num
    calc 8 * (B₁ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2)
        ≤ 8 * (L : ℝ) ^ (1 / 150 : ℝ) * ((4 / (L : ℝ) ^ (14 / 100 : ℝ)) * (2304 * (L : ℝ) ^ (529 / 300 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB1.2.2 (by norm_num))
            (mul_le_mul hinvD0 hsq (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = 73728 * ((L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) ^ (529 / 300 : ℝ) / (L : ℝ) ^ (14 / 100 : ℝ)) := by ring
      _ = 73728 * (L : ℝ) ^ (489 / 300 : ℝ) := by
          rw [nat_rpow_mul hL1', nat_rpow_div hL1']; congr 2; norm_num
      _ ≤ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) * (L : ℝ) ^ (489 / 300 : ℝ) := by
          have : (73728 : ℝ) ≤ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hLpos.le _)
      _ = (1 / 4 : ℝ) * (L : ℝ) ^ (492 / 300 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
      _ ≤ (1 / 4 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
  -- Piece 2: `8 * B₁ * (48 * R * (L_f + 12 R)) ≤ (1/4) * L^(168/100)`
  have hP2 : 8 * (B₁ : ℝ) * (48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) ≤
      (1 / 4 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) := by
    calc 8 * (B₁ : ℝ) * (48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ)))
        ≤ 8 * (L : ℝ) ^ (1 / 150 : ℝ) * (48 * (3 * (L : ℝ) ^ (78 / 100 : ℝ)) * (48 * (L : ℝ) ^ (529 / 600 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB1.2.2 (by norm_num))
            (mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by norm_num)) hLf12R (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 55296 * ((L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) ^ (78 / 100 : ℝ) * (L : ℝ) ^ (529 / 600 : ℝ)) := by ring
      _ = 55296 * (L : ℝ) ^ (1001 / 600 : ℝ) := by rw [nat_rpow_mul hL1', nat_rpow_mul hL1']; congr 2; norm_num
      _ ≤ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) * (L : ℝ) ^ (1001 / 600 : ℝ) := by
          have : (55296 : ℝ) ≤ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hLpos.le _)
      _ = (1 / 4 : ℝ) * (L : ℝ) ^ (1007 / 600 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
      _ ≤ (1 / 4 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
  -- Piece 3: `4 * (L_f + D₀^6/(4 L_f)) * (B₁ / R) * M_qls ≤ (1/2) * L^(168/100)`
  have hP3 : 4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((B₁ : ℝ) / (R : ℝ)) * M_qls ≤
      (1 / 2 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hMqls_nn : 0 ≤ M_qls := by
      dsimp only [M_qls, K]
      refine add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_hb.le) (Real.rpow_nonneg (by positivity) _)) ?_)
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
    have hpref : 4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) ≤ 96 * (L : ℝ) ^ (529 / 600 : ℝ) := by linarith
    have h1 : 4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((B₁ : ℝ) / (R : ℝ)) * M_qls ≤
        96 * (L : ℝ) ^ (529 / 600 : ℝ) * ((L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ)) * M_qls := by
      have hBR : (B₁ : ℝ) / (R : ℝ) ≤ (L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ) :=
        div_le_div_of_nonneg_right hB1.2.2 hR_pos.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hpref hBR (div_nonneg (Nat.cast_nonneg _) hR_pos.le)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))) hMqls_nn
    -- Split `M_qls = D₀ + 16 C_hb K D₀ M + 4 C_hb K (log₂ M + 1) √M (2 R)`
    have h3a : 96 * (L : ℝ) ^ (529 / 600 : ℝ) * ((L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ)) * (D₀ : ℝ) ≤
        (1 / 6 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) := by
      have hinvR : 1 / (R : ℝ) ≤ 8 / (L : ℝ) ^ (17 / 60 : ℝ) := by
        rw [div_le_div_iff₀ hR_pos (Real.rpow_pos_of_pos hLpos _)]; linarith only [hR_lo]
      have h768 : (768 : ℝ) ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) := by linarith only [hC_rpow, hC_hb]
      calc 96 * (L : ℝ) ^ (529 / 600 : ℝ) * ((L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ)) * (D₀ : ℝ)
          = 96 * (L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) * (1 / (R : ℝ)) * (D₀ : ℝ) := by ring
        _ ≤ 96 * (L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) * (8 / (L : ℝ) ^ (17 / 60 : ℝ)) * (L : ℝ) ^ (14 / 100 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinvR (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)) (Real.rpow_nonneg hLpos.le _)))
              hD0.2.2 (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)) (Real.rpow_nonneg hLpos.le _))
                (div_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)))
        _ = 768 * ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) ^ (14 / 100 : ℝ) / (L : ℝ) ^ (17 / 60 : ℝ)) := by ring
        _ = 768 * (L : ℝ) ^ (447 / 600 : ℝ) := by
            rw [nat_rpow_mul hL1', nat_rpow_mul hL1', nat_rpow_div hL1']; congr 2; norm_num
        _ ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) * (L : ℝ) ^ (447 / 600 : ℝ) :=
            mul_le_mul_of_nonneg_right h768 (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 6 : ℝ) * (L : ℝ) ^ (453 / 600 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
        _ ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
    have h3b : 96 * (L : ℝ) ^ (529 / 600 : ℝ) * ((L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ)) *
          (4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ))) ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) := by
      have hinvR : 1 / (R : ℝ) ≤ 8 / (L : ℝ) ^ (17 / 60 : ℝ) := by
        rw [div_le_div_iff₀ hR_pos (Real.rpow_pos_of_pos hLpos _)]; linarith only [hR_lo]
      have hnn_p1 : 0 ≤ 1536 * C_hb * ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) :=
        mul_nonneg (mul_nonneg (by norm_num) hC_hb.le)
          (mul_nonneg (Real.rpow_nonneg hLpos.le _) (Real.rpow_nonneg hLpos.le _))
      have hnn_inv : 0 ≤ (8 / (L : ℝ) ^ (17 / 60 : ℝ)) :=
        div_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)
      have hnn_DM : 0 ≤ (D₀ : ℝ) * (M : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hnn_K : 0 ≤ K := Real.rpow_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _
      have hstep1 : 1536 * C_hb * ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) * (1 / (R : ℝ)) ≤
          1536 * C_hb * ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) * (8 / (L : ℝ) ^ (17 / 60 : ℝ)) :=
        mul_le_mul_of_nonneg_left hinvR hnn_p1
      have hstep2 : 1536 * C_hb * ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) * (1 / (R : ℝ)) * K ≤
          1536 * C_hb * ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) * (8 / (L : ℝ) ^ (17 / 60 : ℝ)) * (L : ℝ) ^ (2 / 1000 : ℝ) :=
        mul_le_mul hstep1 hK_le hnn_K (mul_nonneg hnn_p1 hnn_inv)
      have hstep3 : (D₀ : ℝ) * (M : ℝ) ≤ (L : ℝ) ^ (14 / 100 : ℝ) * (5 * (L : ℝ) ^ (529 / 600 : ℝ)) :=
        mul_le_mul hD0.2.2 hM_le (Nat.cast_nonneg _) (Real.rpow_nonneg hLpos.le _)
      calc 96 * (L : ℝ) ^ (529 / 600 : ℝ) * ((L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ)) *
              (4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ)))
          = 1536 * C_hb * ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) *
              (1 / (R : ℝ)) * K * ((D₀ : ℝ) * (M : ℝ)) := by ring
        _ ≤ 1536 * C_hb * ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) *
              (8 / (L : ℝ) ^ (17 / 60 : ℝ)) * (L : ℝ) ^ (2 / 1000 : ℝ) *
              ((L : ℝ) ^ (14 / 100 : ℝ) * (5 * (L : ℝ) ^ (529 / 600 : ℝ))) :=
            mul_le_mul hstep2 hstep3 hnn_DM (mul_nonneg (mul_nonneg hnn_p1 hnn_inv) (Real.rpow_nonneg hLpos.le _))
        _ = 61440 * C_hb * ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) *
              (L : ℝ) ^ (2 / 1000 : ℝ) * (L : ℝ) ^ (14 / 100 : ℝ) * (L : ℝ) ^ (529 / 600 : ℝ) /
              (L : ℝ) ^ (17 / 60 : ℝ)) := by ring
        _ = 61440 * C_hb * (L : ℝ) ^ (4886 / 3000 : ℝ) := by
            rw [nat_rpow_mul hL1', nat_rpow_mul hL1', nat_rpow_mul hL1', nat_rpow_mul hL1', nat_rpow_div hL1']
            congr 2; norm_num
        _ ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) * (L : ℝ) ^ (4886 / 3000 : ℝ) := by
            have h1 : (1 : ℝ) ≤ (Real.log (L : ℝ) + 2) ^ 2 := by
              have hln : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1R
              nlinarith only [hln]
            have h2 : 10 ^ 8 * (C_hb + 1) ≤ (L : ℝ) ^ (1 / 100 : ℝ) := by
              have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 10 ^ 8 * (C_hb + 1) by linarith only [hC_hb])
              linarith only [this, hL2_ge]
            have h3 : 61440 * C_hb ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) := by linarith only [h2, hC_hb]
            exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 6 : ℝ) * (L : ℝ) ^ (4916 / 3000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
        _ ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
    have h3c : 96 * (L : ℝ) ^ (529 / 600 : ℝ) * ((L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ)) *
          (4 * C_hb * K * (((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))) ≤
          (1 / 6 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) := by
      have hsqrtM : Real.sqrt (M : ℝ) ≤ 3 * (L : ℝ) ^ (529 / 1200 : ℝ) := by
        calc Real.sqrt (M : ℝ) ≤ Real.sqrt (5 * (L : ℝ) ^ (529 / 600 : ℝ)) := Real.sqrt_le_sqrt hM_le
          _ = Real.sqrt 5 * Real.sqrt ((L : ℝ) ^ (529 / 600 : ℝ)) := Real.sqrt_mul (by norm_num) _
          _ ≤ 3 * Real.sqrt ((L : ℝ) ^ (529 / 600 : ℝ)) := by
              have h5 : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
              exact mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
          _ = 3 * (L : ℝ) ^ (529 / 1200 : ℝ) := by rw [nat_sqrt_rpow hL1']; congr 2; norm_num
      have hcancel : 96 * (L : ℝ) ^ (529 / 600 : ℝ) * ((L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ)) *
            (4 * C_hb * K * (((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))) =
          768 * C_hb * (L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) *
            K * (((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ)) := by
        field_simp [hR_pos.ne']; ring
      rw [hcancel]
      have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1R
      have hlog_bd : 9216 * C_hb * (Real.log (L : ℝ) + 1) ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) := by
        have h1 : Real.log (L : ℝ) + 1 ≤ (Real.log (L : ℝ) + 2) ^ 2 := by nlinarith only [hlogL_nn]
        have h2 : 9216 * C_hb * (Real.log (L : ℝ) + 1) ≤ 9216 * C_hb * (Real.log (L : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hC_hb.le)
        have h3 : 9216 * C_hb ≤ (1 / 6 : ℝ) * (10 ^ 8 * (C_hb + 1)) := by linarith only [hC_hb]
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (Real.log (L : ℝ) + 2))
        linarith only [h2, h4, hL2_ge]
      have hnn_p1 : 0 ≤ 768 * C_hb * (L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_hb.le) (Real.rpow_nonneg hLpos.le _))
          (Real.rpow_nonneg hLpos.le _)
      have hstep1 : 768 * C_hb * (L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) * K ≤
          768 * C_hb * (L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) ^ (2 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hK_le hnn_p1
      have hstep2 : ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) ≤
          (4 * (Real.log (L : ℝ) + 1)) * (3 * (L : ℝ) ^ (529 / 1200 : ℝ)) :=
        mul_le_mul hlogM_le hsqrtM (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (by linarith only [hlogL_nn]))
      calc 768 * C_hb * (L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) *
              K * (((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ))
          ≤ 768 * C_hb * (L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) *
              (L : ℝ) ^ (2 / 1000 : ℝ) * ((4 * (Real.log (L : ℝ) + 1)) * (3 * (L : ℝ) ^ (529 / 1200 : ℝ))) :=
            mul_le_mul hstep1 hstep2 (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
              (mul_nonneg hnn_p1 (Real.rpow_nonneg hLpos.le _))
        _ = (9216 * C_hb * (Real.log (L : ℝ) + 1)) *
              ((L : ℝ) ^ (529 / 600 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) ^ (2 / 1000 : ℝ) * (L : ℝ) ^ (529 / 1200 : ℝ)) := by ring
        _ = (9216 * C_hb * (Real.log (L : ℝ) + 1)) * (L : ℝ) ^ (7987 / 6000 : ℝ) := by
            rw [nat_rpow_mul hL1', nat_rpow_mul hL1', nat_rpow_mul hL1']; congr 2; norm_num
        _ ≤ ((1 / 6 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ)) * (L : ℝ) ^ (7987 / 6000 : ℝ) :=
            mul_le_mul_of_nonneg_right hlog_bd (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 6 : ℝ) * (L : ℝ) ^ (8047 / 6000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
        _ ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
    have hsplit : 96 * (L : ℝ) ^ (529 / 600 : ℝ) * ((L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ)) * M_qls =
        96 * (L : ℝ) ^ (529 / 600 : ℝ) * ((L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ)) * (D₀ : ℝ) +
        96 * (L : ℝ) ^ (529 / 600 : ℝ) * ((L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ)) *
          (4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ))) +
        96 * (L : ℝ) ^ (529 / 600 : ℝ) * ((L : ℝ) ^ (1 / 150 : ℝ) / (R : ℝ)) *
          (4 * C_hb * K * (((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))) := by
      dsimp only [M_qls]; ring
    linarith only [h1, hsplit, h3a, h3b, h3c]
  have h12 : 8 * (B₁ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
        48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) ≤ (1 / 2 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) := by
    rw [mul_add]; linarith only [hP1, hP2]
  linarith only [h12, hP3]

set_option maxHeartbeats 600000 in
/-- Bound for the `p ∣ d` term `(B_dyad D' + B_dyad (2 * D')) * (9 * L^2)`. -/
private lemma seam_Bdyad_helper {C_hb : ℝ} (hC_hb : 0 < C_hb) :
    ∃ L₀ : ℕ, ∀ {L D T_τ p : ℕ}, L₀ ≤ L →
      (L : ℝ) ^ (99 / 100 : ℝ) ≤ (D : ℝ) → (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) →
      1 ≤ T_τ → (T_τ : ℝ) ≤ (L : ℝ) ^ (1 / 1000 : ℝ) →
      (L : ℝ) ^ (1 / 8 : ℝ) < (p : ℝ) → (p : ℝ) ≤ 2 * (L : ℝ) ^ (1 / 8 : ℝ) →
      let D' := D / p
      let L_f := 2 * L + 2
      let D₀_p := ⌊(L : ℝ) ^ (1 / 10 : ℝ)⌋₊
      let B_dyad := fun (D1 : ℕ) =>
        let K : ℝ := ((L : ℝ) * (2 * (D1 : ℝ))) ^ (1 / 1000 : ℝ)
        let M_qls : ℝ := (D₀_p : ℝ) +
          4 * C_hb * K * (4 * (D₀_p : ℝ) * (L : ℝ) +
            ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ)))
        8 * (T_τ : ℝ) * ((2 / (D₀_p : ℝ)) * ((L_f : ℝ) + 12 * (D1 : ℝ)) ^ 2 +
            48 * (D1 : ℝ) * ((L_f : ℝ) + 12 * (D1 : ℝ))) +
        4 * ((L_f : ℝ) + (D₀_p : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D1 : ℝ)) * M_qls
      (B_dyad D' + B_dyad (2 * D')) * (9 * (L : ℝ) ^ 2) ≤
        (1 / 8 : ℝ) * ((L : ℝ) ^ 4 / (L : ℝ) ^ (1 / 1000 : ℝ)) := by
  obtain ⟨L1, hL1⟩ := exists_threshold_const_le_rpow (C := 16) (b := (1 / 10 : ℝ)) (by norm_num)
  obtain ⟨L2, hL2⟩ := exists_threshold_log_pow_le_rpow (C := 10 ^ 9 * (C_hb + 1)) (k := 2)
    (δ := (1 / 100 : ℝ)) (by norm_num)
  refine ⟨max (max L1 L2) 16, fun {L D T_τ p} hL hDlo hDhi hT1 hThi hplo hphi => ?_⟩
  intro D' L_f D₀_p B_dyad
  have hL16 : 16 ≤ L := (le_max_right _ _).trans hL
  have hL1' : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1'
  have hL1_ge : 16 ≤ (L : ℝ) ^ (1 / 10 : ℝ) := hL1 L ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hD0p := floor_rpow_bounds (L := L) (a := (1 / 10 : ℝ)) (by linarith)
  have hL2_ge := hL2 L ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hlogL_ge1 : 1 ≤ Real.log (L : ℝ) := by
    have h3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 3 ≤ L)
    have : Real.exp 1 ≤ (L : ℝ) := le_trans Real.exp_one_lt_d9.le (by linarith)
    exact (Real.le_log_iff_exp_le hLpos).mpr this
  have hC_rpow : 10 ^ 9 * (C_hb + 1) ≤ (L : ℝ) ^ (1 / 100 : ℝ) := by
    have hnn : 0 ≤ 10 ^ 9 * (C_hb + 1) := by positivity
    have hsq : 1 ≤ (Real.log (L : ℝ) + 2) ^ 2 := by nlinarith
    nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans (Real.rpow_pos_of_pos hLpos _) hplo
  have hp_posN : 0 < p := by
    by_contra h0; push_neg at h0
    have : (p : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp h0
    linarith
  have hD'_lo : (1 / 4 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) ≤ (D' : ℝ) := by
    have hdiv_ge : (D : ℝ) / (p : ℝ) - 1 < (D' : ℝ) := by
      have hlt : D < (D / p + 1) * p := by
        have := Nat.div_add_mod D p; have := Nat.mod_lt D hp_posN; nlinarith
      have hltR : (D : ℝ) < ((D' : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos]; exact hltR
    have hq_ge : (1 / 2 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      calc (1 / 2 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) * (p : ℝ)
          ≤ (1 / 2 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) * (2 * (L : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hphi (by positivity)
        _ = (L : ℝ) ^ (99 / 100 : ℝ) := by
            rw [show (1 / 2 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) * (2 * (L : ℝ) ^ (1 / 8 : ℝ)) =
              (L : ℝ) ^ (865 / 1000 : ℝ) * (L : ℝ) ^ (1 / 8 : ℝ) by ring, nat_rpow_mul hL1']
            congr 1; norm_num
        _ ≤ (D : ℝ) := hDlo
    have hge4 : (4 : ℝ) ≤ (L : ℝ) ^ (865 / 1000 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 10 : ℝ) ≤ 865 / 1000)
      linarith
    linarith
  have hD'_le : (D' : ℝ) ≤ (L : ℝ) ^ (885 / 1000 : ℝ) := by
    have hdiv_le : (D' : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self D p
    have hq_le : (D : ℝ) / (p : ℝ) ≤ (L : ℝ) ^ (885 / 1000 : ℝ) := by
      rw [div_le_iff₀ hp_pos]
      calc (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) := hDhi
        _ = (L : ℝ) ^ (885 / 1000 : ℝ) * (L : ℝ) ^ (1 / 8 : ℝ) := by rw [nat_rpow_mul hL1']; congr 1; norm_num
        _ ≤ (L : ℝ) ^ (885 / 1000 : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hplo.le (Real.rpow_nonneg hLpos.le _)
    exact hdiv_le.trans hq_le
  -- Uniform bound `B_dyad D1 ≤ (1/144) * L^(1999/1000)` for any `D1` with `D' ≤ D1 ≤ 2 * D'`
  have hsingle : ∀ D1 : ℕ, (1 / 4 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) ≤ (D1 : ℝ) →
      (D1 : ℝ) ≤ 2 * (L : ℝ) ^ (885 / 1000 : ℝ) →
      B_dyad D1 ≤ (1 / 144 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) := by
    intro D1 hD1lo hD1hi
    dsimp only [B_dyad]
    have hD1_pos : (0 : ℝ) < (D1 : ℝ) := lt_of_lt_of_le (by positivity) hD1lo
    have hLf_le : (L_f : ℝ) ≤ 4 * (L : ℝ) := by dsimp only [L_f]; push_cast; linarith
    have hLf_lo : 2 * (L : ℝ) ≤ (L_f : ℝ) := by dsimp only [L_f]; push_cast; linarith
    have hD1_le_L : (D1 : ℝ) ≤ 2 * (L : ℝ) := by
      have : (L : ℝ) ^ (885 / 1000 : ℝ) ≤ (L : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (885 / 1000 : ℝ) ≤ 1)
      linarith
    have hLf12 : (L_f : ℝ) + 12 * (D1 : ℝ) ≤ 28 * (L : ℝ) := by linarith
    have hD0p6 : (D₀_p : ℝ) ^ 6 / (4 * (L_f : ℝ)) ≤ (L_f : ℝ) := by
      have h6 : (D₀_p : ℝ) ^ 6 ≤ (L : ℝ) ^ (6 / 10 : ℝ) := by
        calc (D₀_p : ℝ) ^ 6 ≤ ((L : ℝ) ^ (1 / 10 : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD0p.2.2 6
          _ = (L : ℝ) ^ (6 / 10 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
      have h6_le : (L : ℝ) ^ (6 / 10 : ℝ) ≤ (L : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (6 / 10 : ℝ) ≤ 1)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hK_le : ((L : ℝ) * (2 * (D1 : ℝ))) ^ (1 / 1000 : ℝ) ≤ (L : ℝ) ^ (3 / 1000 : ℝ) := by
      have hprod : (L : ℝ) * (2 * (D1 : ℝ)) ≤ (L : ℝ) ^ (3 : ℝ) := by
        have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 4 ≤ L)
        have h1 : (L : ℝ) * (2 * (D1 : ℝ)) ≤ 4 * (L : ℝ) ^ 2 := by nlinarith
        have h2 : 4 * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := by nlinarith
        simpa [show (L : ℝ) ^ (3 : ℝ) = (L : ℝ) ^ 3 by norm_cast] using h1.trans h2
      calc ((L : ℝ) * (2 * (D1 : ℝ))) ^ (1 / 1000 : ℝ)
          ≤ ((L : ℝ) ^ (3 : ℝ)) ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hprod (by norm_num)
        _ = (L : ℝ) ^ (3 / 1000 : ℝ) := by rw [← Real.rpow_mul hLpos.le]; congr 1; norm_num
    -- Term 1: `8 * T_τ * (2 / D₀_p) * (L_f + 12 D1)^2`
    have hT1_bd : 8 * (T_τ : ℝ) * ((2 / (D₀_p : ℝ)) * ((L_f : ℝ) + 12 * (D1 : ℝ)) ^ 2) ≤
        (1 / 576 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) := by
      have hD0p_pos : (0 : ℝ) < (D₀_p : ℝ) := lt_of_lt_of_le (by positivity) hD0p.2.1
      have hinv : 2 / (D₀_p : ℝ) ≤ 4 / (L : ℝ) ^ (1 / 10 : ℝ) := by
        rw [div_le_div_iff₀ hD0p_pos (Real.rpow_pos_of_pos hLpos _)]; linarith [hD0p.2.1]
      have hsq : ((L_f : ℝ) + 12 * (D1 : ℝ)) ^ 2 ≤ 784 * (L : ℝ) ^ (2 : ℝ) := by
        rw [show (L : ℝ) ^ (2 : ℝ) = (L : ℝ) ^ 2 by norm_cast]
        exact (pow_le_pow_left₀ (by positivity) hLf12 2).trans_eq (by ring)
      calc 8 * (T_τ : ℝ) * ((2 / (D₀_p : ℝ)) * ((L_f : ℝ) + 12 * (D1 : ℝ)) ^ 2)
          ≤ 8 * (L : ℝ) ^ (1 / 1000 : ℝ) * ((4 / (L : ℝ) ^ (1 / 10 : ℝ)) * (784 * (L : ℝ) ^ (2 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hThi (by norm_num))
              (mul_le_mul hinv hsq (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = 25088 * ((L : ℝ) ^ (1 / 1000 : ℝ) * (L : ℝ) ^ (2 : ℝ) / (L : ℝ) ^ (1 / 10 : ℝ)) := by ring
        _ = 25088 * (L : ℝ) ^ (1901 / 1000 : ℝ) := by rw [nat_rpow_mul hL1', nat_rpow_div hL1']; congr 2; norm_num
        _ ≤ ((1 / 576 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ)) * (L : ℝ) ^ (1901 / 1000 : ℝ) := by
            have : (25088 : ℝ) ≤ (1 / 576 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) := by linarith
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 576 : ℝ) * (L : ℝ) ^ (1911 / 1000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
        _ ≤ (1 / 576 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
    -- Term 2: `8 * T_τ * 48 * D1 * (L_f + 12 D1)`
    have hT2_bd : 8 * (T_τ : ℝ) * (48 * (D1 : ℝ) * ((L_f : ℝ) + 12 * (D1 : ℝ))) ≤
        (1 / 576 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) := by
      calc 8 * (T_τ : ℝ) * (48 * (D1 : ℝ) * ((L_f : ℝ) + 12 * (D1 : ℝ)))
          ≤ 8 * (L : ℝ) ^ (1 / 1000 : ℝ) * (48 * (2 * (L : ℝ) ^ (885 / 1000 : ℝ)) * (28 * (L : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hThi (by norm_num))
              (mul_le_mul (mul_le_mul_of_nonneg_left hD1hi (by norm_num)) hLf12 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = 21504 * ((L : ℝ) ^ (1 / 1000 : ℝ) * (L : ℝ) ^ (885 / 1000 : ℝ) * (L : ℝ) ^ (1 : ℝ)) := by simp; ring
        _ = 21504 * (L : ℝ) ^ (1886 / 1000 : ℝ) := by rw [nat_rpow_mul hL1', nat_rpow_mul hL1']; congr 2; norm_num
        _ ≤ ((1 / 576 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ)) * (L : ℝ) ^ (1886 / 1000 : ℝ) := by
            have : (21504 : ℝ) ≤ (1 / 576 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) := by linarith
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 576 : ℝ) * (L : ℝ) ^ (1896 / 1000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
        _ ≤ (1 / 576 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
    -- Term 3: `4 * (L_f + D₀_p^6 / (4 L_f)) * (T_τ / D1) * M_qls`
    have hT3_bd : 4 * ((L_f : ℝ) + (D₀_p : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D1 : ℝ)) *
          ((D₀_p : ℝ) + 4 * C_hb * ((L : ℝ) * (2 * (D1 : ℝ))) ^ (1 / 1000 : ℝ) *
            (4 * (D₀_p : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ)))) ≤
        (1 / 288 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) := by
      have hM_nn : 0 ≤ (D₀_p : ℝ) + 4 * C_hb * ((L : ℝ) * (2 * (D1 : ℝ))) ^ (1 / 1000 : ℝ) *
          (4 * (D₀_p : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ))) := by
        refine add_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_hb.le) (Real.rpow_nonneg (by positivity) _)) ?_)
        exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
      have hpref : 4 * ((L_f : ℝ) + (D₀_p : ℝ) ^ 6 / (4 * (L_f : ℝ))) ≤ 32 * (L : ℝ) := by linarith
      have hstep : 4 * ((L_f : ℝ) + (D₀_p : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D1 : ℝ)) *
            ((D₀_p : ℝ) + 4 * C_hb * ((L : ℝ) * (2 * (D1 : ℝ))) ^ (1 / 1000 : ℝ) *
              (4 * (D₀_p : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ)))) ≤
          32 * (L : ℝ) * ((L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ)) *
            ((D₀_p : ℝ) + 4 * C_hb * (L : ℝ) ^ (3 / 1000 : ℝ) *
              (4 * (D₀_p : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ)))) := by
        have hTD : (T_τ : ℝ) / (D1 : ℝ) ≤ (L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ) :=
          div_le_div_of_nonneg_right hThi hD1_pos.le
        have hM_le : (D₀_p : ℝ) + 4 * C_hb * ((L : ℝ) * (2 * (D1 : ℝ))) ^ (1 / 1000 : ℝ) *
              (4 * (D₀_p : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ))) ≤
            (D₀_p : ℝ) + 4 * C_hb * (L : ℝ) ^ (3 / 1000 : ℝ) *
              (4 * (D₀_p : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ))) := by
          gcongr
        exact mul_le_mul (mul_le_mul hpref hTD (by positivity) (by positivity)) hM_le hM_nn (by positivity)
      have hinvD1 : 1 / (D1 : ℝ) ≤ 4 / (L : ℝ) ^ (865 / 1000 : ℝ) := by
        rw [div_le_div_iff₀ hD1_pos (Real.rpow_pos_of_pos hLpos _)]; linarith
      have h3a : 32 * (L : ℝ) * ((L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ)) * (D₀_p : ℝ) ≤
          (1 / 864 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) := by
        calc 32 * (L : ℝ) * ((L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ)) * (D₀_p : ℝ)
            = 32 * (L : ℝ) * (L : ℝ) ^ (1 / 1000 : ℝ) * (1 / (D1 : ℝ)) * (D₀_p : ℝ) := by ring
          _ ≤ 32 * (L : ℝ) * (L : ℝ) ^ (1 / 1000 : ℝ) * (4 / (L : ℝ) ^ (865 / 1000 : ℝ)) * (L : ℝ) ^ (1 / 10 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinvD1 (by positivity)) hD0p.2.2 (Nat.cast_nonneg _) (by positivity)
          _ = 128 * ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (1 / 1000 : ℝ) * (L : ℝ) ^ (1 / 10 : ℝ) / (L : ℝ) ^ (865 / 1000 : ℝ)) := by simp; ring
          _ = 128 * (L : ℝ) ^ (236 / 1000 : ℝ) := by
              rw [nat_rpow_mul hL1', nat_rpow_mul hL1', nat_rpow_div hL1']; congr 2; norm_num
          _ ≤ ((1 / 864 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ)) * (L : ℝ) ^ (236 / 1000 : ℝ) := by
              have : (128 : ℝ) ≤ (1 / 864 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) := by linarith
              exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hLpos.le _)
          _ = (1 / 864 : ℝ) * (L : ℝ) ^ (246 / 1000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
          _ ≤ (1 / 864 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
      have h3b : 32 * (L : ℝ) * ((L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ)) *
            (4 * C_hb * (L : ℝ) ^ (3 / 1000 : ℝ) * (4 * (D₀_p : ℝ) * (L : ℝ))) ≤
          (1 / 864 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) := by
        calc 32 * (L : ℝ) * ((L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ)) *
                (4 * C_hb * (L : ℝ) ^ (3 / 1000 : ℝ) * (4 * (D₀_p : ℝ) * (L : ℝ)))
            = 512 * C_hb * ((L : ℝ) * (L : ℝ) ^ (1 / 1000 : ℝ) * (L : ℝ) ^ (3 / 1000 : ℝ) * (L : ℝ)) *
                (1 / (D1 : ℝ)) * (D₀_p : ℝ) := by ring
          _ ≤ 512 * C_hb * ((L : ℝ) * (L : ℝ) ^ (1 / 1000 : ℝ) * (L : ℝ) ^ (3 / 1000 : ℝ) * (L : ℝ)) *
                (4 / (L : ℝ) ^ (865 / 1000 : ℝ)) * (L : ℝ) ^ (1 / 10 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinvD1 (by positivity)) hD0p.2.2 (Nat.cast_nonneg _) (by positivity)
          _ = 2048 * C_hb * ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (1 / 1000 : ℝ) * (L : ℝ) ^ (3 / 1000 : ℝ) *
                (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (1 / 10 : ℝ) / (L : ℝ) ^ (865 / 1000 : ℝ)) := by simp; ring
          _ = 2048 * C_hb * (L : ℝ) ^ (1239 / 1000 : ℝ) := by
              rw [nat_rpow_mul hL1', nat_rpow_mul hL1', nat_rpow_mul hL1', nat_rpow_mul hL1', nat_rpow_div hL1']
              congr 2; norm_num
          _ ≤ ((1 / 864 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ)) * (L : ℝ) ^ (1239 / 1000 : ℝ) := by
              have : 2048 * C_hb ≤ (1 / 864 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) := by nlinarith
              exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hLpos.le _)
          _ = (1 / 864 : ℝ) * (L : ℝ) ^ (1249 / 1000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
          _ ≤ (1 / 864 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
      have h3c : 32 * (L : ℝ) * ((L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ)) *
            (4 * C_hb * (L : ℝ) ^ (3 / 1000 : ℝ) * (((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ)))) ≤
          (1 / 864 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) := by
        have hcancel : 32 * (L : ℝ) * ((L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ)) *
              (4 * C_hb * (L : ℝ) ^ (3 / 1000 : ℝ) * (((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ)))) =
            256 * C_hb * ((Nat.log 2 L + 1 : ℕ) : ℝ) *
              ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (1 / 1000 : ℝ) * (L : ℝ) ^ (3 / 1000 : ℝ) * Real.sqrt (L : ℝ)) := by
          rw [Real.rpow_one]; field_simp [hD1_pos.ne']; ring
        rw [hcancel]
        have hlogL_bd := nat_log2_add_one_le_two_log hL1'
        have hlog_c : 512 * C_hb * (Real.log (L : ℝ) + 1) ≤ (1 / 864 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) := by
          have h1 : Real.log (L : ℝ) + 1 ≤ (Real.log (L : ℝ) + 2) ^ 2 := by nlinarith only [hlogL_ge1]
          have h2 : 512 * C_hb * (Real.log (L : ℝ) + 1) ≤ 512 * C_hb * (Real.log (L : ℝ) + 2) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hC_hb.le)
          have h3 : 512 * C_hb ≤ (1 / 864 : ℝ) * (10 ^ 9 * (C_hb + 1)) := by linarith only [hC_hb]
          have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (Real.log (L : ℝ) + 2))
          linarith only [h2, h4, hL2_ge]
        have hsqrtL : Real.sqrt (L : ℝ) = (L : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        calc 256 * C_hb * ((Nat.log 2 L + 1 : ℕ) : ℝ) *
                ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (1 / 1000 : ℝ) * (L : ℝ) ^ (3 / 1000 : ℝ) * Real.sqrt (L : ℝ))
            ≤ 256 * C_hb * (2 * Real.log (L : ℝ) + 2) *
                ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (1 / 1000 : ℝ) * (L : ℝ) ^ (3 / 1000 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [hsqrtL]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogL_bd (by positivity)) (by positivity)
          _ = (512 * C_hb * (Real.log (L : ℝ) + 1)) * (L : ℝ) ^ (1504 / 1000 : ℝ) := by
              rw [nat_rpow_mul hL1', nat_rpow_mul hL1', nat_rpow_mul hL1']
              have : (1 : ℝ) + 1 / 1000 + 3 / 1000 + 1 / 2 = 1504 / 1000 := by norm_num
              rw [this]; ring
          _ ≤ ((1 / 864 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ)) * (L : ℝ) ^ (1504 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right hlog_c (Real.rpow_nonneg hLpos.le _)
          _ = (1 / 864 : ℝ) * (L : ℝ) ^ (1514 / 1000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1']; congr 2; norm_num
          _ ≤ (1 / 864 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
      have hsplit : 32 * (L : ℝ) * ((L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ)) *
            ((D₀_p : ℝ) + 4 * C_hb * (L : ℝ) ^ (3 / 1000 : ℝ) *
              (4 * (D₀_p : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ)))) =
          32 * (L : ℝ) * ((L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ)) * (D₀_p : ℝ) +
          32 * (L : ℝ) * ((L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ)) *
            (4 * C_hb * (L : ℝ) ^ (3 / 1000 : ℝ) * (4 * (D₀_p : ℝ) * (L : ℝ))) +
          32 * (L : ℝ) * ((L : ℝ) ^ (1 / 1000 : ℝ) / (D1 : ℝ)) *
            (4 * C_hb * (L : ℝ) ^ (3 / 1000 : ℝ) * (((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ)))) := by
        ring
      linarith
    have h12 : 8 * (T_τ : ℝ) * ((2 / (D₀_p : ℝ)) * ((L_f : ℝ) + 12 * (D1 : ℝ)) ^ 2 +
        48 * (D1 : ℝ) * ((L_f : ℝ) + 12 * (D1 : ℝ))) ≤ (1 / 288 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) := by
      rw [mul_add]; linarith
    linarith
  have hB1 := hsingle D' hD'_lo (by linarith)
  have hB2 := hsingle (2 * D') (by push_cast; linarith) (by push_cast; linarith)
  have hrhs : (L : ℝ) ^ 4 / (L : ℝ) ^ (1 / 1000 : ℝ) = (L : ℝ) ^ (1999 / 1000 : ℝ) * (L : ℝ) ^ 2 := by
    rw [show (L : ℝ) ^ 4 = (L : ℝ) ^ (4 : ℝ) by norm_cast,
        show (L : ℝ) ^ 2 = (L : ℝ) ^ (2 : ℝ) by norm_cast,
        nat_rpow_div hL1', nat_rpow_mul hL1']
    congr 1; norm_num
  rw [hrhs]
  have hsum : B_dyad D' + B_dyad (2 * D') ≤ (1 / 72 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ) := by linarith
  calc (B_dyad D' + B_dyad (2 * D')) * (9 * (L : ℝ) ^ 2)
      ≤ ((1 / 72 : ℝ) * (L : ℝ) ^ (1999 / 1000 : ℝ)) * (9 * (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (1 / 8 : ℝ) * ((L : ℝ) ^ (1999 / 1000 : ℝ) * (L : ℝ) ^ 2) := by ring

/-! ### Main Seam L² Theorem -/

set_option maxHeartbeats 2400000 in
/-- **Seam Range L² Bound for the 2D Jacobi Line Operator (FI 1998)**:
for all sufficiently large `L`, `L^(99/100) ≤ D ≤ L^(101/100)`, `1 ≤ T_τ ≤ L^(1/1000)`,
and `|α(a, b)| ≤ 1`,
`∑_{d ∈ oddSqfDyadicDiv D T_τ} ∑_{t < d} ‖∑_{(a,b) ∈ boxPrimOdd L, d ∣ b - t a} α(a,b) (a/d)‖² ≤ L^4 / L^(1/1000)`. -/
theorem primal_jacobi_line_l2_seam_FI :
    ∃ L₀ : ℕ, ∀ {L D T_τ : ℕ}, L₀ ≤ L →
      (L : ℝ) ^ (99 / 100 : ℝ) ≤ (D : ℝ) → (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) →
      1 ≤ T_τ → (T_τ : ℝ) ≤ (L : ℝ) ^ (1 / 1000 : ℝ) →
      ∀ α : ℤ × ℤ → ℂ, (∀ z, ‖α z‖ ≤ 1) →
        (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ boxPrimOdd L,
              if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
          (L : ℝ) ^ 4 / (L : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨C_hb, hC_hb, hPrimal⟩ :=
    primal_jacobi_line_l2_heath_brown_FI (ε := (1 / 1000 : ℝ)) (by norm_num)
  obtain ⟨L_bm, hL_bm⟩ := seam_Bmax_helper hC_hb
  obtain ⟨L_bd, hL_bd⟩ := seam_Bdyad_helper hC_hb
  obtain ⟨L_c1, hL_c1⟩ := exists_threshold_const_le_rpow (C := 16) (b := (1 / 150 : ℝ)) (by norm_num)
  obtain ⟨L_l4, hL_l4⟩ := exists_threshold_log_pow_le_rpow (C := 10 ^ 12) (k := 4)
    (δ := (1 / 10000 : ℝ)) (by norm_num)
  obtain ⟨L_l1024, hL_l1024⟩ := exists_threshold_log_pow_le_rpow (C := 2 * 10 ^ 8 * (3 : ℝ) ^ 1024) (k := 1024)
    (δ := (1 / 10000 : ℝ)) (by norm_num)
  obtain ⟨L_exp, hL_exp⟩ := exists_threshold_exp_neg_sq_log_le (a := (1 / 2500 : ℝ)) (by norm_num)
  refine ⟨max (max (max L_bm L_bd) (max L_c1 L_l4)) (max (max L_l1024 L_exp) 100), ?_⟩
  intro L D T_τ hL hDlo hDhi hT1 hThi α hα
  have hL_bm' : L_bm ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL
  have hL_bd' : L_bd ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL
  have hL_c1' : L_c1 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hL
  have hL_l4' : L_l4 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hL
  have hL_l1024' : L_l1024 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hL
  have hL_exp' : L_exp ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hL
  have hL100 : 100 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL1 : 1 ≤ L := by omega
  have hL2 : 2 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hL2r : (L : ℝ) ^ (2 : ℝ) = (L : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hL4r : (L : ℝ) ^ (4 : ℝ) = (L : ℝ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hL6r : (L : ℝ) ^ (6 : ℝ) = (L : ℝ) ^ 6 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlogL_ge1 : 1 ≤ Real.log (L : ℝ) := by
    have h3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 3 ≤ L)
    have : Real.exp 1 ≤ (L : ℝ) := le_trans Real.exp_one_lt_d9.le (by linarith)
    exact (Real.le_log_iff_exp_le hLpos).mpr this
  have hL_150 : 16 ≤ (L : ℝ) ^ (1 / 150 : ℝ) := hL_c1 L hL_c1'
  have hL_l4_bd : 10 ^ 12 * (Real.log (L : ℝ) + 1) ^ 4 ≤ (L : ℝ) ^ (1 / 10000 : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 4) (by norm_num)).trans (hL_l4 L hL_l4')
  have hC12 : (10 ^ 12 : ℝ) ≤ (L : ℝ) ^ (1 / 10000 : ℝ) := by
    have : (1 : ℝ) ≤ (Real.log (L : ℝ) + 1) ^ 4 := by
      have : (1 : ℝ) ≤ Real.log (L : ℝ) + 1 := by linarith
      exact one_le_pow₀ this
    nlinarith
  have hL_l1024_bd : 2 * 10 ^ 8 * (3 : ℝ) ^ 1024 * (Real.log (L : ℝ) + 1) ^ 1024 ≤ (L : ℝ) ^ (1 / 10000 : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 1024) (by positivity)).trans
      (hL_l1024 L hL_l1024')
  have hL_exp_bd : Real.exp (-(1 / 2500 : ℝ) * (Real.log (L : ℝ)) ^ 2) ≤ (L : ℝ) ^ (-(4 : ℝ)) := by
    have h1 := hL_exp L hL_exp'
    have hneg : -(1 / 2500 : ℝ) * (Real.log (L : ℝ)) ^ 2 = -((1 / 2500 : ℝ) * (Real.log (L : ℝ)) ^ 2) := by ring
    rw [hneg]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num))
  -- Choose auxiliary prime `p` via Bertrand's postulate: `L^(1/8) < p ≤ 2 * L^(1/8)`
  set n_p : ℕ := ⌊(L : ℝ) ^ (1 / 8 : ℝ)⌋₊
  have hnp := floor_rpow_bounds (L := L) (a := (1 / 8 : ℝ))
    (by linarith [Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 150 : ℝ) ≤ 1 / 8)])
  obtain ⟨p, hp, hnp_lt, hp_le_2np⟩ := Nat.exists_prime_lt_and_le_two_mul n_p (by omega)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hplo : (L : ℝ) ^ (1 / 8 : ℝ) < (p : ℝ) := by
    have h1 : (L : ℝ) ^ (1 / 8 : ℝ) < (n_p : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (n_p : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hnp_lt
    linarith
  have hphi : (p : ℝ) ≤ 2 * (L : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : (p : ℝ) ≤ 2 * (n_p : ℝ) := by exact_mod_cast hp_le_2np
    linarith [hnp.2.2]
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans (Real.rpow_pos_of_pos hLpos _) hplo
  -- Concrete parameters
  set B₁ : ℕ := ⌊(L : ℝ) ^ (1 / 150 : ℝ)⌋₊
  set B_u : ℕ := ⌊(L : ℝ) ^ (1 / 30 : ℝ)⌋₊
  set R_small : ℕ := ⌊(L : ℝ) ^ (35 / 100 : ℝ)⌋₊
  set D₀ : ℕ := ⌊(L : ℝ) ^ (14 / 100 : ℝ)⌋₊
  set D₀_p : ℕ := ⌊(L : ℝ) ^ (1 / 10 : ℝ)⌋₊
  set W : ℝ := (L : ℝ) ^ (1 / 50 : ℝ)
  set Δ_cut : ℕ := Nat.ceil ((B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W * (R_small : ℝ))
  set R_hi : ℕ := Nat.ceil (2 * (L : ℝ) ^ 2 * W / ((p : ℝ) ^ 2 * (D : ℝ)))
  set M : ℕ := 4 * B₁ * L / p + 2
  set J : ℕ := Nat.log 2 (9 * (2 * M + 1) * M ^ 2) + 1
  set T_ξ : ℝ := 4 * Real.sqrt (Real.log (L : ℝ))
  set N : ℕ := 6 * (Nat.log 2 L + 1)
  set B_max : ℝ := (L : ℝ) ^ (168 / 100 : ℝ)
  have hB1 := floor_rpow_bounds (L := L) (a := (1 / 150 : ℝ)) (by linarith)
  have hBu := floor_rpow_bounds (L := L) (a := (1 / 30 : ℝ))
    (by linarith [Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 150 : ℝ) ≤ 1 / 30)])
  have hRs := floor_rpow_bounds (L := L) (a := (35 / 100 : ℝ))
    (by linarith [Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 150 : ℝ) ≤ 35 / 100)])
  have hD0 := floor_rpow_bounds (L := L) (a := (14 / 100 : ℝ))
    (by linarith [Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 150 : ℝ) ≤ 14 / 100)])
  have hD0p := floor_rpow_bounds (L := L) (a := (1 / 10 : ℝ))
    (by linarith [Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 150 : ℝ) ≤ 1 / 10)])
  -- Check all integer/real hypotheses of `seam_master_parametric_bound`
  have hp2L : p ^ 2 ≤ L := by
    have hR : ((p ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast
      calc (p : ℝ) ^ 2 ≤ (2 * (L : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ hp_pos.le hphi 2
        _ = 4 * ((L : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
        _ = 4 * (L : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 2; norm_num
        _ ≤ (L : ℝ) ^ (1 / 10000 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (L : ℝ) ^ (2501 / 10000 : ℝ) := by rw [nat_rpow_mul hL1]; congr 1; norm_num
        _ ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
        _ = (L : ℝ) := Real.rpow_one _
    exact_mod_cast hR
  have hD_ge_p : p ≤ D := by
    have hR : (p : ℝ) ≤ (D : ℝ) := by
      calc (p : ℝ) ≤ 2 * (L : ℝ) ^ (1 / 8 : ℝ) := hphi
        _ ≤ (L : ℝ) ^ (1 / 10000 : ℝ) * (L : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (L : ℝ) ^ (1251 / 10000 : ℝ) := by rw [nat_rpow_mul hL1]; congr 1; norm_num
        _ ≤ (L : ℝ) ^ (99 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
        _ ≤ (D : ℝ) := hDlo
    exact_mod_cast hR
  have hD2L : 2 * D ≤ 2 * L ^ 2 := by
    have hR : (D : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) := by
      calc (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) := hDhi
        _ ≤ (L : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
        _ = ((L ^ 2 : ℕ) : ℝ) := by norm_cast
    have : D ≤ L ^ 2 := by exact_mod_cast hR
    omega
  have hKp : 2 * B₁ ≤ p := by
    have hR : ((2 * B₁ : ℕ) : ℝ) ≤ (p : ℝ) := by
      push_cast
      calc 2 * (B₁ : ℝ) ≤ 2 * (L : ℝ) ^ (1 / 150 : ℝ) := mul_le_mul_of_nonneg_left hB1.2.2 zero_le_two
        _ ≤ (L : ℝ) ^ (1 / 10000 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (L : ℝ) ^ (203 / 30000 : ℝ) := by rw [nat_rpow_mul hL1]; congr 1; norm_num
        _ ≤ (L : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
        _ ≤ (p : ℝ) := hplo.le
    exact_mod_cast hR
  have hKL : 3 * B₁ * p ≤ L := by
    have hR : ((3 * B₁ * p : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast
      calc 3 * (B₁ : ℝ) * (p : ℝ)
          ≤ 3 * (L : ℝ) ^ (1 / 150 : ℝ) * (2 * (L : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hB1.2.2 (by norm_num)) hphi hp_pos.le (by positivity)
        _ = 6 * (L : ℝ) ^ (79 / 600 : ℝ) := by rw [show 3 * (L : ℝ) ^ (1 / 150 : ℝ) * (2 * (L : ℝ) ^ (1 / 8 : ℝ)) =
            6 * ((L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) ^ (1 / 8 : ℝ)) by ring, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (L : ℝ) ^ (1 / 10000 : ℝ) * (L : ℝ) ^ (79 / 600 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (L : ℝ) ^ (3953 / 30000 : ℝ) := by rw [nat_rpow_mul hL1]; congr 1; norm_num
        _ ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
        _ = (L : ℝ) := Real.rpow_one _
    exact_mod_cast hR
  have hW : 1 ≤ W := Real.one_le_rpow hL1R (by norm_num)
  have hΔ_cond : (B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W * (R_small : ℝ) ≤ (Δ_cut : ℝ) := Nat.le_ceil _
  have hΔ_le_rpow : (Δ_cut : ℝ) ≤ 5 * (L : ℝ) ^ (491 / 300 : ℝ) := by
    have hW_nn : 0 ≤ W := by linarith only [hW]
    have hprod : (B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W * (R_small : ℝ) ≤ 4 * (L : ℝ) ^ (491 / 300 : ℝ) := by
      have hp2_le : (p : ℝ) ^ 2 ≤ 4 * (L : ℝ) ^ (1 / 4 : ℝ) := by
        calc (p : ℝ) ^ 2 ≤ (2 * (L : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ hp_pos.le hphi 2
          _ = 4 * ((L : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
          _ = 4 * (L : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 2; norm_num
      have h1 : (B₁ : ℝ) * (p : ℝ) ^ 2 ≤ (L : ℝ) ^ (1 / 150 : ℝ) * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul hB1.2.2 hp2_le (sq_nonneg _) (Real.rpow_nonneg hLpos.le _)
      have h2 : (B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) ≤
          (L : ℝ) ^ (1 / 150 : ℝ) * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (101 / 100 : ℝ) :=
        mul_le_mul h1 hDhi (Nat.cast_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hLpos.le _) (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)))
      have h3 : (B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W ≤
          (L : ℝ) ^ (1 / 150 : ℝ) * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (101 / 100 : ℝ) * (L : ℝ) ^ (1 / 50 : ℝ) :=
        mul_le_mul_of_nonneg_right h2 hW_nn
      calc (B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W * (R_small : ℝ)
          ≤ (L : ℝ) ^ (1 / 150 : ℝ) * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (101 / 100 : ℝ) *
              (L : ℝ) ^ (1 / 50 : ℝ) * (L : ℝ) ^ (35 / 100 : ℝ) :=
            mul_le_mul h3 hRs.2.2 (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hLpos.le _)
                (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))) (Real.rpow_nonneg hLpos.le _))
                (Real.rpow_nonneg hLpos.le _))
        _ = 4 * ((L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (101 / 100 : ℝ) *
              (L : ℝ) ^ (1 / 50 : ℝ) * (L : ℝ) ^ (35 / 100 : ℝ)) := by ring
        _ = 4 * (L : ℝ) ^ (491 / 300 : ℝ) := by
            rw [nat_rpow_mul hL1, nat_rpow_mul hL1, nat_rpow_mul hL1, nat_rpow_mul hL1]; congr 2; norm_num
    have hceil : (Δ_cut : ℝ) < (B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W * (R_small : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (Nat.cast_nonneg _)) hW_nn) (Nat.cast_nonneg _))
    have hge1 : (1 : ℝ) ≤ (L : ℝ) ^ (491 / 300 : ℝ) := Real.one_le_rpow hL1R (by norm_num)
    linarith only [hprod, hceil, hge1]
  have hΔ_ge : p ^ 2 ≤ B₁ * Δ_cut := by
    have h1 : ((p ^ 2 : ℕ) : ℝ) ≤ (Δ_cut : ℝ) := by
      have hB1' : (1 : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ B₁)
      have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
      have hRs' : (1 : ℝ) ≤ (R_small : ℝ) := by exact_mod_cast (by omega : 1 ≤ R_small)
      have hm1 : (p : ℝ) ^ 2 ≤ (B₁ : ℝ) * (p : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hB1'
      have hm2 : (B₁ : ℝ) * (p : ℝ) ^ 2 ≤ (B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) :=
        le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hD'
      have hm3 : (B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) ≤ (B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)) hW
      have hm4 : (B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W ≤ (B₁ : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W * (R_small : ℝ) :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (Nat.cast_nonneg _)) (by linarith only [hW])) hRs'
      push_cast; linarith only [hm1, hm2, hm3, hm4, hΔ_cond]
    have h1N : p ^ 2 ≤ Δ_cut := by exact_mod_cast h1
    exact h1N.trans (Nat.le_mul_of_pos_left Δ_cut (by omega : 0 < B₁))
  have hΔ_le : B₁ * Δ_cut ≤ 2 * L ^ 2 := by
    have hR : ((B₁ * Δ_cut : ℕ) : ℝ) ≤ 2 * ((L ^ 2 : ℕ) : ℝ) := by
      push_cast
      calc (B₁ : ℝ) * (Δ_cut : ℝ)
          ≤ (L : ℝ) ^ (1 / 150 : ℝ) * (5 * (L : ℝ) ^ (491 / 300 : ℝ)) :=
            mul_le_mul hB1.2.2 hΔ_le_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hLpos.le _)
        _ = 5 * (L : ℝ) ^ (493 / 300 : ℝ) := by
            rw [show (L : ℝ) ^ (1 / 150 : ℝ) * (5 * (L : ℝ) ^ (491 / 300 : ℝ)) =
              5 * ((L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) ^ (491 / 300 : ℝ)) by ring, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (L : ℝ) ^ (1 / 10000 : ℝ) * (L : ℝ) ^ (493 / 300 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (L : ℝ) ^ (49303 / 30000 : ℝ) := by rw [nat_rpow_mul hL1]; congr 1; norm_num
        _ ≤ (L : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
        _ ≤ 2 * (L : ℝ) ^ 2 := by rw [hL2r]; linarith only [sq_nonneg (L : ℝ)]
    exact_mod_cast hR
  have hRhi_cond : 2 * (L : ℝ) ^ 2 * W ≤ (p : ℝ) ^ 2 * (D : ℝ) * (R_hi : ℝ) := by
    have hden_pos : (0 : ℝ) < (p : ℝ) ^ 2 * (D : ℝ) :=
      mul_pos (pow_pos hp_pos 2) (lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hDlo)
    rw [mul_comm ((p : ℝ) ^ 2 * (D : ℝ)), ← div_le_iff₀ hden_pos]
    exact Nat.le_ceil _
  have hD₀_le : (D₀ + 1) * (B₁ * B₁ ^ 4 * B_u) ≤ R_small := by
    have hR : (((D₀ + 1) * (B₁ * B₁ ^ 4 * B_u) : ℕ) : ℝ) ≤ (R_small : ℝ) := by
      push_cast
      have hD0_le : (D₀ : ℝ) ≤ (L : ℝ) ^ (14 / 100 : ℝ) := hD0.2.2
      have hD0p1 : (D₀ : ℝ) + 1 ≤ 2 * (L : ℝ) ^ (14 / 100 : ℝ) := by
        have h1 := Real.one_le_rpow hL1R (by norm_num : (0 : ℝ) ≤ 14 / 100)
        linarith only [hD0_le, h1]
      have hB15 : (B₁ : ℝ) * (B₁ : ℝ) ^ 4 ≤ (L : ℝ) ^ (1 / 30 : ℝ) := by
        calc (B₁ : ℝ) * (B₁ : ℝ) ^ 4 = (B₁ : ℝ) ^ 5 := by ring
          _ ≤ ((L : ℝ) ^ (1 / 150 : ℝ)) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB1.2.2 5
          _ = (L : ℝ) ^ (1 / 30 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
      have hnn1 : 0 ≤ (B₁ : ℝ) * (B₁ : ℝ) ^ 4 * (B_u : ℝ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4)) (Nat.cast_nonneg _)
      calc ((D₀ : ℝ) + 1) * ((B₁ : ℝ) * (B₁ : ℝ) ^ 4 * (B_u : ℝ))
          ≤ (2 * (L : ℝ) ^ (14 / 100 : ℝ)) * ((L : ℝ) ^ (1 / 30 : ℝ) * (L : ℝ) ^ (1 / 30 : ℝ)) :=
            mul_le_mul hD0p1 (mul_le_mul hB15 hBu.2.2 (Nat.cast_nonneg _) (Real.rpow_nonneg hLpos.le _))
              hnn1 (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
        _ = 2 * ((L : ℝ) ^ (14 / 100 : ℝ) * (L : ℝ) ^ (1 / 30 : ℝ) * (L : ℝ) ^ (1 / 30 : ℝ)) := by ring
        _ = 2 * (L : ℝ) ^ (62 / 300 : ℝ) := by rw [nat_rpow_mul hL1, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (62 / 300 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 2 : ℝ) * (L : ℝ) ^ (6203 / 30000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 2 : ℝ) * (L : ℝ) ^ (35 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
        _ ≤ (R_small : ℝ) := hRs.2.1
    exact_mod_cast hR
  have hD₀p_le : D₀_p ≤ 2 * (D / p) := by
    have hR : (D₀_p : ℝ) ≤ (D / p : ℕ) := by
      have hdiv_ge : (D : ℝ) / (p : ℝ) - 1 < ((D / p : ℕ) : ℝ) := by
        have hlt : D < (D / p + 1) * p := by
          have h1 := Nat.div_add_mod D p; have h2 := Nat.mod_lt D hp.pos
          rw [add_mul, one_mul, mul_comm (D / p) p]; omega
        have hltR : (D : ℝ) < (((D / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos]; exact hltR
      have hq_ge : (1 / 2 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        calc (1 / 2 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) * (p : ℝ)
            ≤ (1 / 2 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) * (2 * (L : ℝ) ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left hphi (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
          _ = (L : ℝ) ^ (99 / 100 : ℝ) := by
              rw [show (1 / 2 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) * (2 * (L : ℝ) ^ (1 / 8 : ℝ)) =
                (L : ℝ) ^ (865 / 1000 : ℝ) * (L : ℝ) ^ (1 / 8 : ℝ) by ring, nat_rpow_mul hL1]; congr 1; norm_num
          _ ≤ (D : ℝ) := hDlo
      have h10_le : (L : ℝ) ^ (1 / 10 : ℝ) + 1 ≤ (1 / 2 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) := by
        have h1 : (L : ℝ) ^ (1 / 10 : ℝ) ≤ (1 / 4 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) := by
          calc (L : ℝ) ^ (1 / 10 : ℝ)
              ≤ ((1 / 4 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (1 / 10 : ℝ) := by
                have : (1 : ℝ) ≤ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ) := by linarith only [hC12, hL_l4_bd]
                exact le_mul_of_one_le_left (Real.rpow_nonneg hLpos.le _) this
            _ = (1 / 4 : ℝ) * (L : ℝ) ^ (1001 / 10000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
            _ ≤ (1 / 4 : ℝ) * (L : ℝ) ^ (865 / 1000 : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
        have h2 : (4 : ℝ) ≤ (L : ℝ) ^ (865 / 1000 : ℝ) := by
          have hle := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 10000 : ℝ) ≤ 865 / 1000)
          linarith only [hle, hC12, hL_l4_bd]
        linarith only [h1, h2]
      have hD0p_leR : (D₀_p : ℝ) ≤ (L : ℝ) ^ (1 / 10 : ℝ) := hD0p.2.2
      linarith only [hdiv_ge, hq_ge, h10_le, hD0p_leR]
    have hN : D₀_p ≤ D / p := by exact_mod_cast hR
    omega
  have hJ : 9 * (2 * M + 1) * M ^ 2 < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) _
  have hTξ : 1 ≤ T_ξ := by
    dsimp only [T_ξ]
    have h1 : (1 : ℝ) ≤ Real.sqrt (Real.log (L : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by linarith only [hlogL_ge1])]; linarith only [hlogL_ge1]
    linarith only [h1]
  have hBmax_nn : 0 ≤ B_max := Real.rpow_nonneg hLpos.le _
  have hBmax := hL_bm hL_bm' hDlo hDhi hplo hphi
  -- `Tgt = L^4 / L^(1/1000) = L^(3999/1000)`
  set Tgt : ℝ := (L : ℝ) ^ 4 / (L : ℝ) ^ (1 / 1000 : ℝ)
  have hTgt_eq : Tgt = (L : ℝ) ^ (3999 / 1000 : ℝ) := by
    dsimp only [Tgt]
    rw [← hL4r, nat_rpow_div hL1]
    congr 1; norm_num
  have hlog2L2_le : Real.log (2 * (L : ℝ) ^ 2) + 1 ≤ 3 * (Real.log (L : ℝ) + 1) := by
    have h1 := log_two_sq_add_one_le hL2; linarith only [h1]
  have hlog2L2_nn : 0 ≤ Real.log (2 * (L : ℝ) ^ 2) + 1 := by
    have h1 : (1 : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith only [hL1R]
    linarith only [Real.log_nonneg h1]
  have hlog_sq_le : (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 ≤ 9 * (Real.log (L : ℝ) + 1) ^ 4 := by
    have h1 : (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 ≤ (3 * (Real.log (L : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ hlog2L2_nn hlog2L2_le 2
    have h2 : (Real.log (L : ℝ) + 1) ^ 2 ≤ (Real.log (L : ℝ) + 1) ^ 4 := by
      have hge1 : (1 : ℝ) ≤ (Real.log (L : ℝ) + 1) ^ 2 := by nlinarith only [hlogL_ge1]
      nlinarith only [hge1]
    nlinarith only [h1, h2]
  have hlog_4_le : (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 ≤ 81 * (Real.log (L : ℝ) + 1) ^ 4 := by
    calc (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4
        ≤ (3 * (Real.log (L : ℝ) + 1)) ^ 4 := pow_le_pow_left₀ hlog2L2_nn hlog2L2_le 4
      _ = 81 * (Real.log (L : ℝ) + 1) ^ 4 := by ring
  have hexpW : Real.exp (-(Real.log W ^ 2)) ≤ (L : ℝ) ^ (-(4 : ℝ)) := by
    have heq : -(Real.log W ^ 2) = -(1 / 2500 : ℝ) * (Real.log (L : ℝ)) ^ 2 := by
      dsimp only [W]; rw [Real.log_rpow hLpos]; ring
    rw [heq]; exact hL_exp_bd
  have hp2_le_4 : ((p ^ 2 : ℕ) : ℝ) ≤ 4 * (L : ℝ) ^ (1 / 4 : ℝ) := by
    push_cast
    calc (p : ℝ) ^ 2 ≤ (2 * (L : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ hp_pos.le hphi 2
      _ = 4 * ((L : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
      _ = 4 * (L : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 2; norm_num
  have hp2_ge_14 : (L : ℝ) ^ (1 / 4 : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by
    push_cast
    calc (L : ℝ) ^ (1 / 4 : ℝ) = ((L : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
      _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hplo.le 2
  -- Bound each of the 8 summands of `hmaster` by `(1/8) * Tgt`!
  -- Piece 1: `p ∣ d`
  have hT1 : (let D' := D / p; let L_f := 2 * L + 2;
      let B_dyad := fun (D1 : ℕ) =>
        let K : ℝ := ((L : ℝ) * (2 * (D1 : ℝ))) ^ (1 / 1000 : ℝ)
        let M_qls : ℝ := (D₀_p : ℝ) +
          4 * C_hb * K * (4 * (D₀_p : ℝ) * (L : ℝ) +
            ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ)))
        8 * (T_τ : ℝ) * ((2 / (D₀_p : ℝ)) * ((L_f : ℝ) + 12 * (D1 : ℝ)) ^ 2 +
            48 * (D1 : ℝ) * ((L_f : ℝ) + 12 * (D1 : ℝ))) +
        4 * ((L_f : ℝ) + (D₀_p : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D1 : ℝ)) * M_qls
      (B_dyad D' + B_dyad (2 * D')) * (9 * (L : ℝ) ^ 2)) ≤ (1 / 8 : ℝ) * Tgt :=
    hL_bd hL_bd' hDlo hDhi hT1 hThi hplo hphi
  -- Piece 2: `p ∣ a`
  have hT2 : 2 * (48 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ) +
        132 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ)) ≤ (1 / 8 : ℝ) * Tgt := by
    rw [hTgt_eq]
    have h2a : 96 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ) ≤ (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) := by
      rw [div_le_iff₀ hp_pos]
      calc 96 * (D : ℝ) * (L : ℝ) ^ 2
          ≤ 96 * (L : ℝ) ^ (101 / 100 : ℝ) * (L : ℝ) ^ (2 : ℝ) := by
            rw [hL2r]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDhi (by norm_num)) (sq_nonneg _)
        _ = 96 * (L : ℝ) ^ (301 / 100 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ ((1 / 16 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (301 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 16 : ℝ) * (L : ℝ) ^ (30101 / 10000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 16 : ℝ) * (L : ℝ) ^ (4124 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
        _ = (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) * (L : ℝ) ^ (1 / 8 : ℝ) := by
            rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hplo.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
    have h2b : 264 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ) ≤
        (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) := by
      have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [div_le_iff₀ hp_pos]
      calc 264 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2
          ≤ 264 * 2 * (L : ℝ) ^ 4 * (9 * (Real.log (L : ℝ) + 1) ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (by norm_num)) (pow_nonneg hLpos.le 4))
              hlog_sq_le (sq_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hLpos.le 4))
        _ = (4752 * (Real.log (L : ℝ) + 1) ^ 4) * (L : ℝ) ^ (4 : ℝ) := by rw [hL4r]; ring
        _ ≤ ((1 / 16 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 16 : ℝ) * (L : ℝ) ^ (40001 / 10000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 16 : ℝ) * (L : ℝ) ^ (4124 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
        _ = (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) * (L : ℝ) ^ (1 / 8 : ℝ) := by
            rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hplo.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
    rw [mul_add,
        show 2 * (48 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ)) = 96 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ) by ring,
        show 2 * (132 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ)) =
          264 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ) by ring]
    linarith only [h2a, h2b]
  -- Piece 3: bad `t₀`
  have hT3 : 3600 * (D : ℝ) * (p : ℝ) ^ 2 * (L : ℝ) ^ 2 / (B₁ : ℝ) ^ 2 +
        27000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (B₁ : ℝ) ≤ (1 / 8 : ℝ) * Tgt := by
    rw [hTgt_eq]
    have hB1_pos : (0 : ℝ) < (B₁ : ℝ) := by exact_mod_cast (by omega : 0 < B₁)
    have h3a : 3600 * (D : ℝ) * (p : ℝ) ^ 2 * (L : ℝ) ^ 2 / (B₁ : ℝ) ^ 2 ≤
        (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) := by
      have hB1sq : (1 : ℝ) ≤ (B₁ : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ B₁)
        exact one_le_pow₀ h1
      calc 3600 * (D : ℝ) * (p : ℝ) ^ 2 * (L : ℝ) ^ 2 / (B₁ : ℝ) ^ 2
          ≤ 3600 * (D : ℝ) * (p : ℝ) ^ 2 * (L : ℝ) ^ 2 / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
              zero_lt_one hB1sq
        _ = 3600 * (D : ℝ) * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 := by push_cast; ring
        _ ≤ 3600 * (L : ℝ) ^ (101 / 100 : ℝ) * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (2 : ℝ) := by
            rw [hL2r]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hDhi (by norm_num))
              hp2_le_4 (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))) (sq_nonneg _)
        _ = 14400 * (L : ℝ) ^ (326 / 100 : ℝ) := by
            rw [show 3600 * (L : ℝ) ^ (101 / 100 : ℝ) * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (2 : ℝ) =
              14400 * ((L : ℝ) ^ (101 / 100 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (2 : ℝ)) by ring,
              nat_rpow_mul hL1, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ ((1 / 16 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (326 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 16 : ℝ) * (L : ℝ) ^ (32601 / 10000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
    have h3b : 27000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (B₁ : ℝ) ≤
        (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) := by
      rw [div_le_iff₀ hB1_pos]
      calc 27000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2
          ≤ 27000 * (L : ℝ) ^ 4 * (9 * (Real.log (L : ℝ) + 1) ^ 4) :=
            mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
        _ = (243000 * (Real.log (L : ℝ) + 1) ^ 4) * (L : ℝ) ^ (4 : ℝ) := by rw [hL4r]; ring
        _ ≤ ((1 / 32 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 32 : ℝ) * (L : ℝ) ^ (40001 / 10000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 32 : ℝ) * (L : ℝ) ^ (12017 / 3000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
        _ = (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) * ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) := by
            rw [show (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) * ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) =
              (1 / 32 : ℝ) * ((L : ℝ) ^ (3999 / 1000 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) by ring,
              nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) * (B₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hB1.2.1 (by positivity)
    linarith
  -- Piece 4: diagonal
  have hT4 : 1152 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
        ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) ≤ (1 / 8 : ℝ) * Tgt := by
    rw [hTgt_eq]
    have h4in : (D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)) ≤ 3 * (L : ℝ) ^ (103 / 100 : ℝ) := by
      have hDW : (D : ℝ) * W ≤ (L : ℝ) ^ (103 / 100 : ℝ) := by
        dsimp only [W]
        calc (D : ℝ) * (L : ℝ) ^ (1 / 50 : ℝ)
            ≤ (L : ℝ) ^ (101 / 100 : ℝ) * (L : ℝ) ^ (1 / 50 : ℝ) :=
              mul_le_mul_of_nonneg_right hDhi (Real.rpow_nonneg hLpos.le _)
          _ = (L : ℝ) ^ (103 / 100 : ℝ) := by rw [nat_rpow_mul hL1]; congr 1; norm_num
      have h2exp : 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)) ≤ 2 * (L : ℝ) ^ (103 / 100 : ℝ) := by
        have he1 : Real.exp (-(Real.log W ^ 2)) ≤ (L : ℝ) ^ (-(4 : ℝ)) := hexpW
        calc 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))
            ≤ 2 * (L : ℝ) ^ (2 : ℝ) * (L : ℝ) ^ (-(4 : ℝ)) := by
              rw [hL2r]
              exact mul_le_mul_of_nonneg_left he1 (mul_nonneg zero_le_two (sq_nonneg _))
          _ = 2 * (L : ℝ) ^ (-(2 : ℝ)) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
          _ ≤ 2 * (L : ℝ) ^ (103 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) zero_le_two
      linarith
    calc 1152 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)))
        ≤ 1152 * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (2 : ℝ) * (3 * (L : ℝ) ^ (103 / 100 : ℝ)) := by
          rw [hL2r]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2_le_4 (by norm_num)) (sq_nonneg _))
            h4in (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hW])) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.exp_nonneg _)))
            (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))) (sq_nonneg _))
      _ = 13824 * (L : ℝ) ^ (328 / 100 : ℝ) := by
          rw [show 1152 * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (2 : ℝ) * (3 * (L : ℝ) ^ (103 / 100 : ℝ)) =
            13824 * ((L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (2 : ℝ) * (L : ℝ) ^ (103 / 100 : ℝ)) by ring,
            nat_rpow_mul hL1, nat_rpow_mul hL1]; congr 2; norm_num
      _ ≤ ((1 / 8 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (328 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
      _ = (1 / 8 : ℝ) * (L : ℝ) ^ (32801 / 10000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
      _ ≤ (1 / 8 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
  -- Helper bound on `E_bad_pairs ≤ (L : ℝ) ^ (4 - 1 / 310)`
  set E_bad_pairs : ℝ :=
    2400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B₁ : ℝ) +
    4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 / (B₁ : ℝ) +
    720 * (L : ℝ) ^ 2 * ((B₁ : ℝ) * (Δ_cut : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 +
    4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B₁ : ℝ) +
    4000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B₁ : ℝ) +
    2000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (p : ℝ)
  have hEbad_le : E_bad_pairs ≤ (L : ℝ) ^ (1239 / 310 : ℝ) := by
    have hsqrtB1_lo : (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 300 : ℝ) ≤ Real.sqrt (B₁ : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hB1.2.1
      rw [Real.sqrt_mul (by norm_num), nat_sqrt_rpow hL1] at h1
      have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hmul : (1 / 2 : ℝ) * (L : ℝ) ^ ((1 / 150 : ℝ) / 2) ≤ Real.sqrt (1 / 2 : ℝ) * (L : ℝ) ^ ((1 / 150 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hLpos.le _)
      have heq : (1 / 150 : ℝ) / 2 = 1 / 300 := by norm_num
      rw [heq] at h1 hmul; linarith
    have hsqrtB1_pos : 0 < Real.sqrt (B₁ : ℝ) := lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hLpos _)) hsqrtB1_lo
    have hsqrtB1_le_p : Real.sqrt (B₁ : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : B₁ ≤ p))
    have hsum_sqrt : (2400 + 4400 + 4000 + 2000) * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B₁ : ℝ) ≤
        (1 / 3 : ℝ) * (L : ℝ) ^ (1239 / 310 : ℝ) := by
      rw [div_le_iff₀ hsqrtB1_pos]
      calc (2400 + 4400 + 4000 + 2000) * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2
          ≤ 12800 * (L : ℝ) ^ 4 * (9 * (Real.log (L : ℝ) + 1) ^ 4) := by
            norm_num; exact mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
        _ = (115200 * (Real.log (L : ℝ) + 1) ^ 4) * (L : ℝ) ^ (4 : ℝ) := by rw [hL4r]; ring
        _ ≤ ((1 / 6 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 6 : ℝ) * (L : ℝ) ^ (40001 / 10000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (37201 / 9300 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
        _ = (1 / 3 : ℝ) * (L : ℝ) ^ (1239 / 310 : ℝ) * ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / 300 : ℝ)) := by
            rw [show (1 / 3 : ℝ) * (L : ℝ) ^ (1239 / 310 : ℝ) * ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / 300 : ℝ)) =
              (1 / 6 : ℝ) * ((L : ℝ) ^ (1239 / 310 : ℝ) * (L : ℝ) ^ (1 / 300 : ℝ)) by ring,
              nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 3 : ℝ) * (L : ℝ) ^ (1239 / 310 : ℝ) * Real.sqrt (B₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrtB1_lo (by positivity)
    have hp_term : 2000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (p : ℝ) ≤
        2000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B₁ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsqrtB1_pos hsqrtB1_le_p
    have hTbad_term : 4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 / (B₁ : ℝ) ≤
        (1 / 3 : ℝ) * (L : ℝ) ^ (1239 / 310 : ℝ) := by
      have hB1_pos : (0 : ℝ) < (B₁ : ℝ) := lt_of_lt_of_le (by positivity) hB1.2.1
      rw [div_le_iff₀ hB1_pos]
      calc 4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4
          ≤ 4400 * (L : ℝ) ^ 4 * (81 * (Real.log (L : ℝ) + 1) ^ 4) :=
            mul_le_mul_of_nonneg_left hlog_4_le (by positivity)
        _ = (356400 * (Real.log (L : ℝ) + 1) ^ 4) * (L : ℝ) ^ (4 : ℝ) := by rw [hL4r]; ring
        _ ≤ ((1 / 6 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 6 : ℝ) * (L : ℝ) ^ (40001 / 10000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (37232 / 9300 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
        _ = (1 / 3 : ℝ) * (L : ℝ) ^ (1239 / 310 : ℝ) * ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) := by
            rw [show (1 / 3 : ℝ) * (L : ℝ) ^ (1239 / 310 : ℝ) * ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) =
              (1 / 6 : ℝ) * ((L : ℝ) ^ (1239 / 310 : ℝ) * (L : ℝ) ^ (1 / 150 : ℝ)) by ring,
              nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 3 : ℝ) * (L : ℝ) ^ (1239 / 310 : ℝ) * (B₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hB1.2.1 (by positivity)
    have hΔ_term : 720 * (L : ℝ) ^ 2 * ((B₁ : ℝ) * (Δ_cut : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 ≤
        (1 / 3 : ℝ) * (L : ℝ) ^ (1239 / 310 : ℝ) := by
      have hBΔ : (B₁ : ℝ) * (Δ_cut : ℝ) ≤ 5 * (L : ℝ) ^ (493 / 300 : ℝ) := by
        calc (B₁ : ℝ) * (Δ_cut : ℝ)
            ≤ (L : ℝ) ^ (1 / 150 : ℝ) * (5 * (L : ℝ) ^ (491 / 300 : ℝ)) :=
              mul_le_mul hB1.2.2 hΔ_le_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hLpos.le _)
          _ = 5 * (L : ℝ) ^ (493 / 300 : ℝ) := by
              rw [show (L : ℝ) ^ (1 / 150 : ℝ) * (5 * (L : ℝ) ^ (491 / 300 : ℝ)) =
                5 * ((L : ℝ) ^ (1 / 150 : ℝ) * (L : ℝ) ^ (491 / 300 : ℝ)) by ring, nat_rpow_mul hL1]; congr 2; norm_num
      calc 720 * (L : ℝ) ^ 2 * ((B₁ : ℝ) * (Δ_cut : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2
          ≤ 720 * (L : ℝ) ^ 2 * (5 * (L : ℝ) ^ (493 / 300 : ℝ)) * (9 * (Real.log (L : ℝ) + 1) ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hBΔ (by positivity)) hlog_sq_le (sq_nonneg _) (by positivity)
        _ = (32400 * (Real.log (L : ℝ) + 1) ^ 4) * ((L : ℝ) ^ (2 : ℝ) * (L : ℝ) ^ (493 / 300 : ℝ)) := by
            rw [hL2r]; ring
        _ = (32400 * (Real.log (L : ℝ) + 1) ^ 4) * (L : ℝ) ^ (1093 / 300 : ℝ) := by
            rw [nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ ((1 / 3 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (1093 / 300 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 3 : ℝ) * (L : ℝ) ^ (109303 / 30000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 3 : ℝ) * (L : ℝ) ^ (1239 / 310 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
    dsimp only [E_bad_pairs]
    have hcomb : 2400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B₁ : ℝ) +
        4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B₁ : ℝ) +
        4000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B₁ : ℝ) +
        2000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B₁ : ℝ) =
        (2400 + 4400 + 4000 + 2000) * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B₁ : ℝ) := by ring
    linarith
  -- Piece 5: `32 * E_bad_pairs ≤ (1/8) * Tgt`
  have hT5 : 32 * E_bad_pairs ≤ (1 / 8 : ℝ) * Tgt := by
    rw [hTgt_eq]
    calc 32 * E_bad_pairs ≤ 32 * (L : ℝ) ^ (1239 / 310 : ℝ) := mul_le_mul_of_nonneg_left hEbad_le (by norm_num)
      _ ≤ ((1 / 8 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (1239 / 310 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
      _ = (1 / 8 : ℝ) * (L : ℝ) ^ (1239031 / 310000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
      _ ≤ (1 / 8 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
  -- Piece 6: `10368 * p^2 * L^6 * exp(-log^2 W) ≤ (1/8) * Tgt`
  have hT6 : 10368 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 6 * Real.exp (-(Real.log W ^ 2)) ≤ (1 / 8 : ℝ) * Tgt := by
    rw [hTgt_eq]
    calc 10368 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 6 * Real.exp (-(Real.log W ^ 2))
        ≤ 10368 * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (6 : ℝ) * (L : ℝ) ^ (-(4 : ℝ)) := by
          rw [hL6r]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2_le_4 (by norm_num))
            (pow_nonneg hLpos.le 6)) hexpW (Real.exp_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))) (pow_nonneg hLpos.le 6))
      _ = 41472 * (L : ℝ) ^ (9 / 4 : ℝ) := by
          rw [show 10368 * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (6 : ℝ) * (L : ℝ) ^ (-(4 : ℝ)) =
            41472 * ((L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (6 : ℝ) * (L : ℝ) ^ (-(4 : ℝ))) by ring,
            nat_rpow_mul hL1, nat_rpow_mul hL1]; congr 2; norm_num
      _ ≤ ((1 / 8 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (9 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
      _ = (1 / 8 : ℝ) * (L : ℝ) ^ (22501 / 10000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
      _ ≤ (1 / 8 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
  -- Piece 7: Cauchy-Schwarz `32 * √(...) * √E_10 ≤ (1/8) * Tgt`
  have hT7 : 32 * Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) *
        Real.sqrt (28343520 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 1024) ≤ (1 / 8 : ℝ) * Tgt := by
    set E_10 : ℝ := 28343520 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 1024
    rw [hTgt_eq]
    have h240 : 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ (1239 / 310 : ℝ) := by
      calc 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2
          ≤ 240 * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (2 : ℝ) := by
            rw [hL2r]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2_le_4 (by norm_num)) (sq_nonneg _)
        _ = 960 * (L : ℝ) ^ (9 / 4 : ℝ) := by
            rw [show 240 * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (2 : ℝ) =
              960 * ((L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (2 : ℝ)) by ring, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (L : ℝ) ^ (1 / 10000 : ℝ) * (L : ℝ) ^ (9 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (L : ℝ) ^ (22501 / 10000 : ℝ) := by rw [nat_rpow_mul hL1]; congr 1; norm_num
        _ ≤ (L : ℝ) ^ (1239 / 310 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
    have h3200 : 3200 * (L : ℝ) ^ 4 / (B_u : ℝ) ≤ (L : ℝ) ^ (1239 / 310 : ℝ) := by
      have hBu_pos : (0 : ℝ) < (B_u : ℝ) := lt_of_lt_of_le (by positivity) hBu.2.1
      rw [div_le_iff₀ hBu_pos]
      calc 3200 * (L : ℝ) ^ 4 = 3200 * (L : ℝ) ^ (4 : ℝ) := by rw [hL4r]
        _ ≤ ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 2 : ℝ) * (L : ℝ) ^ (40001 / 10000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 2 : ℝ) * (L : ℝ) ^ (3748 / 930 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
        _ = (L : ℝ) ^ (1239 / 310 : ℝ) * ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / 30 : ℝ)) := by
            rw [show (L : ℝ) ^ (1239 / 310 : ℝ) * ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / 30 : ℝ)) =
              (1 / 2 : ℝ) * ((L : ℝ) ^ (1239 / 310 : ℝ) * (L : ℝ) ^ (1 / 30 : ℝ)) by ring,
              nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (L : ℝ) ^ (1239 / 310 : ℝ) * (B_u : ℝ) := mul_le_mul_of_nonneg_left hBu.2.1 (Real.rpow_nonneg hLpos.le _)
    have hE10_le : E_10 ≤ (L : ℝ) ^ (40001 / 10000 : ℝ) := by
      dsimp only [E_10]
      have h1024 : (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 1024 ≤ (3 : ℝ) ^ 1024 * (Real.log (L : ℝ) + 1) ^ 1024 := by
        calc (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 1024
            ≤ (3 * (Real.log (L : ℝ) + 1)) ^ 1024 := pow_le_pow_left₀ hlog2L2_nn hlog2L2_le 1024
          _ = (3 : ℝ) ^ 1024 * (Real.log (L : ℝ) + 1) ^ 1024 := mul_pow _ _ _
      have h14_le : (28343520 : ℝ) ≤ 2 * 10 ^ 8 := by norm_num
      have hnn : 0 ≤ (3 : ℝ) ^ 1024 * (Real.log (L : ℝ) + 1) ^ 1024 :=
        mul_nonneg (pow_nonneg (by norm_num) 1024) (pow_nonneg (by linarith only [hlogL_ge1]) 1024)
      have hconst_le : 28343520 * ((3 : ℝ) ^ 1024 * (Real.log (L : ℝ) + 1) ^ 1024) ≤ (L : ℝ) ^ (1 / 10000 : ℝ) := by
        calc 28343520 * ((3 : ℝ) ^ 1024 * (Real.log (L : ℝ) + 1) ^ 1024)
            ≤ (2 * 10 ^ 8) * ((3 : ℝ) ^ 1024 * (Real.log (L : ℝ) + 1) ^ 1024) :=
              mul_le_mul_of_nonneg_right h14_le hnn
          _ = 2 * 10 ^ 8 * (3 : ℝ) ^ 1024 * (Real.log (L : ℝ) + 1) ^ 1024 := by rw [← mul_assoc]
          _ ≤ (L : ℝ) ^ (1 / 10000 : ℝ) := hL_l1024_bd
      calc 28343520 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 1024
          ≤ 28343520 * (L : ℝ) ^ 4 * ((3 : ℝ) ^ 1024 * (Real.log (L : ℝ) + 1) ^ 1024) :=
            mul_le_mul_of_nonneg_left h1024 (mul_nonneg (by norm_num) (pow_nonneg hLpos.le 4))
        _ = (28343520 * ((3 : ℝ) ^ 1024 * (Real.log (L : ℝ) + 1) ^ 1024)) * (L : ℝ) ^ (4 : ℝ) := by
            rw [hL4r, mul_right_comm]
        _ ≤ (L : ℝ) ^ (1 / 10000 : ℝ) * (L : ℝ) ^ (4 : ℝ) :=
            mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hLpos.le _)
        _ = (L : ℝ) ^ (40001 / 10000 : ℝ) := by rw [nat_rpow_mul hL1]; congr 1; norm_num
    have hsq1 : Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) ≤
        2 * (L : ℝ) ^ (1239 / 620 : ℝ) := by
      have hsum3 : E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ) ≤
          4 * (L : ℝ) ^ (1239 / 310 : ℝ) := by
        linarith only [hEbad_le, h240, h3200, Real.rpow_nonneg hLpos.le (1239 / 310 : ℝ)]
      calc Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ))
          ≤ Real.sqrt (4 * (L : ℝ) ^ (1239 / 310 : ℝ)) := Real.sqrt_le_sqrt hsum3
        _ = Real.sqrt 4 * Real.sqrt ((L : ℝ) ^ (1239 / 310 : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * (L : ℝ) ^ (1239 / 620 : ℝ) := by
            rw [show Real.sqrt 4 = 2 by norm_num, nat_sqrt_rpow hL1]; congr 2; norm_num
    have hsq2 : Real.sqrt E_10 ≤ (L : ℝ) ^ (40001 / 20000 : ℝ) := by
      calc Real.sqrt E_10 ≤ Real.sqrt ((L : ℝ) ^ (40001 / 10000 : ℝ)) := Real.sqrt_le_sqrt hE10_le
        _ = (L : ℝ) ^ (40001 / 20000 : ℝ) := by rw [nat_sqrt_rpow hL1]; congr 1; norm_num
    calc 32 * Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) *
            Real.sqrt E_10
        ≤ 32 * (2 * (L : ℝ) ^ (1239 / 620 : ℝ)) * (L : ℝ) ^ (40001 / 20000 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq1 (by norm_num)) hsq2 (Real.sqrt_nonneg _)
            (mul_nonneg (by norm_num) (mul_nonneg zero_le_two (Real.rpow_nonneg hLpos.le _)))
      _ = 64 * (L : ℝ) ^ (2479031 / 620000 : ℝ) := by
          rw [show 32 * (2 * (L : ℝ) ^ (1239 / 620 : ℝ)) * (L : ℝ) ^ (40001 / 20000 : ℝ) =
            64 * ((L : ℝ) ^ (1239 / 620 : ℝ) * (L : ℝ) ^ (40001 / 20000 : ℝ)) by ring,
            nat_rpow_mul hL1]; congr 2; norm_num
      _ ≤ ((1 / 8 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (2479031 / 620000 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
      _ = (1 / 8 : ℝ) * (L : ℝ) ^ (2479093 / 620000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
      _ ≤ (1 / 8 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
  -- Piece 8: QLS `B_max` + Fourier/Dyadic truncation term
  have hT8 : 128 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (B₁ : ℝ) ^ 4 * (B₁ : ℝ) ^ 4 * ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) *
        (Real.log (B_u : ℝ) + 2) *
        (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
         6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
           (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) ≤ (1 / 8 : ℝ) * Tgt := by
    rw [hTgt_eq]
    have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast (pow_pos hp.pos 2)
    have hRhi_le : (R_hi : ℝ) ≤ 3 * (L : ℝ) ^ (78 / 100 : ℝ) := by
      have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hDlo
      have hq_le : 2 * (L : ℝ) ^ 2 * W / ((p : ℝ) ^ 2 * (D : ℝ)) ≤ 2 * (L : ℝ) ^ (78 / 100 : ℝ) := by
        have hden_lo : (L : ℝ) ^ (124 / 100 : ℝ) ≤ (p : ℝ) ^ 2 * (D : ℝ) := by
          calc (L : ℝ) ^ (124 / 100 : ℝ)
              = (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (99 / 100 : ℝ) := by rw [nat_rpow_mul hL1]; congr 1; norm_num
            _ ≤ (p : ℝ) ^ 2 * (D : ℝ) := mul_le_mul (by exact_mod_cast hp2_ge_14) hDlo
                (Real.rpow_nonneg hLpos.le _) (sq_nonneg _)
        rw [div_le_iff₀ (mul_pos (pow_pos hp_pos 2) hD_pos)]
        dsimp only [W]
        calc 2 * (L : ℝ) ^ 2 * (L : ℝ) ^ (1 / 50 : ℝ)
            = 2 * ((L : ℝ) ^ (2 : ℝ) * (L : ℝ) ^ (1 / 50 : ℝ)) := by rw [hL2r]; ring
          _ = 2 * (L : ℝ) ^ (78 / 100 : ℝ) * (L : ℝ) ^ (124 / 100 : ℝ) := by
              rw [nat_rpow_mul hL1, mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
          _ ≤ 2 * (L : ℝ) ^ (78 / 100 : ℝ) * ((p : ℝ) ^ 2 * (D : ℝ)) :=
              mul_le_mul_of_nonneg_left hden_lo (by positivity)
      have hceil : (R_hi : ℝ) < 2 * (L : ℝ) ^ 2 * W / ((p : ℝ) ^ 2 * (D : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hge1 : (1 : ℝ) ≤ (L : ℝ) ^ (78 / 100 : ℝ) := Real.one_le_rpow hL1R (by norm_num)
      linarith
    have hRhi_pos : 1 ≤ R_hi := by
      have : (0 : ℝ) < 2 * (L : ℝ) ^ 2 * W / ((p : ℝ) ^ 2 * (D : ℝ)) := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hDlo
        positivity
      exact Nat.ceil_pos.mpr this
    have hlogB1 : ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (L : ℝ) + 1) := by
      have h1 := nat_log2_add_one_le_two_log (by omega : 1 ≤ B₁)
      have h2 : (B₁ : ℝ) ≤ (L : ℝ) := hB1.2.2.trans (by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 150 : ℝ) ≤ 1))
      have h3 : Real.log (B₁ : ℝ) ≤ Real.log (L : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < B₁)) h2
      linarith
    have hlogBu : Real.log (B_u : ℝ) + 2 ≤ 2 * (Real.log (L : ℝ) + 1) := by
      have h2 : (B_u : ℝ) ≤ (L : ℝ) := hBu.2.2.trans (by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 30 : ℝ) ≤ 1))
      have h3 : Real.log (B_u : ℝ) ≤ Real.log (L : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < B_u)) h2
      linarith
    have hlogRhi : ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) ≤ 4 * (Real.log (L : ℝ) + 1) := by
      have h1 := nat_log2_add_one_le_two_log hRhi_pos
      have h2 : (R_hi : ℝ) ≤ (L : ℝ) ^ (2 : ℝ) := by
        calc (R_hi : ℝ) ≤ 3 * (L : ℝ) ^ (78 / 100 : ℝ) := hRhi_le
          _ ≤ (L : ℝ) ^ (1 / 10000 : ℝ) * (L : ℝ) ^ (78 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
          _ = (L : ℝ) ^ (7801 / 10000 : ℝ) := by rw [nat_rpow_mul hL1]; congr 1; norm_num
          _ ≤ (L : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
      have h3 : Real.log (R_hi : ℝ) ≤ 2 * Real.log (L : ℝ) := by
        calc Real.log (R_hi : ℝ) ≤ Real.log ((L : ℝ) ^ (2 : ℝ)) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < R_hi)) h2
          _ = 2 * Real.log (L : ℝ) := Real.log_rpow hLpos 2
      linarith
    have hJ_le : (J : ℝ) ≤ 10 * (Real.log (L : ℝ) + 1) := by
      have hM_le_L : M ≤ 4 * L + 2 := by
        have h1 : B₁ ≤ p := by omega
        have h2 : 4 * B₁ * L / p ≤ 4 * L := by
          rw [Nat.div_le_iff_le_mul_add_pred hp.pos]
          have h3 : 4 * B₁ * L ≤ 4 * p * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 4 h1)
          have h4 : 4 * p * L = p * (4 * L) := by ring
          omega
        dsimp only [M]; omega
      have harg_pos : 1 ≤ 9 * (2 * M + 1) * M ^ 2 := by
        have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
        exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (pow_pos (by omega) 2)
      have h1 := nat_log2_add_one_le_two_log harg_pos
      have harg_le : ((9 * (2 * M + 1) * M ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ (4 : ℝ) := by
        have hMLR : (M : ℝ) ≤ 5 * (L : ℝ) := by
          have h1' : (M : ℝ) ≤ 4 * (L : ℝ) + 2 := by exact_mod_cast hM_le_L
          have h2' : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
          linarith only [h1', h2']
        have h2M1 : 2 * (M : ℝ) + 1 ≤ 11 * (L : ℝ) := by
          linarith only [hMLR, hL1R]
        have h9 : 9 * (2 * (M : ℝ) + 1) * (M : ℝ) ^ 2 ≤ 2475 * (L : ℝ) ^ 3 := by
          have hMsq : (M : ℝ) ^ 2 ≤ 25 * (L : ℝ) ^ 2 := by
            calc (M : ℝ) ^ 2 ≤ (5 * (L : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMLR 2
              _ = 25 * (L : ℝ) ^ 2 := by ring
          have h91 : 9 * (2 * (M : ℝ) + 1) ≤ 99 * (L : ℝ) := by linarith only [h2M1]
          calc 9 * (2 * (M : ℝ) + 1) * (M : ℝ) ^ 2
              ≤ (99 * (L : ℝ)) * (25 * (L : ℝ) ^ 2) :=
                mul_le_mul h91 hMsq (sq_nonneg _) (mul_nonneg (by norm_num) hLpos.le)
            _ = 2475 * (L : ℝ) ^ 3 := by ring
        have h2475 : (2475 : ℝ) ≤ (L : ℝ) := by
          have hle : (L : ℝ) ^ (1 / 10000 : ℝ) ≤ (L : ℝ) := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (1 / 10000 : ℝ) ≤ 1)
          linarith only [hle, hC12]
        have h34 : 2475 * (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 4 := by
          calc 2475 * (L : ℝ) ^ 3 ≤ (L : ℝ) * (L : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h2475 (pow_nonneg hLpos.le 3)
            _ = (L : ℝ) ^ 4 := by ring
        push_cast
        simpa [hL4r] using h9.trans h34
      have hlog_arg : Real.log ((9 * (2 * M + 1) * M ^ 2 : ℕ) : ℝ) ≤ 4 * Real.log (L : ℝ) := by
        calc Real.log ((9 * (2 * M + 1) * M ^ 2 : ℕ) : ℝ)
            ≤ Real.log ((L : ℝ) ^ (4 : ℝ)) := Real.log_le_log (by exact_mod_cast (by omega : 0 < 9 * (2 * M + 1) * M ^ 2)) harg_le
          _ = 4 * Real.log (L : ℝ) := Real.log_rpow hLpos 4
      dsimp only [J]; linarith only [h1, hlog_arg]
    have hB18 : (B₁ : ℝ) ^ 4 * (B₁ : ℝ) ^ 4 ≤ (L : ℝ) ^ (8 / 150 : ℝ) := by
      calc (B₁ : ℝ) ^ 4 * (B₁ : ℝ) ^ 4 = (B₁ : ℝ) ^ 8 := by ring
        _ ≤ ((L : ℝ) ^ (1 / 150 : ℝ)) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB1.2.2 8
        _ = (L : ℝ) ^ (8 / 150 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
    have hlogBu_nn : 0 ≤ Real.log (B_u : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (B_u : ℝ) := by exact_mod_cast (by omega : 1 ≤ B_u)
      linarith [Real.log_nonneg this]
    -- Part 8a: QLS `B_max` term
    have h8a : 128 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (B₁ : ℝ) ^ 4 * (B₁ : ℝ) ^ 4 * ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) *
          (Real.log (B_u : ℝ) + 2) *
          (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) ≤
        (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) := by
      have hcancel : 128 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (B₁ : ℝ) ^ 4 * (B₁ : ℝ) ^ 4 * ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) *
            (Real.log (B_u : ℝ) + 2) *
            (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) =
          6193152 * ((p ^ 2 : ℕ) : ℝ) * ((B₁ : ℝ) ^ 4 * (B₁ : ℝ) ^ 4) * (L : ℝ) ^ 2 * B_max *
            (((Nat.log 2 B₁ + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ)) := by
        field_simp [hp2_pos.ne']; ring
      rw [hcancel]
      have hlogs : ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) *
            ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) ≤ 160 * (Real.log (L : ℝ) + 1) ^ 4 := by
        have hL1p : 0 ≤ Real.log (L : ℝ) + 1 := by linarith only [hlogL_ge1]
        have h12 := mul_le_mul hlogB1 hlogBu hlogBu_nn (mul_nonneg zero_le_two hL1p)
        have h34 := mul_le_mul hlogRhi hJ_le (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hL1p)
        have h1234 := mul_le_mul h12 h34 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg zero_le_two hL1p) (mul_nonneg zero_le_two hL1p))
        calc ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ)
            = (((Nat.log 2 B₁ + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2)) * (((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ)) := by ring
          _ ≤ (2 * (Real.log (L : ℝ) + 1) * (2 * (Real.log (L : ℝ) + 1))) *
                (4 * (Real.log (L : ℝ) + 1) * (10 * (Real.log (L : ℝ) + 1))) := h1234
          _ = 160 * (Real.log (L : ℝ) + 1) ^ 4 := by ring
      dsimp only [B_max]
      calc 6193152 * ((p ^ 2 : ℕ) : ℝ) * ((B₁ : ℝ) ^ 4 * (B₁ : ℝ) ^ 4) * (L : ℝ) ^ 2 * (L : ℝ) ^ (168 / 100 : ℝ) *
              (((Nat.log 2 B₁ + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ))
          ≤ 6193152 * (4 * (L : ℝ) ^ (1 / 4 : ℝ)) * (L : ℝ) ^ (8 / 150 : ℝ) * (L : ℝ) ^ (2 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ) *
              (160 * (Real.log (L : ℝ) + 1) ^ 4) := by
            rw [hL2r]
            refine mul_le_mul ?_ hlogs
              (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogBu_nn) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)))
                (Real.rpow_nonneg hLpos.le _)) (sq_nonneg _)) (Real.rpow_nonneg hLpos.le _))
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (Real.rpow_nonneg hLpos.le _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hp2_le_4 (by norm_num)) hB18
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (pow_nonneg (Nat.cast_nonneg _) 4))
              (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)))
        _ = (3963617280 * (Real.log (L : ℝ) + 1) ^ 4) *
              ((L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (8 / 150 : ℝ) * (L : ℝ) ^ (2 : ℝ) * (L : ℝ) ^ (168 / 100 : ℝ)) := by ring
        _ = (3963617280 * (Real.log (L : ℝ) + 1) ^ 4) * (L : ℝ) ^ (1195 / 300 : ℝ) := by
            rw [nat_rpow_mul hL1, nat_rpow_mul hL1, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ ((1 / 16 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (1195 / 300 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 16 : ℝ) * (L : ℝ) ^ (119503 / 30000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
    -- Part 8b: Fourier + dyadic truncation tail
    have h8b : 128 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (B₁ : ℝ) ^ 4 * (B₁ : ℝ) ^ 4 * ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) *
          (Real.log (B_u : ℝ) + 2) *
          (6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
            (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) ≤
        (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) := by
      have hexpTξ : Real.exp (-(T_ξ ^ 2 / 4)) = (L : ℝ) ^ (-(4 : ℝ)) := by
        dsimp only [T_ξ]
        have hsq : (4 * Real.sqrt (Real.log (L : ℝ))) ^ 2 / 4 = 4 * Real.log (L : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
        rw [hsq, Real.rpow_def_of_pos hLpos]; congr 1; ring
      have hhalfN : (1 / 2 : ℝ) ^ N ≤ (L : ℝ) ^ (-(4 : ℝ)) := by
        have hlt : (L : ℝ) < (2 : ℝ) ^ (Nat.log 2 L + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) L
        have h1 : (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) ≤ (L : ℝ)⁻¹ := by
          rw [one_div, inv_pow, inv_le_inv₀ (by positivity) hLpos]; exact hlt.le
        have hN6 : (1 / 2 : ℝ) ^ N = ((1 / 2 : ℝ) ^ (Nat.log 2 L + 1)) ^ 6 := by
          dsimp only [N]; rw [mul_comm, pow_mul]
        rw [hN6]
        calc ((1 / 2 : ℝ) ^ (Nat.log 2 L + 1)) ^ 6
            ≤ ((L : ℝ)⁻¹) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
          _ = (L : ℝ) ^ (-(6 : ℝ)) := by
              rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hLpos.le]; norm_cast
          _ ≤ (L : ℝ) ^ (-(4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
      have htail : 4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N ≤ 28 * (L : ℝ) ^ (-(4 : ℝ)) := by
        rw [hexpTξ]; linarith
      have hcancel : 128 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (B₁ : ℝ) ^ 4 * (B₁ : ℝ) ^ 4 * ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) *
            (Real.log (B_u : ℝ) + 2) *
            (6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
              (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) =
          802816 * ((B₁ : ℝ) ^ 4 * (B₁ : ℝ) ^ 4) * (L : ℝ) ^ 4 * (R_hi : ℝ) *
            (((Nat.log 2 B₁ + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ)) *
            (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by
        field_simp [hp2_pos.ne']; ring
      rw [hcancel]
      have hlogs3 : ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) ≤
          16 * (Real.log (L : ℝ) + 1) ^ 4 := by
        have h12 := mul_le_mul hlogB1 hlogBu hlogBu_nn (mul_nonneg zero_le_two (by linarith only [hlogL_ge1]))
        have h123 := mul_le_mul h12 hlogRhi (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (by linarith only [hlogL_ge1])) (mul_nonneg zero_le_two (by linarith only [hlogL_ge1])))
        have h34 : (Real.log (L : ℝ) + 1) ^ 3 ≤ (Real.log (L : ℝ) + 1) ^ 4 := by
          have hge1 : (1 : ℝ) ≤ Real.log (L : ℝ) + 1 := by linarith only [hlogL_ge1]
          exact pow_le_pow_right₀ hge1 (by omega)
        calc ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ)
            ≤ 16 * (Real.log (L : ℝ) + 1) ^ 3 := by linarith only [h123]
          _ ≤ 16 * (Real.log (L : ℝ) + 1) ^ 4 := mul_le_mul_of_nonneg_left h34 (by norm_num)
      calc 802816 * ((B₁ : ℝ) ^ 4 * (B₁ : ℝ) ^ 4) * (L : ℝ) ^ 4 * (R_hi : ℝ) *
              (((Nat.log 2 B₁ + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ)) *
              (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)
          ≤ 802816 * (L : ℝ) ^ (8 / 150 : ℝ) * (L : ℝ) ^ (4 : ℝ) * (3 * (L : ℝ) ^ (78 / 100 : ℝ)) *
              (16 * (Real.log (L : ℝ) + 1) ^ 4) * (28 * (L : ℝ) ^ (-(4 : ℝ))) := by
            rw [hL4r]
            refine mul_le_mul ?_ htail
              (add_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)))
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
                (pow_nonneg hLpos.le 4)) (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)))
                (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hlogL_ge1]) 4)))
            refine mul_le_mul ?_ hlogs3
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogBu_nn) (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
                (pow_nonneg hLpos.le 4)) (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)))
            exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB18 (by norm_num))
              (pow_nonneg hLpos.le 4)) hRhi_le (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)) (pow_nonneg hLpos.le 4))
        _ = (1078984704 * (Real.log (L : ℝ) + 1) ^ 4) *
              ((L : ℝ) ^ (8 / 150 : ℝ) * (L : ℝ) ^ (4 : ℝ) * (L : ℝ) ^ (78 / 100 : ℝ) * (L : ℝ) ^ (-(4 : ℝ))) := by ring
        _ = (1078984704 * (Real.log (L : ℝ) + 1) ^ 4) * (L : ℝ) ^ (250 / 300 : ℝ) := by
            rw [nat_rpow_mul hL1, nat_rpow_mul hL1, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ ((1 / 16 : ℝ) * (L : ℝ) ^ (1 / 10000 : ℝ)) * (L : ℝ) ^ (250 / 300 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC12, hL_l4_bd]) (Real.rpow_nonneg hLpos.le _)
        _ = (1 / 16 : ℝ) * (L : ℝ) ^ (25003 / 30000 : ℝ) := by rw [mul_assoc, nat_rpow_mul hL1]; congr 2; norm_num
        _ ≤ (1 / 16 : ℝ) * (L : ℝ) ^ (3999 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)) (by norm_num)
    rw [mul_add]; linarith only [h8a, h8b]
  -- Apply `seam_master_parametric_bound` and sum all 8 pieces (`8 * (1/8) * Tgt = Tgt`)!
  have hmaster := seam_master_parametric_bound (T_τ := T_τ) (N := N) hC_hb (by norm_num : (0 : ℝ) < 1 / 1000)
    hPrimal hL1 hD_ge_p hD2L hp hp_odd hp2L hB1.1 hKp hKL
    (by omega : 1 ≤ B₁) (by omega : 1 ≤ B₁) (by omega : 1 ≤ B₁) (by omega : 1 ≤ B₁)
    (by omega : 1 ≤ R_small) (by omega : 1 ≤ B_u)
    hΔ_ge hΔ_le hW hΔ_cond hRhi_cond (le_rfl : 4 * B₁ * L / p + 2 ≤ M)
    (by omega : 1 ≤ D₀) hD₀_le (by omega : 1 ≤ D₀_p) hD₀p_le hJ hTξ hBmax_nn hBmax hα
  exact hmaster.trans (by
    have h8 : (1 / 8 : ℝ) * Tgt + (1 / 8 : ℝ) * Tgt + (1 / 8 : ℝ) * Tgt + (1 / 8 : ℝ) * Tgt +
        (1 / 8 : ℝ) * Tgt + (1 / 8 : ℝ) * Tgt + (1 / 8 : ℝ) * Tgt + (1 / 8 : ℝ) * Tgt = Tgt := by ring
    exact (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5) hT6) hT7) hT8).trans
      (le_of_eq h8))

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
