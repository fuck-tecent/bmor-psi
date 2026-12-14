import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.BuchstabSieveBase

/-!
# Fouvry–Iwaniec (1997): Pillar 2 — Final Buchstab Sieve Assembly (`primeSum_lower_bound`)

Combines:
1. `buchstab_admissible_identity` and `buchstab_ball_upper`,
2. `typeII_grh_buchstab_bound` (Pillar 3),
3. `siftedSum_z0_lower` (via `typeI_beyond_half`, Pillar 1),
4. `ballSifted_z0_upper` and `ballSifted_sqrt_lower`,
5. `thin_strip_upper` (via `typeI_beyond_half`, Pillar 1),
to prove `primeSum X ≥ (1 / 20) * X / log X` for all sufficiently large `X`.
-/

open scoped BigOperators Classical
open Filter Topology ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997

/-- Lower bound on `siftedSum X z0` at level `D_A = X^{56/100}` (`s_A ≥ 7`). -/
private lemma primeSum_siftedSum_z0_lower (X z0 : ℕ) (CA CB Cth Ctot : ℝ)
    (hCA : 1 ≤ CA) (hCB : 1 ≤ CB) (hCth : 1 ≤ Cth) (hCtot : 0 < Ctot)
    (hA_lo : ∀ (X z0 : ℕ) (D : ℝ),
      16 ≤ X → 5 ≤ z0 → (z0 : ℝ) ≤ D → D ≤ (X : ℝ) ^ (56 / 100 : ℝ) →
      let s := Real.log D / Real.log (z0 : ℝ)
      totalMass X * sieveProdA z0 *
          (1 - sievePsi s - CA * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) -
        CA * (X : ℝ) ^ (99 / 100 : ℝ) ≤ siftedSum X z0)
    (hX_100k : 100000 ≤ X) (hz0_5 : 5 ≤ z0) (hz0_eq : z0 = ⌊(X : ℝ) ^ (8 / 100 : ℝ)⌋₊)
    (hlogX_ge : (10000000 : ℝ) ≤ Real.log (X : ℝ))
    (hlog_z0 : (799 / 10000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z0 : ℝ))
    (htot_lo : (Real.pi / 8 - 1 / 10000) * (X : ℝ) ≤ totalMass X)
    (hVB_z0 : (Real.pi / 8) * sieveProdB z0 ≤ (126 / 10 : ℝ) / Real.log (X : ℝ))
    (he2a : (CA + CB + Cth + 1) * ((5 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10000)
    (he3 : (1000 : ℝ) * (CA + CB + Cth + Ctot + 1) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 100 : ℝ) ≤ 1 / 1000) :
    (Real.pi / 8) * (X : ℝ) * partialBias z0 * sieveProdB z0 -
      (3 / 100) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) ≤ siftedSum X z0 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hpb_ge_half : (1 / 2 : ℝ) ≤ partialBias z0 := (partialBias_bounds z0).1
  set DA : ℝ := (X : ℝ) ^ (56 / 100 : ℝ)
  have hz0_le_pow : (z0 : ℝ) ≤ (X : ℝ) ^ (8 / 100 : ℝ) := by rw [hz0_eq]; exact Nat.floor_le (by positivity)
  have hz0_DA : (z0 : ℝ) ≤ DA := hz0_le_pow.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hraw := hA_lo X z0 DA (by omega) hz0_5 hz0_DA le_rfl
  set sA : ℝ := Real.log DA / Real.log (z0 : ℝ)
  have hlogDA : Real.log DA = (56 / 100 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hXpos _
  have hlogDA_pos : 0 < Real.log DA := by rw [hlogDA]; linarith
  have hlogz0_le : Real.log (z0 : ℝ) ≤ (8 / 100 : ℝ) * Real.log (X : ℝ) :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < z0)) hz0_le_pow).trans (by rw [Real.log_rpow hXpos])
  have hsA7 : (7 : ℝ) ≤ sA := by dsimp only [sA]; rw [le_div_iff₀ (by linarith), hlogDA]; linarith
  have hPsiA : sievePsi sA ≤ 1 / 1000 := by
    have h1 := sievePsi_antitone (by norm_num : (1 : ℝ) ≤ 7) (by linarith : (1 : ℝ) ≤ sA) hsA7
    have h2 := (abs_le.1 (abs_sievePsi_le (s := 7) (by norm_num))).2
    have hfl : ⌊(7 : ℝ)⌋₊ = 7 := by norm_num
    rw [hfl] at h2; norm_num [Nat.factorial] at h2; linarith
  have hHMA : sieveHMinus sA ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hCA_err : CA * (Real.log DA) ^ (-(1 / 10 : ℝ)) * sieveHMinus sA ≤ 1 / 10000 := by
    have h1 : (Real.log DA) ^ (-(1 / 10 : ℝ)) ≤ ((5 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hrp_nn : 0 ≤ (Real.log DA) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hlogDA_pos.le _
    calc CA * (Real.log DA) ^ (-(1 / 10 : ℝ)) * sieveHMinus sA
        ≤ CA * (Real.log DA) ^ (-(1 / 10 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hHMA (mul_nonneg (by linarith) hrp_nn)
      _ ≤ (CA + CB + Cth + 1) * ((5 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(1 / 10 : ℝ)) := by
            rw [mul_one]; exact mul_le_mul (by linarith) h1 hrp_nn (by linarith)
      _ ≤ 1 / 10000 := he2a
  have hremA : CA * (X : ℝ) ^ (99 / 100 : ℝ) ≤ (1 / 1000) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hpow : (X : ℝ) ^ (99 / 100 : ℝ) = (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ) := by
      rw [eq_div_iff (by positivity), ← Real.rpow_add hXpos]; norm_num
    rw [hpow]
    have h1 : CA * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ) ≤ 1 / 2000 := by
      have hl3 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
        have : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
        calc Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (X : ℝ)) ^ 3 := pow_le_pow_right₀ this (by norm_num)
      calc CA * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ)
          ≤ ((1000 : ℝ) * (CA + CB + Cth + Ctot + 1) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 100 : ℝ)) / 2 := by
              rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              have ha := mul_le_mul (show 2 * CA ≤ 1000 * (CA + CB + Cth + Ctot + 1) by linarith) hl3 (by positivity) (by positivity)
              have := mul_le_mul_of_nonneg_right ha (show 0 ≤ (X : ℝ) ^ (1 / 100 : ℝ) by positivity)
              linarith
        _ ≤ (1 / 1000) / 2 := div_le_div_of_nonneg_right he3 (by norm_num)
        _ = 1 / 2000 := by norm_num
    have hrew : CA * ((X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ)) =
        (CA * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp [hlogX_pos.ne', (show (X : ℝ) ^ (1 / 100 : ℝ) ≠ 0 by positivity)]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [← partialBias_mul_sieveProdB z0] at hraw
  have hVB_nn : 0 ≤ sieveProdB z0 := by
    have h1 : 0 < partialBias z0 * sieveProdB z0 := by rw [partialBias_mul_sieveProdB, ← sieveV1_eq_sieveProdA]; exact sieveV1_pos z0
    nlinarith
  have hmain_lo : (Real.pi / 8 - 1 / 10000) * (X : ℝ) * (partialBias z0 * sieveProdB z0) * (1 - 2 / 1000) ≤
      totalMass X * (partialBias z0 * sieveProdB z0) *
        (1 - sievePsi sA - CA * (Real.log DA) ^ (-(1 / 10 : ℝ)) * sieveHMinus sA) := by
    have h1 : 1 - 2 / 1000 ≤ 1 - sievePsi sA - CA * (Real.log DA) ^ (-(1 / 10 : ℝ)) * sieveHMinus sA := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right htot_lo (mul_nonneg (by linarith) hVB_nn)) h1 (by norm_num)
      (mul_nonneg (Finset.sum_nonneg fun lm _ => pairWeight_nonneg lm) (mul_nonneg (by linarith) hVB_nn))
  have hdiff_bd : (Real.pi / 8) * (X : ℝ) * partialBias z0 * sieveProdB z0 -
      (Real.pi / 8 - 1 / 10000) * (X : ℝ) * (partialBias z0 * sieveProdB z0) * (1 - 2 / 1000) ≤
      (29 / 1000) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hpi3 : (3 / 8 : ℝ) ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
    have hrew : (Real.pi / 8) * (X : ℝ) * partialBias z0 * sieveProdB z0 -
        (Real.pi / 8 - 1 / 10000) * (X : ℝ) * (partialBias z0 * sieveProdB z0) * (1 - 2 / 1000) =
        (2 / 1000 * (Real.pi / 8) + (1 - 2 / 1000) / 10000) * (X : ℝ) * partialBias z0 * sieveProdB z0 := by ring
    rw [hrew]
    have hcoef : 2 / 1000 * (Real.pi / 8) + (1 - 2 / 1000) / 10000 ≤ (23 / 10000) * (Real.pi / 8) := by linarith
    have h1 : (2 / 1000 * (Real.pi / 8) + (1 - 2 / 1000) / 10000) * (X : ℝ) * partialBias z0 * sieveProdB z0 ≤
        (23 / 10000) * partialBias z0 * (X : ℝ) * ((Real.pi / 8) * sieveProdB z0) := by
      have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (X : ℝ) * partialBias z0 * sieveProdB z0 by positivity)
      calc (2 / 1000 * (Real.pi / 8) + (1 - 2 / 1000) / 10000) * (X : ℝ) * partialBias z0 * sieveProdB z0
          = (2 / 1000 * (Real.pi / 8) + (1 - 2 / 1000) / 10000) * ((X : ℝ) * partialBias z0 * sieveProdB z0) := by ring
        _ ≤ (23 / 10000) * (Real.pi / 8) * ((X : ℝ) * partialBias z0 * sieveProdB z0) := hm
        _ = (23 / 10000) * partialBias z0 * (X : ℝ) * ((Real.pi / 8) * sieveProdB z0) := by ring
    calc _ ≤ (23 / 10000) * partialBias z0 * (X : ℝ) * ((126 / 10 : ℝ) / Real.log (X : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left hVB_z0 (by positivity))
      _ = (2898 / 100000) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ (29 / 1000) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) (by positivity)
  linarith

/-- Upper bound on `(1 / 2) * partialBias z0 * (ballSifted X' z0).card` at level `D_B = X'^{96/100}` (`s_B ≥ 12`). -/
private lemma primeSum_ballSifted_z0_upper (X z0 : ℕ) (CA CB Cth Ctot : ℝ)
    (hCA : 1 ≤ CA) (hCB : 1 ≤ CB) (hCth : 1 ≤ Cth) (hCtot : 0 < Ctot)
    (hB_up : ∀ (X' z0 : ℕ) (D : ℝ),
      16 ≤ X' → 5 ≤ z0 → (z0 : ℝ) ≤ D → D ≤ (X' : ℝ) →
      let s := Real.log D / Real.log (z0 : ℝ)
      ((ballSifted X' z0).card : ℝ) ≤
        (Real.pi * (X' : ℝ) / 4) * sieveV0 z0 *
          (1 + sievePhi s + CB * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) +
        CB * (Real.sqrt ((X' : ℝ) * D) + D))
    (hX_100k : 100000 ≤ X) (hz0_400M : 400000000 ≤ z0) (hz0_eq : z0 = ⌊(X : ℝ) ^ (8 / 100 : ℝ)⌋₊)
    (hlogX_ge : (10000000 : ℝ) ≤ Real.log (X : ℝ))
    (hlog_z0 : (799 / 10000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z0 : ℝ))
    (hVB_z0 : (Real.pi / 8) * sieveProdB z0 ≤ (126 / 10 : ℝ) / Real.log (X : ℝ))
    (he2a : (CA + CB + Cth + 1) * ((5 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10000)
    (he3 : (1000 : ℝ) * (CA + CB + Cth + Ctot + 1) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 100 : ℝ) ≤ 1 / 1000) :
    let X' := X + X / 25000
    (1 / 2) * partialBias z0 * ((ballSifted X' z0).card : ℝ) ≤
      (Real.pi / 8) * (X : ℝ) * partialBias z0 * sieveProdB z0 +
      (2 / 100) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
  intro X'
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hpb_ge_half : (1 / 2 : ℝ) ≤ partialBias z0 := (partialBias_bounds z0).1
  have hX'_geX : (X : ℝ) ≤ (X' : ℝ) := by exact_mod_cast (by dsimp only [X']; omega : X ≤ X')
  have hX'_le : (X' : ℝ) ≤ (25001 / 25000 : ℝ) * (X : ℝ) := by
    have h1 : ((X / 25000 : ℕ) : ℝ) * 25000 ≤ (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self X 25000
    dsimp only [X']; push_cast; linarith
  set DB : ℝ := (X' : ℝ) ^ (96 / 100 : ℝ)
  have hX'pos : (0 : ℝ) < (X' : ℝ) := by linarith
  have hX'1 : (1 : ℝ) ≤ (X' : ℝ) := by linarith
  have hz0_le_pow : (z0 : ℝ) ≤ (X : ℝ) ^ (8 / 100 : ℝ) := by rw [hz0_eq]; exact Nat.floor_le (by positivity)
  have hz0_DB : (z0 : ℝ) ≤ DB := hz0_le_pow.trans
    ((Real.rpow_le_rpow hXpos.le hX'_geX (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le hX'1 (by norm_num)))
  have hDB_leX' : DB ≤ (X' : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX'1 (by norm_num : (96 / 100 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
  have hraw := hB_up X' z0 DB (by dsimp only [X']; omega) (by omega) hz0_DB hDB_leX'
  set sB : ℝ := Real.log DB / Real.log (z0 : ℝ)
  have hlogDB : (96 / 100 : ℝ) * Real.log (X : ℝ) ≤ Real.log DB := by
    rw [show Real.log DB = (96 / 100 : ℝ) * Real.log (X' : ℝ) from Real.log_rpow hX'pos _]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hXpos hX'_geX) (by norm_num)
  have hlogDB_pos : 0 < Real.log DB := by linarith
  have hlogz0_le : Real.log (z0 : ℝ) ≤ (8 / 100 : ℝ) * Real.log (X : ℝ) :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < z0)) hz0_le_pow).trans (by rw [Real.log_rpow hXpos])
  have hsB12 : (12 : ℝ) ≤ sB := by dsimp only [sB]; rw [le_div_iff₀ (by linarith)]; linarith
  have hPhiB : sievePhi sB ≤ 1 / 10000 := by
    have h1 := sievePhi_antitone (by norm_num : (1 : ℝ) ≤ 12) (by linarith : (1 : ℝ) ≤ sB) hsB12
    have h2 := (abs_le.1 (abs_sievePhi_le (s := 12) (by norm_num))).2
    have hfl : ⌊(12 : ℝ)⌋₊ = 12 := by norm_num
    rw [hfl] at h2; norm_num [Nat.factorial] at h2; linarith
  have hPhiB_nn : 0 ≤ sievePhi sB := sievePhi_nonneg (by linarith)
  have hHPB : sieveHPlus sB ≤ 1 := by
    unfold sieveHPlus; rw [if_neg (by linarith)]; exact Real.exp_le_one_iff.2 (by linarith)
  have hHPB_nn : 0 ≤ sieveHPlus sB := (sieveHPlus_pos (by linarith)).le
  have hrpDB_nn : 0 ≤ (Real.log DB) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hlogDB_pos.le _
  have hCB_err : CB * (Real.log DB) ^ (-(1 / 10 : ℝ)) * sieveHPlus sB ≤ 1 / 10000 := by
    have h1 : (Real.log DB) ^ (-(1 / 10 : ℝ)) ≤ ((5 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    calc CB * (Real.log DB) ^ (-(1 / 10 : ℝ)) * sieveHPlus sB
        ≤ CB * (Real.log DB) ^ (-(1 / 10 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hHPB (mul_nonneg (by linarith) hrpDB_nn)
      _ ≤ (CA + CB + Cth + 1) * ((5 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(1 / 10 : ℝ)) := by
            rw [mul_one]; exact mul_le_mul (by linarith) h1 hrpDB_nn (by linarith)
      _ ≤ 1 / 10000 := he2a
  have hremB : CB * (Real.sqrt ((X' : ℝ) * DB) + DB) ≤ (1 / 1000) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hX'2 : (X' : ℝ) ≤ 2 * (X : ℝ) := by linarith
    have hsqDB : Real.sqrt ((X' : ℝ) * DB) ≤ (X' : ℝ) ^ (98 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have h1 : (X' : ℝ) * DB = (X' : ℝ) ^ (196 / 100 : ℝ) := by
        dsimp only [DB]; rw [← Real.rpow_one_add' hX'pos.le (by norm_num)]; norm_num
      rw [h1, ← Real.rpow_mul hX'pos.le]; norm_num
    have hDB_le98 : DB ≤ (X' : ℝ) ^ (98 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX'1 (by norm_num)
    have h98_le : (X' : ℝ) ^ (98 / 100 : ℝ) ≤ 2 * (X : ℝ) ^ (98 / 100 : ℝ) := by
      have h2rpow : (2 : ℝ) ^ (98 / 100 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (98 / 100 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one])
      calc (X' : ℝ) ^ (98 / 100 : ℝ) ≤ (2 * (X : ℝ)) ^ (98 / 100 : ℝ) := Real.rpow_le_rpow hX'pos.le hX'2 (by norm_num)
        _ = (2 : ℝ) ^ (98 / 100 : ℝ) * (X : ℝ) ^ (98 / 100 : ℝ) := Real.mul_rpow (by norm_num) hXpos.le
        _ ≤ 2 * (X : ℝ) ^ (98 / 100 : ℝ) := mul_le_mul_of_nonneg_right h2rpow (by positivity)
    have hpow : (X : ℝ) ^ (98 / 100 : ℝ) ≤ (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ) := by
      rw [le_div_iff₀ (by positivity), ← Real.rpow_add hXpos]
      exact (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (98 / 100 : ℝ) + 1 / 100 ≤ 1)).trans (by rw [Real.rpow_one])
    have h1 : 4 * CB * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ) ≤ 1 / 1000 := by
      have hl3 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
        have : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
        calc Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (X : ℝ)) ^ 3 := pow_le_pow_right₀ this (by norm_num)
      refine le_trans ?_ he3
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := mul_le_mul (show 4 * CB ≤ 1000 * (CA + CB + Cth + Ctot + 1) by linarith) hl3 (by positivity) (by positivity)
      linarith
    calc CB * (Real.sqrt ((X' : ℝ) * DB) + DB) ≤ CB * (4 * ((X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = (4 * CB * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
            field_simp [hlogX_pos.ne', (show (X : ℝ) ^ (1 / 100 : ℝ) ≠ 0 by positivity)]
      _ ≤ (1 / 1000) * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hVB_nn : 0 ≤ sieveProdB z0 := by
    have h1' : 0 < partialBias z0 * sieveProdB z0 := by rw [partialBias_mul_sieveProdB, ← sieveV1_eq_sieveProdA]; exact sieveV1_pos z0
    nlinarith
  have hV0_VB : sieveV0 z0 ≤ sieveProdB z0 * (10001 / 10000 : ℝ) := by
    have h1 := sieveV0_le_sieveProdB_mul z0 (by omega)
    have hsq20k : (20000 : ℝ) ≤ (Nat.sqrt z0 : ℝ) := by
      exact_mod_cast (Nat.le_sqrt.2 (by omega : 20000 * 20000 ≤ z0))
    have hrat : (Nat.sqrt z0 : ℝ) / ((Nat.sqrt z0 : ℝ) - 1) ≤ 10001 / 10000 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hrat hVB_nn)
  have hV0_nn : 0 ≤ sieveV0 z0 := (sieveV0_pos z0).le
  have hB_up1 : ((ballSifted X' z0).card : ℝ) ≤
      (Real.pi * (X : ℝ) / 4) * sieveProdB z0 * (1 + 4 / 10000) + (1 / 1000) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hcoef : (25001 / 25000 : ℝ) * (10001 / 10000 : ℝ) * (1 + 2 / 10000 : ℝ) ≤ 1 + 4 / 10000 := by norm_num
    have hpiX' : Real.pi * (X' : ℝ) / 4 ≤ Real.pi * ((25001 / 25000 : ℝ) * (X : ℝ)) / 4 := by
      have hm := mul_le_mul_of_nonneg_left hX'_le Real.pi_pos.le
      linarith
    have hfac_nn : 0 ≤ 1 + sievePhi sB + CB * (Real.log DB) ^ (-(1 / 10 : ℝ)) * sieveHPlus sB := by
      have hterm_nn : 0 ≤ CB * (Real.log DB) ^ (-(1 / 10 : ℝ)) * sieveHPlus sB :=
        mul_nonneg (mul_nonneg (by linarith) hrpDB_nn) hHPB_nn
      linarith
    have h1 : (Real.pi * (X' : ℝ) / 4) * sieveV0 z0 *
          (1 + sievePhi sB + CB * (Real.log DB) ^ (-(1 / 10 : ℝ)) * sieveHPlus sB) ≤
        (Real.pi * (X : ℝ) / 4) * sieveProdB z0 * (1 + 4 / 10000) := by
      calc _ ≤ (Real.pi * ((25001 / 25000 : ℝ) * (X : ℝ)) / 4) * (sieveProdB z0 * (10001 / 10000 : ℝ)) * (1 + 2 / 10000 : ℝ) :=
              mul_le_mul (mul_le_mul hpiX' hV0_VB hV0_nn (by positivity)) (by linarith) hfac_nn (by positivity)
        _ = (Real.pi * (X : ℝ) / 4) * sieveProdB z0 * ((25001 / 25000 : ℝ) * (10001 / 10000 : ℝ) * (1 + 2 / 10000 : ℝ)) := by ring
        _ ≤ (Real.pi * (X : ℝ) / 4) * sieveProdB z0 * (1 + 4 / 10000) :=
              mul_le_mul_of_nonneg_left hcoef (by positivity)
    linarith [hraw, h1, hremB]
  have hmul := mul_le_mul_of_nonneg_left hB_up1 (show 0 ≤ (1 / 2 : ℝ) * partialBias z0 by linarith)
  have hexcess : (1 / 2 : ℝ) * partialBias z0 * ((Real.pi * (X : ℝ) / 4) * sieveProdB z0 * (4 / 10000)) +
      (1 / 2 : ℝ) * partialBias z0 * ((1 / 1000) * ((X : ℝ) / Real.log (X : ℝ))) ≤
      (2 / 100) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
    have h1 : (1 / 2 : ℝ) * partialBias z0 * ((Real.pi * (X : ℝ) / 4) * sieveProdB z0 * (4 / 10000)) =
        (4 / 10000) * partialBias z0 * (X : ℝ) * ((Real.pi / 8) * sieveProdB z0) := by ring
    rw [h1]
    calc _ ≤ (4 / 10000) * partialBias z0 * (X : ℝ) * ((126 / 10 : ℝ) / Real.log (X : ℝ)) +
            (1 / 2000) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
              have := mul_le_mul_of_nonneg_left hVB_z0 (show 0 ≤ (4 / 10000) * partialBias z0 * (X : ℝ) by positivity)
              linarith
      _ = (554 / 100000) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ (2 / 100) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) (by positivity)
  linarith [show (1 / 2 : ℝ) * partialBias z0 * ((Real.pi * (X : ℝ) / 4) * sieveProdB z0 * (1 + 4 / 10000) +
      (1 / 1000) * ((X : ℝ) / Real.log (X : ℝ))) =
      (Real.pi / 8) * (X : ℝ) * partialBias z0 * sieveProdB z0 +
      (1 / 2 : ℝ) * partialBias z0 * ((Real.pi * (X : ℝ) / 4) * sieveProdB z0 * (4 / 10000)) +
      (1 / 2 : ℝ) * partialBias z0 * ((1 / 1000) * ((X : ℝ) / Real.log (X : ℝ))) by ring]

set_option maxHeartbeats 800000 in
/-- Upper bound on the thin strip `∑_{z1 ≤ p < sqX, p ≡ 1(4)} siftedSumDiv X p p ≤ (75/100) * partialBias z0 * (X / log X)`. -/
private lemma primeSum_thin_strip_upper (X zp z0 z1 : ℕ) (CA CB Cth Ctot Cmert : ℝ)
    (hCA : 1 ≤ CA) (hCB : 1 ≤ CB) (hCth : 1 ≤ Cth) (hCtot : 0 < Ctot) (hCmert : 0 < Cmert)
    (hthin_up : ∀ (X zp z1 sq : ℕ),
      16 ≤ X → 5 ≤ zp → zp < z1 → z1 ≤ sq →
      (zp : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) ^ (56 / 100 : ℝ) / (sq : ℝ) →
      let P_thin := (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
      let D_min := (X : ℝ) ^ (56 / 100 : ℝ) / (sq : ℝ)
      ∑ p ∈ P_thin, siftedSumDiv X p p ≤
        totalMass X * sieveProdA zp * (5 / 3 + Cth * (Real.log D_min) ^ (-(1 / 10 : ℝ))) *
          (∑ p ∈ P_thin, (2 : ℝ) / (p : ℝ)) +
        Cth * (X : ℝ) ^ (99 / 100 : ℝ))
    (hmert : ∀ (x y : ℕ), 2 ≤ x → x ≤ y →
      |(∑ π ∈ gPrimeAnnulus x y, (1 : ℝ) / (gnorm π : ℝ)) -
        Real.log (Real.log (y : ℝ) / Real.log (x : ℝ))| ≤ Cmert / Real.log (x : ℝ))
    (hX_100k : 100000 ≤ X) (hzp_5000 : 5000 ≤ zp) (hzp_lt_z0 : zp < z0) (hz0_lt_z1 : z0 < z1)
    (hz1_le_sqX : z1 ≤ Nat.sqrt X + 1)
    (hzp_le_pow : (zp : ℝ) ≤ (X : ℝ) ^ (199 / 10000 : ℝ))
    (hlogX_ge : (10000000 : ℝ) ≤ Real.log (X : ℝ))
    (hlog_z1 : (4959 / 10000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z1 : ℝ))
    (htot_hi : totalMass X ≤ (Real.pi / 8 + 1 / 10000) * (X : ℝ))
    (hVB_zp : (Real.pi / 8) * sieveProdB zp ≤ (508 / 10 : ℝ) / Real.log (X : ℝ))
    (he1e : (4 : ℝ) ≤ (X : ℝ) ^ (3 / 10000 : ℝ))
    (he2a : (CA + CB + Cth + 1) * ((5 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10000)
    (he2b : (10000000 : ℝ) * (Cmert + 1) ≤ Real.log (X : ℝ))
    (he3 : (1000 : ℝ) * (CA + CB + Cth + Ctot + 1) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 100 : ℝ) ≤ 1 / 1000) :
    let sqX := Nat.sqrt X + 1
    ∑ p ∈ (Finset.Ico z1 sqX).filter (fun p => Nat.Prime p ∧ p % 4 = 1), siftedSumDiv X p p ≤
      (75 / 100) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
  intro sqX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hpb_ge_half : (1 / 2 : ℝ) ≤ partialBias z0 := (partialBias_bounds z0).1
  have hsqX_le : (sqX : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) hXpos.le, sq]
      exact_mod_cast Nat.sqrt_le X
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
    dsimp only [sqX]; push_cast; linarith
  have hDmin_lo : (X : ℝ) ^ (5 / 100 : ℝ) ≤ (X : ℝ) ^ (56 / 100 : ℝ) / (sqX : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast (by dsimp only [sqX]; omega : 0 < sqX))]
    have h1 : (X : ℝ) ^ (5 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) = (X : ℝ) ^ (56 / 100 : ℝ) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
    have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
      have h4 : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) :=
        he1e.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      linarith
    calc (X : ℝ) ^ (5 / 100 : ℝ) * (sqX : ℝ) ≤ (X : ℝ) ^ (5 / 100 : ℝ) * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqX_le (by positivity)
      _ = 2 * ((X : ℝ) ^ (5 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (X : ℝ) ^ (1 / 100 : ℝ) * ((X : ℝ) ^ (5 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (X : ℝ) ^ (56 / 100 : ℝ) := by linarith
  have hzp3_le : (zp : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) ^ (56 / 100 : ℝ) / (sqX : ℝ) := by
    have h1 : (zp : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) ^ (597 / 10000 : ℝ) := by
      calc (zp : ℝ) ^ (3 : ℕ) ≤ ((X : ℝ) ^ (199 / 10000 : ℝ)) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (by positivity) hzp_le_pow 3
        _ = (X : ℝ) ^ (597 / 10000 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    have h2 : (X : ℝ) ^ (597 / 10000 : ℝ) ≤ (X : ℝ) ^ (56 / 100 : ℝ) / (sqX : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by dsimp only [sqX]; omega : 0 < sqX))]
      have hprod : (X : ℝ) ^ (597 / 10000 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (3 / 10000 : ℝ) =
          (X : ℝ) ^ (56 / 100 : ℝ) := by
        rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
      calc (X : ℝ) ^ (597 / 10000 : ℝ) * (sqX : ℝ)
          ≤ (X : ℝ) ^ (597 / 10000 : ℝ) * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsqX_le (by positivity)
        _ = 2 * ((X : ℝ) ^ (597 / 10000 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ (X : ℝ) ^ (3 / 10000 : ℝ) * ((X : ℝ) ^ (597 / 10000 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith [he1e]) (by positivity)
        _ = (X : ℝ) ^ (56 / 100 : ℝ) := by linarith
    exact h1.trans h2
  have hraw := hthin_up X zp z1 sqX (by omega) (by omega) (by omega) hz1_le_sqX hzp3_le
  set D_min : ℝ := (X : ℝ) ^ (56 / 100 : ℝ) / (sqX : ℝ)
  have hlogD_lo : (5 / 100 : ℝ) * Real.log (X : ℝ) ≤ Real.log D_min := by
    have := Real.log_le_log (by positivity) hDmin_lo
    rwa [Real.log_rpow hXpos] at this
  have hlogD_pos : 0 < Real.log D_min := by linarith
  have hrpD_nn : 0 ≤ (Real.log D_min) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hlogD_pos.le _
  have hCth_err : Cth * (Real.log D_min) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10000 := by
    have h1 : (Real.log D_min) ^ (-(1 / 10 : ℝ)) ≤ ((5 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hlogD_lo (by norm_num)
    calc Cth * (Real.log D_min) ^ (-(1 / 10 : ℝ))
        ≤ (CA + CB + Cth + 1) * ((5 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(1 / 10 : ℝ)) :=
            mul_le_mul (by linarith) h1 hrpD_nn (by linarith)
      _ ≤ 1 / 10000 := he2a
  have hremTh : Cth * (X : ℝ) ^ (99 / 100 : ℝ) ≤ (1 / 1000) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hpow : (X : ℝ) ^ (99 / 100 : ℝ) = (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ) := by
      rw [eq_div_iff (by positivity), ← Real.rpow_add hXpos]; norm_num
    rw [hpow]
    have h1 : Cth * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ) ≤ 1 / 2000 := by
      have hl3 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
        have : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
        calc Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (X : ℝ)) ^ 3 := pow_le_pow_right₀ this (by norm_num)
      calc Cth * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ)
          ≤ ((1000 : ℝ) * (CA + CB + Cth + Ctot + 1) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 100 : ℝ)) / 2 := by
              rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              have ha := mul_le_mul (show 2 * Cth ≤ 1000 * (CA + CB + Cth + Ctot + 1) by linarith) hl3 (by positivity) (by positivity)
              have := mul_le_mul_of_nonneg_right ha (show 0 ≤ (X : ℝ) ^ (1 / 100 : ℝ) by positivity)
              linarith
        _ ≤ (1 / 1000) / 2 := div_le_div_of_nonneg_right he3 (by norm_num)
        _ = 1 / 2000 := by norm_num
    have hrew : Cth * ((X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ)) =
        (Cth * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp [hlogX_pos.ne', (show (X : ℝ) ^ (1 / 100 : ℝ) ≠ 0 by positivity)]
    rw [hrew]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsum_inv_thin : ∑ p ∈ (Finset.Ico z1 sqX).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (2 : ℝ) / (p : ℝ) ≤
      86 / 10000 := by
    have h1 := sum_thin_two_div_le_gPrimeAnnulus z1 sqX (by omega) hz1_le_sqX
    have h2 := (abs_le.1 (hmert z1 sqX (by omega) hz1_le_sqX)).2
    have hlog_sq : Real.log (sqX : ℝ) ≤ (5001 / 10000 : ℝ) * Real.log (X : ℝ) := by
      have ha := Real.log_le_log (by exact_mod_cast (by dsimp only [sqX]; omega : 0 < sqX)) hsqX_le
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at ha
      linarith [Real.log_two_lt_d9]
    have hrat : Real.log (sqX : ℝ) / Real.log (z1 : ℝ) ≤ 5001 / 4959 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hll : Real.log (Real.log (sqX : ℝ) / Real.log (z1 : ℝ)) ≤ 85 / 10000 := by
      have hpos_r : 0 < Real.log (sqX : ℝ) / Real.log (z1 : ℝ) :=
        div_pos (Real.log_pos (by exact_mod_cast (by dsimp only [sqX]; omega : 1 < sqX))) (by linarith)
      calc Real.log (Real.log (sqX : ℝ) / Real.log (z1 : ℝ))
          ≤ Real.log (5001 / 4959 : ℝ) := Real.log_le_log hpos_r hrat
        _ ≤ 5001 / 4959 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        _ ≤ 85 / 10000 := by norm_num
    have herr_m : Cmert / Real.log (z1 : ℝ) ≤ 1 / 10000 := by
      rw [div_le_iff₀ (by linarith)]; linarith [he2b]
    linarith
  have hpb_zp : partialBias zp ≤ partialBias z0 * (1001 / 1000 : ℝ) := by
    have hsplit : partialBias z0 = partialBias zp * ∏ p ∈ Finset.Ico zp z0, localBias p := by
      unfold partialBias
      have hU : Finset.Ico 3 z0 = Finset.Ico 3 zp ∪ Finset.Ico zp z0 := by
        ext p; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hD : Disjoint (Finset.Ico 3 zp) (Finset.Ico zp z0) := by
        rw [Finset.disjoint_left]; intro p ha hb; simp only [Finset.mem_Ico] at ha hb; omega
      rw [hU, Finset.prod_union hD]
    have htail : ((zp : ℝ) - 2) / ((zp : ℝ) - 1) ≤ ∏ p ∈ Finset.Ico zp z0, localBias p := by
      have h1 := prod_one_sub_inv_sq_ge (zp - 1) (z0 - 1) (by omega)
      have hzpR : (5000 : ℝ) ≤ (zp : ℝ) := by exact_mod_cast hzp_5000
      have hrew : 1 - 1 / ((zp - 1 : ℕ) : ℝ) = ((zp : ℝ) - 2) / ((zp : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [(show (zp : ℝ) - 1 ≠ 0 by linarith)]; ring
      rw [hrew] at h1
      have hshift : ∏ k ∈ Finset.Ico (zp - 1) (z0 - 1), (1 - 1 / (k : ℝ) ^ 2) =
          ∏ p ∈ Finset.Ico zp z0, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
        refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k1 _ k2 _ h; omega
        · intro p hp; simp only [Finset.mem_Ico] at hp; exact ⟨p - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
        · intro k _; push_cast; ring_nf
      rw [hshift] at h1
      refine h1.trans ?_
      have hind : ∀ s : Finset ℕ, (∀ p ∈ s, 5 ≤ p) →
          ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ ∏ p ∈ s, localBias p := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a t ha ih =>
          intro hs; rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha5 : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hs a (Finset.mem_insert_self _ _)
          have h1' : 0 ≤ 1 - 1 / ((a : ℝ) - 1) ^ 2 := by
            have : 1 / ((a : ℝ) - 1) ^ 2 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
            linarith
          have h2' : 1 - 1 / ((a : ℝ) - 1) ^ 2 ≤ localBias a := by
            unfold localBias; split_ifs with h_1 h_2
            · have : 0 ≤ 1 / ((a : ℝ) ^ 2 - 1) := div_nonneg (by norm_num) (by nlinarith)
              have : 0 ≤ 1 / ((a : ℝ) - 1) ^ 2 := by positivity
              linarith
            · exact le_rfl
            · have : 0 ≤ 1 / ((a : ℝ) - 1) ^ 2 := by positivity
              linarith
          have ht_nn : 0 ≤ ∏ p ∈ t, (1 - 1 / ((p : ℝ) - 1) ^ 2) := Finset.prod_nonneg fun p hp => by
            have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hs p (Finset.mem_insert_of_mem hp)
            have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
            linarith
          exact mul_le_mul h2' (ih fun p hp => hs p (Finset.mem_insert_of_mem hp)) ht_nn (h1'.trans h2')
      exact hind _ fun p hp => by have := (Finset.mem_Ico.1 hp).1; omega
    have hzpR : (5000 : ℝ) ≤ (zp : ℝ) := by exact_mod_cast hzp_5000
    have hpb_pos : 0 < partialBias zp := by linarith [(partialBias_bounds zp).1]
    have h1000 : (1000 / 1001 : ℝ) ≤ ((zp : ℝ) - 2) / ((zp : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hmul := mul_le_mul_of_nonneg_left (h1000.trans htail) hpb_pos.le
    rw [← hsplit] at hmul
    linarith
  have hmain_th : totalMass X * sieveProdA zp * (5 / 3 + Cth * (Real.log D_min) ^ (-(1 / 10 : ℝ))) *
        (∑ p ∈ (Finset.Ico z1 sqX).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (2 : ℝ) / (p : ℝ)) ≤
      (74 / 100) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
    have htot_VB : totalMass X * sieveProdA zp ≤ (51 : ℝ) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
      rw [← partialBias_mul_sieveProdB zp]
      have hpi3 : (3 / 8 : ℝ) ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
      have htot_pi : totalMass X ≤ (1001 / 1000 : ℝ) * (Real.pi / 8) * (X : ℝ) := by
        have hstep : Real.pi / 8 + 1 / 10000 ≤ (1001 / 1000 : ℝ) * (Real.pi / 8) := by linarith
        have hm := mul_le_mul_of_nonneg_right hstep hXpos.le
        linarith
      have hVB_nn : 0 ≤ sieveProdB zp := by
        have h1 : 0 < partialBias zp * sieveProdB zp := by rw [partialBias_mul_sieveProdB, ← sieveV1_eq_sieveProdA]; exact sieveV1_pos zp
        nlinarith [(partialBias_bounds zp).1]
      have hpb_nn' : 0 ≤ partialBias zp := by linarith [(partialBias_bounds zp).1]
      have hprod1 : totalMass X * (partialBias zp * sieveProdB zp) ≤
          (1001 / 1000 : ℝ) * (1001 / 1000 : ℝ) * partialBias z0 * (X : ℝ) * ((Real.pi / 8) * sieveProdB zp) := by
        have h1 := mul_le_mul htot_pi (mul_le_mul_of_nonneg_right hpb_zp hVB_nn) (mul_nonneg hpb_nn' hVB_nn) (by positivity)
        exact h1.trans_eq (by ring)
      have hcoef : (1001 / 1000 : ℝ) * (1001 / 1000 : ℝ) * (508 / 10 : ℝ) ≤ 51 := by norm_num
      calc totalMass X * (partialBias zp * sieveProdB zp)
          ≤ (1001 / 1000 : ℝ) * (1001 / 1000 : ℝ) * partialBias z0 * (X : ℝ) * ((508 / 10 : ℝ) / Real.log (X : ℝ)) :=
              hprod1.trans (mul_le_mul_of_nonneg_left hVB_zp (by positivity))
        _ = ((1001 / 1000 : ℝ) * (1001 / 1000 : ℝ) * (508 / 10 : ℝ)) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by ring
        _ ≤ 51 * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by linarith)) (by positivity)
    have hcoef2 : (51 : ℝ) * (5 / 3 + 1 / 10000 : ℝ) * (86 / 10000 : ℝ) ≤ 74 / 100 := by norm_num
    have htot_nn : 0 ≤ totalMass X * sieveProdA zp := mul_nonneg
      (Finset.sum_nonneg fun lm _ => pairWeight_nonneg lm)
      (by rw [← sieveV1_eq_sieveProdA]; exact (sieveV1_pos zp).le)
    have h53 : 5 / 3 + Cth * (Real.log D_min) ^ (-(1 / 10 : ℝ)) ≤ 5 / 3 + 1 / 10000 := by linarith
    have h53_nn : 0 ≤ 5 / 3 + Cth * (Real.log D_min) ^ (-(1 / 10 : ℝ)) := by
      have : 0 ≤ Cth * (Real.log D_min) ^ (-(1 / 10 : ℝ)) := mul_nonneg (by linarith) hrpD_nn
      linarith
    have hsum_nn : 0 ≤ ∑ p ∈ (Finset.Ico z1 sqX).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (2 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc totalMass X * sieveProdA zp * (5 / 3 + Cth * (Real.log D_min) ^ (-(1 / 10 : ℝ))) * _
        ≤ (51 * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ))) * (5 / 3 + 1 / 10000 : ℝ) * (86 / 10000 : ℝ) :=
            mul_le_mul (mul_le_mul htot_VB h53 h53_nn (by positivity)) hsum_inv_thin hsum_nn (by positivity)
      _ = (51 * (5 / 3 + 1 / 10000 : ℝ) * (86 / 10000 : ℝ)) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ (74 / 100) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef2 (by linarith)) (by positivity)
  dsimp only at hraw
  have hnn_pbX : 0 ≤ partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := mul_nonneg (by linarith) (by positivity)
  linarith only [hraw, hmain_th, hremTh, hnn_pbX]

set_option maxHeartbeats 800000 in
/-- **Pillar 2 Main Theorem (`primeSum_lower_bound`)**:
Combines `buchstab_admissible_identity`, `buchstab_ball_upper`, `typeII_grh_buchstab_bound`,
`siftedSum_z0_lower`, `ballSifted_z0_upper`, `ballSifted_sqrt_lower`, `thin_strip_upper`,
`totalMass_asymp`, `sieveProdB_upper`, and `gMertens_sum_inv_error` to prove
`primeSum X ≥ (1 / 20) * X / log X` for all sufficiently large `X`! -/
theorem primeSum_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ X₁ : ℕ, 4 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      c₁ * (X : ℝ) / Real.log (X : ℝ) ≤ primeSum X := by
  obtain ⟨X_II, hX_II, hII⟩ := typeII_grh_buchstab_bound
  obtain ⟨X_sq, hX_sq, hsq_lo⟩ := ballSifted_sqrt_lower
  obtain ⟨CB, hCB, hB_up⟩ := ballSifted_z0_upper
  obtain ⟨CA, hCA, hA_lo⟩ := siftedSum_z0_lower
  obtain ⟨Cth, hCth, hthin_up⟩ := thin_strip_upper
  obtain ⟨Ctot, hCtot, htot⟩ := totalMass_asymp
  obtain ⟨z_min, hz_min, hVB_up⟩ := sieveProdB_upper
  obtain ⟨Cmert, hCmert, hmert⟩ := gMertens_sum_inv_error
  have hE1 : ∀ᶠ x : ℝ in atTop,
      (max 10000 (2 * (z_min : ℝ))) ≤ x ^ (199 / 10000 : ℝ) ∧
      (400000000 : ℝ) ≤ x ^ (8 / 100 : ℝ) ∧
      x ^ (199 / 10000 : ℝ) + 4 ≤ x ^ (8 / 100 : ℝ) ∧
      x ^ (8 / 100 : ℝ) + 4 ≤ x ^ (496 / 1000 : ℝ) ∧
      x ^ (496 / 1000 : ℝ) + 4 ≤ x ^ (1 / 2 : ℝ) ∧
      (4 : ℝ) ≤ x ^ (3 / 10000 : ℝ) := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 199 / 10000)).eventually
      (eventually_ge_atTop (max 10000 (2 * (z_min : ℝ))))
    have h1b := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 100)).eventually (eventually_ge_atTop (400000000 : ℝ))
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10000)).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [h1, h1b, h2, eventually_ge_atTop (100000 : ℝ)] with x hx1 hx1b hx2 hx100
    have hxpos : 0 < x := by linarith
    have hx1' : (1 : ℝ) ≤ x := by linarith
    have hp1 : x ^ (199 / 10000 : ℝ) * x ^ (601 / 10000 : ℝ) = x ^ (8 / 100 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    have hp2 : x ^ (8 / 100 : ℝ) * x ^ (416 / 1000 : ℝ) = x ^ (496 / 1000 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    have hp3 : x ^ (496 / 1000 : ℝ) * x ^ (4 / 1000 : ℝ) = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    have h4a : (4 : ℝ) ≤ x ^ (601 / 10000 : ℝ) := hx2.trans (Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num))
    have h4b : (4 : ℝ) ≤ x ^ (416 / 1000 : ℝ) := hx2.trans (Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num))
    have h4c : (4 : ℝ) ≤ x ^ (4 / 1000 : ℝ) := hx2.trans (Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num))
    have h10k : (10000 : ℝ) ≤ x ^ (199 / 10000 : ℝ) := (le_max_left _ _).trans hx1
    have h8 : (10000 : ℝ) ≤ x ^ (8 / 100 : ℝ) := by nlinarith
    have h496 : (10000 : ℝ) ≤ x ^ (496 / 1000 : ℝ) := by nlinarith
    exact ⟨hx1, hx1b, by nlinarith, by nlinarith, by nlinarith, hx2⟩
  have hE2 : ∀ᶠ x : ℝ in atTop,
      (CA + CB + Cth + 1) * ((5 / 100 : ℝ) * Real.log x) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10000 ∧
      (10000000 : ℝ) * (Cmert + 1) ≤ Real.log x := by
    have h1 := (Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < 5 / 100 by norm_num) Real.tendsto_log_atTop)
    have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp h1
    have h3 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10000000 * (Cmert + 1)))
    filter_upwards [h2.eventually (eventually_ge_atTop (10000 * (CA + CB + Cth + 1))),
      h1.eventually (eventually_gt_atTop (0 : ℝ)), h3] with x hx2 hxpos hx3
    dsimp only [Function.comp_apply] at hx2
    refine ⟨?_, hx3⟩
    rw [Real.rpow_neg hxpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)]
    linarith
  have hE3 : ∀ᶠ x : ℝ in atTop,
      (1000 : ℝ) * (CA + CB + Cth + Ctot + 1) * (Real.log x) ^ 3 / x ^ (1 / 100 : ℝ) ≤ 1 / 1000 := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 400 by norm_num)
    have h2 := h1.bound (show (0 : ℝ) < 1 by norm_num)
    have h3 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 400 by norm_num)).eventually
      (eventually_ge_atTop (1000000 * (CA + CB + Cth + Ctot + 1)))
    filter_upwards [h2, h3, eventually_ge_atTop (4 : ℝ)] with x hx hbig hx4
    have hxpos : 0 < x := by linarith
    have hlpos : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg hlpos.le, Real.norm_of_nonneg (by positivity), one_mul] at hx
    have hpow : (Real.log x) ^ 3 ≤ x ^ (3 / 400 : ℝ) := by
      calc (Real.log x) ^ 3 ≤ (x ^ (1 / 400 : ℝ)) ^ 3 := pow_le_pow_left₀ hlpos.le hx 3
        _ = x ^ (3 / 400 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
    have hprod : x ^ (3 / 400 : ℝ) * x ^ (1 / 400 : ℝ) = x ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hxpos _), ← hprod]
    have := mul_le_mul hbig hpow (by positivity) (by positivity)
    linarith
  have hAll := hE1.and (hE2.and hE3)
  rw [Filter.eventually_atTop] at hAll
  obtain ⟨X_thr, hX_thr⟩ := hAll
  let X₁ : ℕ := max (max X_II X_sq) (max 100000 ⌈X_thr⌉₊)
  refine ⟨1 / 20, by norm_num, X₁, by dsimp [X₁]; omega, fun X hX => ?_⟩
  have hX_II_le : X_II ≤ X := ((le_max_left X_II X_sq).trans (le_max_left _ _)).trans hX
  have hX_sq_le : X_sq ≤ X := ((le_max_right X_II X_sq).trans (le_max_left _ _)).trans hX
  have hX_100k : 100000 ≤ X := ((le_max_left 100000 ⌈X_thr⌉₊).trans (le_max_right _ _)).trans hX
  have hX_ge : X_thr ≤ (X : ℝ) := (Nat.le_ceil X_thr).trans (by exact_mod_cast ((le_max_right 100000 ⌈X_thr⌉₊).trans (le_max_right _ _)).trans hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  obtain ⟨⟨he1a, he1z0, he1b, he1c, he1d, he1e⟩, ⟨he2a, he2b⟩, he3⟩ := hX_thr (X : ℝ) hX_ge
  have hlogX_ge : (10000000 : ℝ) ≤ Real.log (X : ℝ) := by linarith [hCmert]
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  set z0 : ℕ := ⌊(X : ℝ) ^ (8 / 100 : ℝ)⌋₊
  set z1 : ℕ := ⌊(X : ℝ) ^ (496 / 1000 : ℝ)⌋₊
  set zp : ℕ := ⌊(X : ℝ) ^ (199 / 10000 : ℝ)⌋₊
  set X' : ℕ := X + X / 25000
  set sqX : ℕ := Nat.sqrt X + 1
  set sqX' : ℕ := Nat.sqrt X' + 1
  have hz0_400M : 400000000 ≤ z0 := Nat.le_floor he1z0
  have hzp_ge : max 5000 (z_min : ℝ) ≤ (zp : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (199 / 10000 : ℝ))
    have h1 : (10000 : ℝ) ≤ (X : ℝ) ^ (199 / 10000 : ℝ) := (le_max_left _ _).trans he1a
    have h2 : 2 * (z_min : ℝ) ≤ (X : ℝ) ^ (199 / 10000 : ℝ) := (le_max_right _ _).trans he1a
    dsimp only [zp]; exact max_le (by linarith) (by linarith)
  have hzp_5000 : 5000 ≤ zp := by exact_mod_cast (le_max_left 5000 _).trans hzp_ge
  have hzp_zmin : z_min ≤ zp := by exact_mod_cast (le_max_right 5000 _).trans hzp_ge
  have hzp_le_pow : (zp : ℝ) ≤ (X : ℝ) ^ (199 / 10000 : ℝ) := Nat.floor_le (by positivity)
  have hzp_lt_z0 : zp < z0 := by
    have h2 := Nat.lt_floor_add_one ((X : ℝ) ^ (8 / 100 : ℝ))
    exact_mod_cast (show (zp : ℝ) < (z0 : ℝ) by dsimp only [z0]; linarith)
  have hz0_lt_z1 : z0 < z1 := by
    have h1 : (z0 : ℝ) ≤ (X : ℝ) ^ (8 / 100 : ℝ) := Nat.floor_le (by positivity)
    have h2 := Nat.lt_floor_add_one ((X : ℝ) ^ (496 / 1000 : ℝ))
    exact_mod_cast (show (z0 : ℝ) < (z1 : ℝ) by dsimp only [z1]; linarith)
  have hz1_le_sqX : z1 ≤ sqX := by
    have h1 : (z1 : ℝ) ≤ (X : ℝ) ^ (496 / 1000 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ (1 / 2 : ℝ) < (sqX : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (X : ℝ) < ((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2 := by rw [sq]; exact_mod_cast Nat.lt_succ_sqrt X
      rw [Real.sqrt_lt' (by positivity)]; exact hsq
    exact_mod_cast (show (z1 : ℝ) ≤ (sqX : ℝ) by linarith)
  have hsqX_le_sqX' : sqX ≤ sqX' := Nat.add_le_add_right (Nat.sqrt_le_sqrt (by dsimp only [X']; omega)) 1
  have hlog_zp : (198 / 10000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (zp : ℝ) := by
    have h1 : (X : ℝ) ^ (199 / 10000 : ℝ) / 2 ≤ (zp : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (199 / 10000 : ℝ))
      have h10k : (10000 : ℝ) ≤ (X : ℝ) ^ (199 / 10000 : ℝ) := (le_max_left _ _).trans he1a
      dsimp only [zp]; linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXpos] at h2
    linarith [Real.log_two_lt_d9]
  have hlog_z0 : (799 / 10000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z0 : ℝ) := by
    have h1 : (X : ℝ) ^ (8 / 100 : ℝ) / 2 ≤ (z0 : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (8 / 100 : ℝ))
      have h10k : (10000 : ℝ) ≤ (X : ℝ) ^ (199 / 10000 : ℝ) := (le_max_left _ _).trans he1a
      dsimp only [z0]; linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXpos] at h2
    linarith [Real.log_two_lt_d9]
  have hlog_z1 : (4959 / 10000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z1 : ℝ) := by
    have h1 : (X : ℝ) ^ (496 / 1000 : ℝ) / 2 ≤ (z1 : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (496 / 1000 : ℝ))
      have h10k : (10000 : ℝ) ≤ (X : ℝ) ^ (199 / 10000 : ℝ) := (le_max_left _ _).trans he1a
      dsimp only [z1]; linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXpos] at h2
    linarith [Real.log_two_lt_d9]
  have htot_bd := htot X (by omega)
  have htot_err : Ctot * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ (1 / 10000 : ℝ) * (X : ℝ) := by
    have h1 : (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 = (X : ℝ) * ((Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [mul_div_assoc', eq_div_iff (by positivity), mul_right_comm, ← Real.rpow_add hXpos]; norm_num
    have hxp : (X : ℝ) ^ (1 / 100 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have h2 : Ctot * ((Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 4 : ℝ)) ≤ 1 / 10000 := by
      calc Ctot * ((Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 4 : ℝ))
          = (Ctot * (Real.log (X : ℝ)) ^ 3) / (X : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ ((1000 : ℝ) * (CA + CB + Cth + Ctot + 1) * (Real.log (X : ℝ)) ^ 3) / (X : ℝ) ^ (1 / 100 : ℝ) / 10 := by
              rw [div_div]
              have hnum2 : 10 * (Ctot * (Real.log (X : ℝ)) ^ 3) ≤
                  1000 * (CA + CB + Cth + Ctot + 1) * (Real.log (X : ℝ)) ^ 3 := by
                have := mul_le_mul_of_nonneg_right (show 10 * Ctot ≤ 1000 * (CA + CB + Cth + Ctot + 1) by linarith)
                  (show 0 ≤ (Real.log (X : ℝ)) ^ 3 by positivity)
                linarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have ha := mul_le_mul hnum2 hxp (by positivity) (by positivity)
              linarith
        _ ≤ (1 / 1000) / 10 := div_le_div_of_nonneg_right he3 (by norm_num)
        _ = 1 / 10000 := by norm_num
    rw [mul_assoc, h1, ← mul_assoc, mul_comm Ctot (X : ℝ), mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2 hXpos.le).trans_eq (mul_comm _ _)
  have htot_lo : (Real.pi / 8 - 1 / 10000) * (X : ℝ) ≤ totalMass X := by
    have h1 := (abs_le.1 htot_bd).1
    have hrew : (Real.pi / 8 - 1 / 10000) * (X : ℝ) = (Real.pi / 8) * (X : ℝ) - (1 / 10000 : ℝ) * (X : ℝ) := by ring
    linarith
  have htot_hi : totalMass X ≤ (Real.pi / 8 + 1 / 10000) * (X : ℝ) := by
    have h1 := (abs_le.1 htot_bd).2
    have hrew : (Real.pi / 8 + 1 / 10000) * (X : ℝ) = (Real.pi / 8) * (X : ℝ) + (1 / 10000 : ℝ) * (X : ℝ) := by ring
    linarith
  have hVB_z0 : (Real.pi / 8) * sieveProdB z0 ≤ (126 / 10 : ℝ) / Real.log (X : ℝ) := by
    have h1 := (hVB_up z0 (by omega)).2.1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by linarith) hlogX_pos]
    linarith
  have hVB_zp : (Real.pi / 8) * sieveProdB zp ≤ (508 / 10 : ℝ) / Real.log (X : ℝ) := by
    have h1 := (hVB_up zp hzp_zmin).2.1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by linarith) hlogX_pos]
    linarith
  have hpb_ge_half : (1 / 2 : ℝ) ≤ partialBias z0 := (partialBias_bounds z0).1
  have hA_main := primeSum_siftedSum_z0_lower X z0 CA CB Cth Ctot hCA hCB hCth hCtot hA_lo
    hX_100k (by omega) rfl hlogX_ge hlog_z0 htot_lo hVB_z0 he2a he3
  have hB_main := primeSum_ballSifted_z0_upper X z0 CA CB Cth Ctot hCA hCB hCth hCtot hB_up
    hX_100k hz0_400M rfl hlogX_ge hlog_z0 hVB_z0 he2a he3
  have hThin_main := primeSum_thin_strip_upper X zp z0 z1 CA CB Cth Ctot Cmert
    hCA hCB hCth hCtot hCmert hthin_up hmert
    hX_100k hzp_5000 hzp_lt_z0 hz0_lt_z1 hz1_le_sqX hzp_le_pow hlogX_ge hlog_z1 htot_hi hVB_zp he1e he2a he2b he3
  have hbuchA := buchstab_admissible_identity X z0 z1 sqX hz0_lt_z1.le hz1_le_sqX
  have hbuchB := buchstab_ball_upper X' z0 z1 sqX' hz0_lt_z1.le (hz1_le_sqX.trans hsqX_le_sqX')
  have hII_X := hII X hX_II_le
  have hsq_X := hsq_lo X hX_sq_le
  have hsift_le_prime := siftedSum_le_primeSum X
  dsimp only at hB_main hThin_main hII_X hsq_X
  have hII_comb : ∑ p ∈ (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1), siftedSumDiv X p p ≤
      (1 / 2) * partialBias z0 * ((ballSifted X' z0).card : ℝ) -
      (1 / 2) * partialBias z0 * ((ballSifted X' sqX').card : ℝ) +
      (1 / 100) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hbuchB (show 0 ≤ (1 / 2 : ℝ) * partialBias z0 by linarith)
    rw [mul_sub] at hm
    dsimp only [z0, z1, X'] at hm ⊢
    linarith [hII_X, hm]
  have hsq_comb : (99 / 100 : ℝ) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) ≤
      (1 / 2) * partialBias z0 * ((ballSifted X' sqX').card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsq_X (show 0 ≤ (1 / 2 : ℝ) * partialBias z0 by linarith)
    linarith
  have hprime_pb : (18 / 100 : ℝ) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) ≤ primeSum X := by
    linarith [hsift_le_prime, hbuchA, hA_main, hII_comb, hB_main, hsq_comb, hThin_main]
  have hc1_le : (1 / 20 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      (18 / 100 : ℝ) * partialBias z0 * ((X : ℝ) / Real.log (X : ℝ)) := by
    rw [mul_div_assoc]
    have : (1 / 20 : ℝ) ≤ (18 / 100 : ℝ) * partialBias z0 := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  exact hc1_le.trans hprime_pb

end FouvryIwaniec1997
