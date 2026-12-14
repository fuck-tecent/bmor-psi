import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhDispersionBase

/-!
# Fouvry–Iwaniec (1997): Single-Box Dispersion Bound (`dispersion_siftedBall`)

Combines `siftedBall_card_upper`, `siftedBall_single_z_lower`, `siftedBall_pair_upper`,
`card_gBall_det_abs_le`, `pair_sum_avg_bound`, and `oddEvenPrimes_card_lower` at `s ≥ 28`
to prove the sharp single-box dispersion bound `≤ 10^{-26} * π * M * |Z|^2 * (V1^2 / V0)`.
-/

open scoped BigOperators Classical
open Filter Topology ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997

private lemma vonMangoldt_natAbs_re_le (w z : GaussianInt) {M N1 X : ℕ}
    (hw : gnorm w ≤ M) (hz : gnorm z ≤ N1) (hMN : M * N1 ≤ 2 * X) (hX : 2 ≤ X) :
    vonMangoldt (w * z).re.natAbs ≤ Real.log (2 * (X : ℝ)) := by
  have hre_sq : (w * z).re.natAbs ^ 2 ≤ gnorm (w * z) := by
    have h1 : ((w * z).re.natAbs : ℤ) ^ 2 + ((w * z).im.natAbs : ℤ) ^ 2 = (gnorm (w * z) : ℤ) := by
      rw [Int.natAbs_sq, Int.natAbs_sq, gnorm_eq_int]
    have h2 : (w * z).re.natAbs ^ 2 + (w * z).im.natAbs ^ 2 = gnorm (w * z) := by exact_mod_cast h1
    omega
  have hle : (w * z).re.natAbs ≤ 2 * X := by
    have hgn : gnorm (w * z) ≤ 2 * X := by rw [gnorm_mul]; exact (Nat.mul_le_mul hw hz).trans hMN
    nlinarith [Nat.zero_le (w * z).re.natAbs]
  by_cases h0 : (w * z).re.natAbs = 0
  · rw [h0, ArithmeticFunction.map_zero]
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * X))
  · exact (ArithmeticFunction.vonMangoldt_le_log).trans
      (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hle))

noncomputable def dispDelta : ℝ := 1 / (10 : ℝ) ^ 28

private lemma dispDelta_pos : 0 < dispDelta := by unfold dispDelta; positivity

private lemma dispDelta_one_le : (1 : ℝ) ≤ (1 + 2 * dispDelta) * (1 - dispDelta) := by
  unfold dispDelta; norm_num

private lemma dispDelta_prod1 : (1 + 2 * dispDelta) * (1 + dispDelta) ≤ 1 + 4 * dispDelta := by
  unfold dispDelta; norm_num

private lemma dispDelta_one_le_two_sub : (1 : ℝ) ≤ 2 - 2 * dispDelta := by
  unfold dispDelta; norm_num

private lemma dispDelta_div4_le2 : (1 + 3 * dispDelta) / 4 ≤ 2 := by
  unfold dispDelta; norm_num

private lemma dispDelta_prod2 : (1 + 4 * dispDelta) * (1 + dispDelta) + 2 * dispDelta ≤ 1 + 8 * dispDelta := by
  unfold dispDelta; norm_num

private lemma dispDelta_prod3 : (1 + 2 * dispDelta) * (1 + 8 * dispDelta) + dispDelta ≤ 1 + 20 * dispDelta := by
  unfold dispDelta; norm_num

private lemma dispDelta_30_le : 30 * dispDelta ≤ 1 / (10 : ℝ) ^ 26 := by
  unfold dispDelta; norm_num

private lemma pairSingSeries_nonneg (Δ : ℕ) : 0 ≤ pairSingSeries Δ := by
  unfold pairSingSeries; refine Finset.prod_nonneg fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  have hodd := (Finset.mem_filter.1 hp).2
  have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 3 ≤ p)
  exact div_nonneg (by linarith) (by linarith)

private lemma pairV2_nonneg (z_sieve Δ : ℕ) : 0 ≤ pairV2 z_sieve Δ := by
  unfold pairV2; refine Finset.prod_nonneg fun p hp => ?_
  have h5 : (5 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (by have := (Finset.mem_filter.1 hp).2.1.two_le; have := (Finset.mem_filter.1 hp).2.2; omega : 5 ≤ p)
  split_ifs
  · have : 2 / (p : ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
    linarith
  · have : 2 / ((p : ℝ) - 1) ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith

private lemma sievePhi_le_of_ge_28 {s : ℝ} (hs : (28 : ℝ) ≤ s) :
    sievePhi s ≤ dispDelta := by
  have h1 := sievePhi_antitone (by norm_num : (1 : ℝ) ≤ 28) (by linarith : (1 : ℝ) ≤ s) hs
  have h2 := (abs_le.1 (abs_sievePhi_le (s := 28) (by norm_num))).2
  have hfl : ⌊(28 : ℝ)⌋₊ = 28 := by norm_num
  rw [hfl] at h2
  have hfac : 4 / (Nat.factorial 28 : ℝ) ≤ dispDelta := by unfold dispDelta; norm_num [Nat.factorial]
  exact h1.trans (h2.trans hfac)

private lemma sievePsi_le_of_ge_28 {s : ℝ} (hs : (28 : ℝ) ≤ s) :
    sievePsi s ≤ dispDelta := by
  have h1 := sievePsi_antitone (by norm_num : (1 : ℝ) ≤ 28) (by linarith : (1 : ℝ) ≤ s) hs
  have h2 := (abs_le.1 (abs_sievePsi_le (s := 28) (by norm_num))).2
  have hfl : ⌊(28 : ℝ)⌋₊ = 28 := by norm_num
  rw [hfl] at h2
  have hfac : 4 / (Nat.factorial 28 : ℝ) ≤ dispDelta := by unfold dispDelta; norm_num [Nat.factorial]
  exact h1.trans (h2.trans hfac)


set_option maxHeartbeats 800000 in
private lemma disp_setup_Z (X N0 N1 : ℕ) (C0 C1 C2 Cavg Clow cV : ℝ)
    (hC0 : 1 ≤ C0) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hCavg : 0 < Cavg) (hClow : 0 < Clow) (hcV : 0 < cV)
    (hV_bd : ∀ z : ℕ, 5 ≤ z → cV / Real.log (z : ℝ) ≤ sieveV0 z ∧ cV / Real.log (z : ℝ) ≤ sieveV1 z ∧
      sieveV0 z ≤ 1 ∧ sieveV1 z ≤ 1)
    (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hXpos : (0 : ℝ) < (X : ℝ))
    (hN0_lo : (X : ℝ) ^ (7 / 100 : ℝ) ≤ (N0 : ℝ)) (hN0_pos : (0 : ℝ) < (N0 : ℝ))
    (hN01 : N0 < N1) (hN1_2N0 : N1 ≤ 2 * N0)
    (hlogN0_lo : (7 / 100 : ℝ) * Real.log (X : ℝ) ≤ Real.log (N0 : ℝ))
    (hlogN0_pos : 0 < Real.log (N0 : ℝ))
    (hlogN1_le_X : Real.log (N1 : ℝ) ≤ Real.log (X : ℝ))
    (hlogN1_pos : 0 < Real.log (N1 : ℝ))
    (hgap_R : (N0 : ℝ) / 60000 ≤ ((N1 - N0 : ℕ) : ℝ))
    (he5 : (1 : ℝ) * ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(1 : ℝ)) ≤ dispDelta)
    (he7 : (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) ≤ dispDelta)
    (he8 : (10 ^ 6 * (Clow + 1)) * ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(15 : ℝ)) ≤ dispDelta)
    (he9 : (1000 : ℝ) ≤ Real.log (X : ℝ))
    (hZ_lo_raw : 2 * ((N1 - N0 : ℕ) : ℝ) - Clow * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) -
      4 * Real.sqrt (N1 : ℝ) * Real.log (N1 : ℝ) ≤ ((oddEvenPrimes N0 N1).card : ℝ) * Real.log (N1 : ℝ)) :
    2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ) ≤ (1 + 4 * dispDelta) * ((oddEvenPrimes N0 N1).card : ℝ) ∧
    (N0 : ℝ) / (60000 * Real.log (X : ℝ)) ≤ ((oddEvenPrimes N0 N1).card : ℝ) := by
  set Z := oddEvenPrimes N0 N1
  have hδ : 0 < dispDelta := dispDelta_pos
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [he9]
  have hZ_err1 : Clow * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) ≤ dispDelta * ((N1 - N0 : ℕ) : ℝ) := by
    have h1 : (N1 : ℝ) ≤ 120000 * ((N1 - N0 : ℕ) : ℝ) := by
      have : (N1 : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast hN1_2N0
      linarith
    have h2 : (Real.log (N0 : ℝ)) ^ (-(15 : ℝ)) ≤ ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(15 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlogN0_lo (by norm_num)
    have h3 : 1 / (Real.log (N0 : ℝ)) ^ (16 : ℝ) ≤ (Real.log (N0 : ℝ)) ^ (-(15 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg hlogN0_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h4 : Clow * (N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) ≤
        (120000 * Clow * ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(15 : ℝ))) * ((N1 - N0 : ℕ) : ℝ) := by
      rw [div_eq_mul_inv, ← one_div]
      calc Clow * (N1 : ℝ) * (1 / (Real.log (N0 : ℝ)) ^ (16 : ℝ))
          ≤ Clow * (120000 * ((N1 - N0 : ℕ) : ℝ)) * ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(15 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hClow.le) (h3.trans h2) (by positivity) (by positivity)
        _ = (120000 * Clow * ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(15 : ℝ))) * ((N1 - N0 : ℕ) : ℝ) := by ring
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hpos : 0 ≤ ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(15 : ℝ)) := by positivity
    nlinarith [he8, hClow]
  have hZ_err2 : 4 * Real.sqrt (N1 : ℝ) * Real.log (N1 : ℝ) ≤ dispDelta * ((N1 - N0 : ℕ) : ℝ) := by
    have h1 : Real.sqrt (N1 : ℝ) / (N1 : ℝ) = (N1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one (by exact_mod_cast (by omega : 0 < N1) : (0 : ℝ) < N1).ne']; norm_num
    have hN1_lo : (X : ℝ) ^ (7 / 100 : ℝ) ≤ (N1 : ℝ) := hN0_lo.trans (by exact_mod_cast hN01.le)
    have hpow : (N1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 5000 : ℝ)) := by
      calc (N1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((X : ℝ) ^ (7 / 100 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hN1_lo (by norm_num)
        _ = (X : ℝ) ^ (-(7 / 200 : ℝ)) := by rw [← Real.rpow_mul hXpos.le]; norm_num
        _ ≤ (X : ℝ) ^ (-(1 / 5000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hN1_gap : (N1 : ℝ) ≤ 120000 * ((N1 - N0 : ℕ) : ℝ) := by
      have h1' : (N1 : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast hN1_2N0
      linarith only [h1', hgap_R]
    have hlog6 : Real.log (N1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 6 := by
      have h1' : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
      calc Real.log (N1 : ℝ) ≤ Real.log (X : ℝ) := hlogN1_le_X
        _ = (Real.log (X : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log (X : ℝ)) ^ 6 := pow_le_pow_right₀ h1' (by norm_num)
    have hsq_eq : Real.sqrt (N1 : ℝ) = (N1 : ℝ) * (N1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← h1, mul_div_cancel₀ _ (by exact_mod_cast (by omega : N1 ≠ 0) : (N1 : ℝ) ≠ 0)]
    calc 4 * Real.sqrt (N1 : ℝ) * Real.log (N1 : ℝ)
        = 4 * (N1 : ℝ) * ((N1 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (N1 : ℝ)) := by rw [hsq_eq]; ring
      _ ≤ 4 * (120000 * ((N1 - N0 : ℕ) : ℝ)) * ((X : ℝ) ^ (-(1 / 5000 : ℝ)) * (Real.log (X : ℝ)) ^ 6) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hN1_gap (by norm_num)) ?_ (by positivity) (by positivity)
            exact mul_le_mul hpow hlog6 hlogN1_pos.le (by positivity)
      _ = (480000 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) * ((N1 - N0 : ℕ) : ℝ) := by
            rw [Real.rpow_neg hXpos.le]; ring
      _ ≤ dispDelta * ((N1 - N0 : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcoef : (480000 : ℝ) ≤ 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2 := by
              have hcv_le2 : cV ≤ 2 := by
                have h5 := hV_bd 5 le_rfl
                have hdiv : cV / Real.log (5 : ℝ) ≤ 1 := by
                  simpa using h5.1.trans h5.2.2.1
                have hl5_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
                rw [div_le_iff₀ hl5_pos] at hdiv
                have hl5_le : Real.log (5 : ℝ) ≤ 2 := by
                  calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) (by
                        have h1 := Real.exp_one_gt_d9
                        rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
                        nlinarith only [h1])
                    _ = 2 := Real.log_exp 2
                linarith only [hdiv, hl5_le]
              rw [le_div_iff₀ (by positivity)]
              have hcv4 : cV ^ 2 ≤ 4 := by nlinarith only [hcV, hcv_le2]
              nlinarith only [hcv4, hC0, hC1, hC2, hCavg, hClow]
            have hnn : 0 ≤ (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) := by positivity
            have hmul := mul_le_mul_of_nonneg_right hcoef hnn
            have hrew : (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) *
                ((Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) =
                (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) *
                  (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) := by ring
            have hrew2 : (480000 : ℝ) * ((Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) =
                480000 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) := by ring
            linarith
  have hZ_lo1 : (2 - 2 * dispDelta) * ((N1 - N0 : ℕ) : ℝ) ≤ (Z.card : ℝ) * Real.log (N1 : ℝ) := by
    dsimp only [Z]
    have hrew : (2 - 2 * dispDelta) * ((N1 - N0 : ℕ) : ℝ) =
        2 * ((N1 - N0 : ℕ) : ℝ) - dispDelta * ((N1 - N0 : ℕ) : ℝ) - dispDelta * ((N1 - N0 : ℕ) : ℝ) := by ring
    rw [hrew]; linarith only [hZ_lo_raw, hZ_err1, hZ_err2]
  have hlogN1_ratio : Real.log (N1 : ℝ) / Real.log (N0 : ℝ) ≤ 1 + dispDelta := by
    have h1 : Real.log (N1 : ℝ) - Real.log (N0 : ℝ) = Real.log ((N1 : ℝ) / (N0 : ℝ)) := by
      rw [Real.log_div (by exact_mod_cast (by omega : N1 ≠ 0)) hN0_pos.ne']
    have h2 : Real.log ((N1 : ℝ) / (N0 : ℝ)) ≤ (N1 : ℝ) / (N0 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by exact_mod_cast (by omega : 0 < N1)) hN0_pos)
    have h3 : (N1 : ℝ) / (N0 : ℝ) - 1 ≤ 1 := by
      have : (N1 : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast hN1_2N0
      rw [sub_le_iff_le_add, div_le_iff₀ hN0_pos]; linarith
    have h4 : (1 : ℝ) / Real.log (N0 : ℝ) ≤ dispDelta := by
      calc (1 : ℝ) / Real.log (N0 : ℝ) = (Real.log (N0 : ℝ)) ^ (-(1 : ℝ)) := by
              rw [one_div, Real.rpow_neg_one]
        _ ≤ ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlogN0_lo (by norm_num)
        _ ≤ dispDelta := by simpa using he5
    rw [div_le_iff₀ hlogN0_pos]
    have h5 : Real.log (N1 : ℝ) - Real.log (N0 : ℝ) ≤ 1 := by linarith
    have h6 : 1 ≤ dispDelta * Real.log (N0 : ℝ) := (div_le_iff₀ hlogN0_pos).1 h4
    linarith
  have h2gap_le_Z : 2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ) ≤ (1 + 4 * dispDelta) * (Z.card : ℝ) := by
    have hstep1 : 2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ) ≤
        ((1 + 2 * dispDelta) * (Z.card : ℝ)) * (Real.log (N1 : ℝ) / Real.log (N0 : ℝ)) := by
      have h1m : (1 : ℝ) ≤ (1 + 2 * dispDelta) * (1 - dispDelta) := dispDelta_one_le
      have hgap_nn : 0 ≤ ((N1 - N0 : ℕ) : ℝ) := by positivity
      have h2' : 2 * ((N1 - N0 : ℕ) : ℝ) ≤ (1 + 2 * dispDelta) * ((Z.card : ℝ) * Real.log (N1 : ℝ)) := by
        calc 2 * ((N1 - N0 : ℕ) : ℝ)
            ≤ (1 + 2 * dispDelta) * (1 - dispDelta) * (2 * ((N1 - N0 : ℕ) : ℝ)) := by
                have := mul_le_mul_of_nonneg_right h1m (show 0 ≤ 2 * ((N1 - N0 : ℕ) : ℝ) by positivity)
                linarith
          _ = (1 + 2 * dispDelta) * ((2 - 2 * dispDelta) * ((N1 - N0 : ℕ) : ℝ)) := by ring
          _ ≤ (1 + 2 * dispDelta) * ((Z.card : ℝ) * Real.log (N1 : ℝ)) :=
                mul_le_mul_of_nonneg_left hZ_lo1 (by positivity)
      rw [div_le_iff₀ hlogN0_pos]
      have hrew : ((1 + 2 * dispDelta) * (Z.card : ℝ)) * (Real.log (N1 : ℝ) / Real.log (N0 : ℝ)) * Real.log (N0 : ℝ) =
          (1 + 2 * dispDelta) * ((Z.card : ℝ) * Real.log (N1 : ℝ)) := by
        field_simp [hlogN0_pos.ne']
      rw [hrew]; exact h2'
    have hprod : (1 + 2 * dispDelta) * (1 + dispDelta) ≤ 1 + 4 * dispDelta := dispDelta_prod1
    calc 2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)
        ≤ ((1 + 2 * dispDelta) * (Z.card : ℝ)) * (1 + dispDelta) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hlogN1_ratio (by positivity))
      _ = ((1 + 2 * dispDelta) * (1 + dispDelta)) * (Z.card : ℝ) := by ring
      _ ≤ (1 + 4 * dispDelta) * (Z.card : ℝ) := mul_le_mul_of_nonneg_right hprod (by positivity)
  have hZ_lo_N0 : (N0 : ℝ) / (60000 * Real.log (X : ℝ)) ≤ (Z.card : ℝ) := by
    have h1 : ((N1 - N0 : ℕ) : ℝ) ≤ (Z.card : ℝ) * Real.log (X : ℝ) := by
      have h2m : (1 : ℝ) ≤ 2 - 2 * dispDelta := dispDelta_one_le_two_sub
      have h3 : ((N1 - N0 : ℕ) : ℝ) ≤ (2 - 2 * dispDelta) * ((N1 - N0 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right h2m (by positivity : 0 ≤ ((N1 - N0 : ℕ) : ℝ))
        linarith
      have h4 : (Z.card : ℝ) * Real.log (N1 : ℝ) ≤ (Z.card : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_left hlogN1_le_X (by positivity)
      linarith
    rw [div_le_iff₀ (by positivity)]
    have hN0_6 : (N0 : ℝ) ≤ 60000 * ((N1 - N0 : ℕ) : ℝ) := by linarith only [hgap_R]
    linarith only [hN0_6, h1, show (Z.card : ℝ) * (60000 * Real.log (X : ℝ)) = 60000 * ((Z.card : ℝ) * Real.log (X : ℝ)) by ring]
  exact ⟨h2gap_le_Z, hZ_lo_N0⟩

set_option maxHeartbeats 800000 in
private lemma disp_term3_core (X M z_sieve : ℕ) (C0 C1 C2 Cavg Clow cV R : ℝ)
    (hC0 : 1 ≤ C0) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hCavg : 0 < Cavg) (hClow : 0 < Clow)
    (hcV : 0 < cV) (hcV_le2 : cV ≤ 2)
    (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hXpos : (0 : ℝ) < (X : ℝ))
    (hM_pos : (0 : ℝ) < (M : ℝ)) (hM_ge_sqrtX : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ))
    (he7 : (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) ≤ dispDelta)
    (he9 : (1000 : ℝ) ≤ Real.log (X : ℝ)) (hlogX_pos : 0 < Real.log (X : ℝ))
    (hR_eq : R = (M : ℝ) ^ (1 / 4000 : ℝ))
    (hV0_lo_X : cV / Real.log (X : ℝ) ≤ sieveV0 z_sieve)
    (hPhi_le : sievePhi (Real.log R / Real.log (z_sieve : ℝ)) ≤ dispDelta)
    (hHP_le1 : sieveHPlus (Real.log R / Real.log (z_sieve : ℝ)) ≤ 1)
    (hlogR_err : (C0 + C1 + C2 + 1) * (Real.log R) ^ (-(1 / 10 : ℝ)) ≤ dispDelta)
    (hB_raw : ((siftedBall M z_sieve).card : ℝ) ≤
      (Real.pi * (M : ℝ) / 4) * sieveV0 z_sieve *
        (1 + sievePhi (Real.log R / Real.log (z_sieve : ℝ)) +
          C0 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log R / Real.log (z_sieve : ℝ))) +
      C0 * R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ)) :
    ((siftedBall M z_sieve).card : ℝ) ≤
      (Real.pi * (M : ℝ) / 4) * sieveV0 z_sieve * (1 + 3 * dispDelta) := by
  set s : ℝ := Real.log R / Real.log (z_sieve : ℝ)
  have hδ : 0 < dispDelta := dispDelta_pos
  have hC0_nn : 0 ≤ C0 := by linarith only [hC0]
  have hV0_pos : 0 < sieveV0 z_sieve := sieveV0_pos z_sieve
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := (Real.one_le_rpow hX1 (by norm_num)).trans hM_ge_sqrtX
  have hlogR_nn : 0 ≤ Real.log R := by rw [hR_eq, Real.log_rpow hM_pos]; exact mul_nonneg (by norm_num) (Real.log_nonneg hM_ge1)
  have hB_rem : C0 * R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) ≤ dispDelta * (Real.pi * (M : ℝ) / 4) * sieveV0 z_sieve := by
    have hR65 : R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ) ≤ (X : ℝ) ^ (-(1 / 5000 : ℝ)) := by
      have h1 : R ^ (6 / 5 : ℝ) = (M : ℝ) ^ (3 / 10000 : ℝ) := by
        rw [hR_eq]; rw [← Real.rpow_mul hM_pos.le]; norm_num
      rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_add hM_pos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hM_pos]
      have h2 : (M : ℝ) ^ ((3 / 10000 : ℝ) + 1 / 2 + -1) = (M : ℝ) ^ (-(4997 / 10000 : ℝ)) := by norm_num
      rw [h2]
      calc (M : ℝ) ^ (-(4997 / 10000 : ℝ)) ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (-(4997 / 10000 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge_sqrtX (by norm_num)
        _ = (X : ℝ) ^ (-(4997 / 20000 : ℝ)) := by rw [← Real.rpow_mul hXpos.le]; norm_num
        _ ≤ (X : ℝ) ^ (-(1 / 5000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hlog1 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 6 := by
      have h1' : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [he9]
      calc Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log (X : ℝ)) ^ 6 := pow_le_pow_right₀ h1' (by norm_num)
    have hstep : C0 * (R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ)) ≤ dispDelta * (Real.pi / 4) * (cV / Real.log (X : ℝ)) := by
      have hcoef : C0 / (Real.pi / 4 * cV) ≤ 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2 := by
        have hpi3 : (3 / 4 : ℝ) ≤ Real.pi / 4 := by linarith only [Real.pi_gt_three]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h0 : C0 * cV ≤ 2 * C0 := by nlinarith only [hcV_le2, hC0]
        have h1 : C0 * cV ≤ 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) * (Real.pi / 4) := by
          nlinarith only [h0, hpi3, hC0, hC1, hC2, hCavg, hClow]
        have h2 := mul_le_mul_of_nonneg_right h1 hcV.le
        linarith only [h2]
      have h1 : C0 * (X : ℝ) ^ (-(1 / 5000 : ℝ)) * Real.log (X : ℝ) ≤ dispDelta * (Real.pi / 4 * cV) := by
        rw [Real.rpow_neg hXpos.le, ← div_eq_mul_inv]
        have h2 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) by positivity)
        have h3 : C0 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) ≤ dispDelta * (Real.pi / 4 * cV) := by
          have hrew : C0 / (Real.pi / 4 * cV) * ((Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) =
              (C0 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) / (Real.pi / 4 * cV) := by ring
          have hrew2 : 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2 *
              ((Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) =
              (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) *
                (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) := by ring
          rw [hrew, hrew2] at h2
          exact (div_le_iff₀ (by positivity)).1 (h2.trans he7)
        have h4 : C0 / (X : ℝ) ^ (1 / 5000 : ℝ) * Real.log (X : ℝ) ≤
            C0 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 hC0_nn) (by positivity)
        exact h4.trans h3
      have h5 : C0 * (R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ)) * Real.log (X : ℝ) ≤ dispDelta * (Real.pi / 4 * cV) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR65 hC0_nn) hlogX_pos.le).trans h1
      rw [show dispDelta * (Real.pi / 4) * (cV / Real.log (X : ℝ)) = dispDelta * (Real.pi / 4 * cV) / Real.log (X : ℝ) by ring, le_div_iff₀ hlogX_pos]; exact h5
    have hstep2 := mul_le_mul_of_nonneg_right hstep hM_pos.le
    have hlhs : C0 * (R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ)) * (M : ℝ) =
        C0 * R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) := by field_simp [hM_pos.ne']
    have hrhs : dispDelta * (Real.pi / 4) * (cV / Real.log (X : ℝ)) * (M : ℝ) ≤
        dispDelta * (Real.pi * (M : ℝ) / 4) * sieveV0 z_sieve := by
      have : dispDelta * (Real.pi / 4) * (cV / Real.log (X : ℝ)) * (M : ℝ) =
          dispDelta * (Real.pi * (M : ℝ) / 4) * (cV / Real.log (X : ℝ)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hV0_lo_X (by positivity)
    linarith
  have hC0err : C0 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s ≤ dispDelta := by
    calc C0 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s
        ≤ C0 * (Real.log R) ^ (-(1 / 10 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hHP_le1 (by positivity)
      _ ≤ (C0 + C1 + C2 + 1) * (Real.log R) ^ (-(1 / 10 : ℝ)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ dispDelta := hlogR_err
  have hmain : (Real.pi * (M : ℝ) / 4) * sieveV0 z_sieve *
      (1 + sievePhi s + C0 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) ≤
      (Real.pi * (M : ℝ) / 4) * sieveV0 z_sieve * (1 + 2 * dispDelta) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [hB_raw, hmain, hB_rem]

set_option maxHeartbeats 800000 in
private lemma disp_term2_core (X M z_sieve N0 N1 : ℕ) (C0 C1 C2 Cavg Clow cV R : ℝ) (z : GaussianInt)
    (hC0 : 1 ≤ C0) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hCavg : 0 < Cavg) (hClow : 0 < Clow)
    (hcV : 0 < cV) (hcV_le2 : cV ≤ 2)
    (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hXpos : (0 : ℝ) < (X : ℝ))
    (hM_16 : 16 ≤ M) (hM_pos : (0 : ℝ) < (M : ℝ))
    (hM_lo_raw : (X : ℝ) ^ (504 / 1000 : ℝ) / 2 ≤ (M : ℝ))
    (hM_ge_sqrtX : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ))
    (hM_le_X : (M : ℝ) ≤ (X : ℝ)) (hMN1_le_2X : M * N1 ≤ 2 * X)
    (he7 : (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) ≤ dispDelta)
    (he9 : (1000 : ℝ) ≤ Real.log (X : ℝ)) (hlogX_pos : 0 < Real.log (X : ℝ))
    (hlogz_pos : 0 < Real.log (z_sieve : ℝ)) (hlogz_le_X : Real.log (z_sieve : ℝ) ≤ Real.log (X : ℝ))
    (hV_info : cV / Real.log (z_sieve : ℝ) ≤ sieveV0 z_sieve ∧ cV / Real.log (z_sieve : ℝ) ≤ sieveV1 z_sieve ∧
      sieveV0 z_sieve ≤ 1 ∧ sieveV1 z_sieve ≤ 1)
    (hR_eq : R = (M : ℝ) ^ (1 / 4000 : ℝ))
    (hPsi_le : sievePsi (Real.log R / Real.log (z_sieve : ℝ)) ≤ dispDelta)
    (hHM_le1 : sieveHMinus (Real.log R / Real.log (z_sieve : ℝ)) ≤ 1)
    (hlogR_err : (C0 + C1 + C2 + 1) * (Real.log R) ^ (-(1 / 10 : ℝ)) ≤ dispDelta)
    (hz : z ∈ oddEvenPrimes N0 N1)
    (hsing : (Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve *
        (1 - sievePsi (Real.log R / Real.log (z_sieve : ℝ)) -
          C1 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log R / Real.log (z_sieve : ℝ))) -
      C1 * R ^ (11 / 10 : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M * gnorm z : ℕ) : ℝ)) ^ 2 +
        Real.sqrt ((M * gnorm z : ℕ) : ℝ) * Real.log ((M * gnorm z : ℕ) : ℝ) +
        (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log ((M * gnorm z : ℕ) : ℝ)) ≤
      ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z).re.natAbs) :
    (Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve * (1 - 3 * dispDelta) ≤
      ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z).re.natAbs := by
  set s : ℝ := Real.log R / Real.log (z_sieve : ℝ)
  have hδ : 0 < dispDelta := dispDelta_pos
  have hC1_nn : 0 ≤ C1 := by linarith only [hC1]
  have hV1_pos : 0 < sieveV1 z_sieve := sieveV1_pos z_sieve
  have hR_pos : 0 < R := by rw [hR_eq]; positivity
  have hlogR_nn : 0 ≤ Real.log R := by rw [hR_eq, Real.log_rpow hM_pos]; positivity
  have hz_info := mem_oddEvenPrimes.1 hz
  have hXmn_le : ((M * gnorm z : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left M hz_info.2.2.1).trans hMN1_le_2X
  have hXmn_pos : (0 : ℝ) < ((M * gnorm z : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hlogXmn_le : Real.log ((M * gnorm z : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    calc Real.log ((M * gnorm z : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hXmn_pos hXmn_le
      _ = Real.log 2 + Real.log (X : ℝ) := Real.log_mul (by norm_num) hXpos.ne'
      _ ≤ 2 * Real.log (X : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlogXmn_nn : 0 ≤ Real.log ((M * gnorm z : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by have := hz_info.2.1; nlinarith : 1 ≤ M * gnorm z))
  have hR11 : R ^ (11 / 10 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := by
    calc R ^ (11 / 10 : ℝ) = (M : ℝ) ^ (11 / 40000 : ℝ) := by
            rw [hR_eq]; rw [← Real.rpow_mul hM_pos.le]; norm_num
      _ ≤ (X : ℝ) ^ (11 / 40000 : ℝ) := Real.rpow_le_rpow hM_pos.le hM_le_X (by norm_num)
      _ ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hsub1 : (M : ℝ) ^ (3 / 4 : ℝ) / (M : ℝ) ≤ (X : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hM_pos]
    have h1 : (M : ℝ) ^ ((3 / 4 : ℝ) + -1) = (M : ℝ) ^ (-(1 / 4 : ℝ)) := by norm_num
    rw [h1]
    calc (M : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge_sqrtX (by norm_num)
      _ = (X : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [← Real.rpow_mul hXpos.le]; norm_num
  have hsub2 : Real.sqrt ((M * gnorm z : ℕ) : ℝ) / (M : ℝ) ≤ 4 * (X : ℝ) ^ (-(4 / 1000 : ℝ)) := by
    have hsq : Real.sqrt ((M * gnorm z : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      calc Real.sqrt ((M * gnorm z : ℕ) : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := Real.sqrt_le_sqrt hXmn_le
        _ = Real.sqrt 2 * Real.sqrt (X : ℝ) := Real.sqrt_mul (by norm_num) _
        _ ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow (X : ℝ)]
              exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (by positivity)
    calc Real.sqrt ((M * gnorm z : ℕ) : ℝ) / (M : ℝ)
        ≤ (2 * (X : ℝ) ^ (1 / 2 : ℝ)) / ((X : ℝ) ^ (504 / 1000 : ℝ) / 2) :=
            div_le_div₀ (by positivity) hsq (by positivity) hM_lo_raw
      _ = 4 * ((X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) ^ (504 / 1000 : ℝ)) := by ring
      _ = 4 * (X : ℝ) ^ (-(4 / 1000 : ℝ)) := by rw [← Real.rpow_sub hXpos]; norm_num
  have hsub3 : (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) / (M : ℝ) ≤ 2 * (X : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hgn1 : (1 : ℝ) ≤ (gnorm z : ℝ) := by exact_mod_cast (by have := hz_info.2.1; omega : 1 ≤ gnorm z)
    have hsq_le : Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) ≤ Real.sqrt (M : ℝ) :=
      Real.sqrt_le_sqrt (div_le_self hM_pos.le hgn1)
    have h1le : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hM_pos.le]; exact_mod_cast (by omega : 1 ≤ M)
    calc (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) / (M : ℝ)
        ≤ (2 * Real.sqrt (M : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hM_pos.le
      _ = 2 * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hM_pos]
            norm_num
      _ ≤ 2 * ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge_sqrtX (by norm_num)) (by norm_num)
      _ = 2 * (X : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_mul hXpos.le]; norm_num
  have hbrack : ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M * gnorm z : ℕ) : ℝ)) ^ 2 +
        Real.sqrt ((M * gnorm z : ℕ) : ℝ) * Real.log ((M * gnorm z : ℕ) : ℝ) +
        (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log ((M * gnorm z : ℕ) : ℝ)) / (M : ℝ) ≤
      20 * (X : ℝ) ^ (-(4 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by
    have hpow_le1 : (X : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (X : ℝ) ^ (-(4 / 1000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hpow_le3 : (X : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (X : ℝ) ^ (-(4 / 1000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hl1 : Real.log ((M * gnorm z : ℕ) : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 2 := by
      have h2ge1 : (1 : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith only [he9]
      nlinarith only [hlogXmn_le, h2ge1]
    have hl2 : (Real.log ((M * gnorm z : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      nlinarith only [hlogXmn_le, hlogXmn_nn]
    rw [add_div, add_div, mul_div_right_comm, mul_div_right_comm, mul_div_right_comm]
    have ht1 : (M : ℝ) ^ (3 / 4 : ℝ) / (M : ℝ) * (Real.log ((M * gnorm z : ℕ) : ℝ)) ^ 2 ≤
        4 * (X : ℝ) ^ (-(4 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by
      have := mul_le_mul (hsub1.trans hpow_le1) hl2 (by positivity) (by positivity)
      linarith only [this]
    have ht2 : Real.sqrt ((M * gnorm z : ℕ) : ℝ) / (M : ℝ) * Real.log ((M * gnorm z : ℕ) : ℝ) ≤
        8 * (X : ℝ) ^ (-(4 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by
      have h2l : Real.log ((M * gnorm z : ℕ) : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogXmn_le, he9]
      have := mul_le_mul hsub2 h2l hlogXmn_nn (by positivity)
      linarith only [this]
    have ht3 : (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) / (M : ℝ) * Real.log ((M * gnorm z : ℕ) : ℝ) ≤
        4 * (X : ℝ) ^ (-(4 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by
      have h2l : Real.log ((M * gnorm z : ℕ) : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogXmn_le, he9]
      have := mul_le_mul (hsub3.trans (mul_le_mul_of_nonneg_left hpow_le3 (by norm_num))) h2l hlogXmn_nn (by positivity)
      linarith only [this]
    linarith only [ht1, ht2, ht3, show (0 : ℝ) ≤ (X : ℝ) ^ (-(4 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 2 by positivity]
  have hrem_z : C1 * R ^ (11 / 10 : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M * gnorm z : ℕ) : ℝ)) ^ 2 +
        Real.sqrt ((M * gnorm z : ℕ) : ℝ) * Real.log ((M * gnorm z : ℕ) : ℝ) +
        (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log ((M * gnorm z : ℕ) : ℝ)) ≤
      dispDelta * ((Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve) := by
    have hV1_lo : cV / Real.log (X : ℝ) ≤ sieveV1 z_sieve :=
      (div_le_div_of_nonneg_left hcV.le hlogz_pos hlogz_le_X).trans hV_info.2.1
    have hprod_pow : (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (-(4 / 1000 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 5000 : ℝ)) := by
      rw [← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ)) ^ 6 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have hcoef : 20 * C1 / ((Real.pi / 2) * cV) ≤ 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2 := by
      have hpi3 : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith only [Real.pi_gt_three]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : 20 * C1 * cV ≤ 40 * C1 := by nlinarith only [hcV_le2, hC1]
      have h1 : 20 * C1 * cV ≤ 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) * (Real.pi / 2) := by
        nlinarith only [h0, hpi3, hC0, hC1, hC2, hCavg, hClow]
      have h2 := mul_le_mul_of_nonneg_right h1 hcV.le
      linarith only [h2]
    have hdivM : C1 * R ^ (11 / 10 : ℝ) * (((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M * gnorm z : ℕ) : ℝ)) ^ 2 +
          Real.sqrt ((M * gnorm z : ℕ) : ℝ) * Real.log ((M * gnorm z : ℕ) : ℝ) +
          (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log ((M * gnorm z : ℕ) : ℝ)) / (M : ℝ)) ≤
        dispDelta * ((Real.pi / 2) * (cV / Real.log (X : ℝ))) := by
      have h1 : C1 * R ^ (11 / 10 : ℝ) * (((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M * gnorm z : ℕ) : ℝ)) ^ 2 +
            Real.sqrt ((M * gnorm z : ℕ) : ℝ) * Real.log ((M * gnorm z : ℕ) : ℝ) +
            (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log ((M * gnorm z : ℕ) : ℝ)) / (M : ℝ)) ≤
          20 * C1 * (X : ℝ) ^ (-(1 / 5000 : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by
        have ha := mul_le_mul (mul_le_mul_of_nonneg_left hR11 hC1_nn) hbrack (by positivity) (by positivity)
        calc C1 * R ^ (11 / 10 : ℝ) * (((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M * gnorm z : ℕ) : ℝ)) ^ 2 +
                Real.sqrt ((M * gnorm z : ℕ) : ℝ) * Real.log ((M * gnorm z : ℕ) : ℝ) +
                (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log ((M * gnorm z : ℕ) : ℝ)) / (M : ℝ))
            ≤ (C1 * (X : ℝ) ^ (1 / 1000 : ℝ)) * (20 * (X : ℝ) ^ (-(4 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 2) := ha
          _ = 20 * C1 * ((X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (-(4 / 1000 : ℝ))) * (Real.log (X : ℝ)) ^ 2 := by ring
          _ ≤ 20 * C1 * (X : ℝ) ^ (-(1 / 5000 : ℝ)) * (Real.log (X : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_pow (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show dispDelta * ((Real.pi / 2) * (cV / Real.log (X : ℝ))) = dispDelta * ((Real.pi / 2) * cV) / Real.log (X : ℝ) by ring, le_div_iff₀ hlogX_pos]
      have h2 : 20 * C1 * (X : ℝ) ^ (-(1 / 5000 : ℝ)) * (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) ≤
          20 * C1 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) := by
        rw [Real.rpow_neg hXpos.le, ← div_eq_mul_inv]
        have h3 : 20 * C1 / (X : ℝ) ^ (1 / 5000 : ℝ) * (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) =
            20 * C1 * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 5000 : ℝ) := by ring
        rw [h3]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 (by positivity)) (by positivity)
      refine h2.trans ?_
      have h3 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) by positivity)
      have h4 : (20 * C1 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) / ((Real.pi / 2) * cV) ≤ dispDelta := by
        have hrew1 : 20 * C1 / ((Real.pi / 2) * cV) * ((Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) =
            (20 * C1 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) / ((Real.pi / 2) * cV) := by ring
        have hrew2 : 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2 *
            ((Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) =
            (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) *
              (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) := by ring
        rw [hrew1, hrew2] at h3; exact h3.trans he7
      have := (div_le_iff₀ (by positivity)).1 h4
      linarith
    have hmulM := mul_le_mul_of_nonneg_right hdivM hM_pos.le
    have hlhs : C1 * R ^ (11 / 10 : ℝ) * (((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M * gnorm z : ℕ) : ℝ)) ^ 2 +
          Real.sqrt ((M * gnorm z : ℕ) : ℝ) * Real.log ((M * gnorm z : ℕ) : ℝ) +
          (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log ((M * gnorm z : ℕ) : ℝ)) / (M : ℝ)) * (M : ℝ) =
        C1 * R ^ (11 / 10 : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M * gnorm z : ℕ) : ℝ)) ^ 2 +
          Real.sqrt ((M * gnorm z : ℕ) : ℝ) * Real.log ((M * gnorm z : ℕ) : ℝ) +
          (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log ((M * gnorm z : ℕ) : ℝ)) := by
      field_simp [hM_pos.ne']
    have hrhs : dispDelta * ((Real.pi / 2) * (cV / Real.log (X : ℝ))) * (M : ℝ) ≤
        dispDelta * ((Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve) := by
      have : dispDelta * ((Real.pi / 2) * (cV / Real.log (X : ℝ))) * (M : ℝ) =
          dispDelta * ((Real.pi / 2) * (M : ℝ) * (cV / Real.log (X : ℝ))) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV1_lo (by positivity)) (by positivity)
    linarith
  have hC1err : C1 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s ≤ dispDelta := by
    calc C1 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s
        ≤ C1 * (Real.log R) ^ (-(1 / 10 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hHM_le1 (by positivity)
      _ ≤ (C0 + C1 + C2 + 1) * (Real.log R) ^ (-(1 / 10 : ℝ)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ dispDelta := hlogR_err
  have hmain : (Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve * (1 - 2 * dispDelta) ≤
      (Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve *
        (1 - sievePsi s - C1 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [hsing, hmain, hrem_z]

set_option maxHeartbeats 800000 in
private lemma disp_part1a_core (X M z_sieve N0 N1 D_cut : ℕ) (C0 C1 C2 Cavg Clow cV : ℝ)
    (hC0 : 1 ≤ C0) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hCavg : 0 < Cavg) (hClow : 0 < Clow) (hcV : 0 < cV)
    (hX32 : 32 ≤ X) (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hXpos : (0 : ℝ) < (X : ℝ))
    (hM_pos : (0 : ℝ) < (M : ℝ)) (hN0_200k : 400000 ≤ N0) (hN1_2N0 : N1 ≤ 2 * N0) (hMN1_le_2X : M * N1 ≤ 2 * X)
    (hD_cut_ge1 : 1 ≤ D_cut) (hD_cut_le : (D_cut : ℝ) ≤ (N0 : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ))
    (he7 : (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) ≤ dispDelta)
    (he9 : (1000 : ℝ) ≤ Real.log (X : ℝ)) (hlogX_pos : 0 < Real.log (X : ℝ))
    (hZ_lo_N0 : (N0 : ℝ) / (60000 * Real.log (X : ℝ)) ≤ ((oddEvenPrimes N0 N1).card : ℝ))
    (hB_up_2pi : ((siftedBall M z_sieve).card : ℝ) ≤ 2 * Real.pi * (M : ℝ) * sieveV0 z_sieve)
    (hV_info : cV / Real.log (z_sieve : ℝ) ≤ sieveV0 z_sieve ∧ cV / Real.log (z_sieve : ℝ) ≤ sieveV1 z_sieve ∧
      sieveV0 z_sieve ≤ 1 ∧ sieveV1 z_sieve ≤ 1)
    (hV_ratio_lo : cV ^ 2 / (Real.log (X : ℝ)) ^ 2 ≤ sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) :
    ∑ z1 ∈ oddEvenPrimes N0 N1,
        ∑ z2 ∈ (oddEvenPrimes N0 N1).filter (fun z2 => (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut),
          ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
      dispDelta * Real.pi * (M : ℝ) * ((oddEvenPrimes N0 N1).card : ℝ) ^ 2 *
        (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by
  set Z := oddEvenPrimes N0 N1
  have hδ : 0 < dispDelta := dispDelta_pos
  have hpt : ∀ z1 ∈ Z,
      ∑ z2 ∈ Z.filter (fun z2 => (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut),
        ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
      (15 * (D_cut : ℝ)) * (2 * Real.pi * (M : ℝ)) * (2 * Real.log (X : ℝ)) ^ 2 := by
    intro z1 hz1
    have hz1_info := mem_oddEvenPrimes.1 hz1
    have hcard_small : ((Z.filter (fun z2 => (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut)).card : ℝ) ≤
        15 * (D_cut : ℝ) := by
      have hsub : Z.filter (fun z2 => (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut) ⊆
          (gBall N1).filter (fun z2 => (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut) := by
        intro z2 hz2
        rcases Finset.mem_filter.1 hz2 with ⟨hz2Z, hdet⟩
        have hz2i := mem_oddEvenPrimes.1 hz2Z
        exact Finset.mem_filter.2 ⟨mem_gBall.2 hz2i.2.2.1, hdet⟩
      have hc1 := (Finset.card_le_card hsub).trans
        (card_gBall_det_abs_le z1 hz1_info.2.2.2.1 N0 N1 D_cut (by omega) hz1_info.2.1 hN1_2N0)
      have : 5 * (2 * D_cut + 1) ≤ 15 * D_cut := by omega
      exact_mod_cast (hc1.trans this)
    have hterm : ∀ z2 ∈ Z.filter (fun z2 => (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut),
        ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
          (2 * Real.pi * (M : ℝ)) * (2 * Real.log (X : ℝ)) ^ 2 := by
      intro z2 hz2
      have hz2_info := mem_oddEvenPrimes.1 (Finset.mem_filter.1 hz2).1
      have hw_le : ∀ w ∈ siftedBall M z_sieve,
          vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤ (2 * Real.log (X : ℝ)) ^ 2 := by
        intro w hw
        have hwM : gnorm w ≤ M := mem_gBall.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1
        have hl1 := (vonMangoldt_natAbs_re_le w z1 hwM hz1_info.2.2.1 hMN1_le_2X (by omega)).trans
          (by rw [Real.log_mul (by norm_num) hXpos.ne']; linarith [Real.log_two_lt_d9] : Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ))
        have hl2 := (vonMangoldt_natAbs_re_le w z2 hwM hz2_info.2.2.1 hMN1_le_2X (by omega)).trans
          (by rw [Real.log_mul (by norm_num) hXpos.ne']; linarith [Real.log_two_lt_d9] : Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ))
        have hnn1 : 0 ≤ vonMangoldt (w * z1).re.natAbs := ArithmeticFunction.vonMangoldt_nonneg
        have hnn2 : 0 ≤ vonMangoldt (w * z2).re.natAbs := ArithmeticFunction.vonMangoldt_nonneg
        rw [sq]; exact mul_le_mul hl1 hl2 hnn2 (by positivity)
      have hs1 : ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
          (2 * Real.pi * (M : ℝ)) * (2 * Real.log (X : ℝ)) ^ 2 := by
        refine (Finset.sum_le_sum hw_le).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact hB_up_2pi.trans (by
          have := mul_le_mul_of_nonneg_left hV_info.2.2.1 (show 0 ≤ 2 * Real.pi * (M : ℝ) by positivity)
          linarith)
      exact hs1
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard_small (by positivity)).trans_eq (by ring)
  have hsum1 := (Finset.sum_le_sum hpt).trans (by rw [Finset.sum_const, nsmul_eq_mul])
  have h1a_bound : (Z.card : ℝ) * ((15 * (D_cut : ℝ)) * (2 * Real.pi * (M : ℝ)) * (2 * Real.log (X : ℝ)) ^ 2) ≤
      dispDelta * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) := by
    have hN0_leZ : (N0 : ℝ) ≤ 60000 * (Z.card : ℝ) * Real.log (X : ℝ) := by
      have := (div_le_iff₀ (by positivity)).1 hZ_lo_N0; linarith
    have hD_leZ : (D_cut : ℝ) ≤ 60000 * (Z.card : ℝ) * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ) := by
      calc (D_cut : ℝ) ≤ (N0 : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ) := hD_cut_le
        _ ≤ (60000 * (Z.card : ℝ) * Real.log (X : ℝ)) / (X : ℝ) ^ (1 / 1000 : ℝ) :=
              div_le_div_of_nonneg_right hN0_leZ (by positivity)
    have hpow_le : (X : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 5000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hlog56 : (Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ)) ^ 6 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have hstep : 7200000 * (Real.log (X : ℝ)) ^ 5 / (X : ℝ) ^ (1 / 1000 : ℝ) ≤ dispDelta * cV ^ 2 := by
      have h1 : 7200000 * (Real.log (X : ℝ)) ^ 5 / (X : ℝ) ^ (1 / 1000 : ℝ) ≤
          (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) * cV ^ 2 := by
        have hcoef : (7200000 : ℝ) ≤ 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) := by
          linarith only [hC0, hC1, hC2, hCavg, hClow]
        have hcancel : (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) * cV ^ 2 =
            10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) := by
          field_simp [hcV.ne']
        rw [hcancel]
        simp_rw [div_eq_mul_inv, ← Real.rpow_neg hXpos.le]
        exact mul_le_mul (mul_le_mul hcoef hlog56 (by positivity) (by positivity)) hpow_le (by positivity) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right he7 (by positivity))
    calc (Z.card : ℝ) * ((15 * (D_cut : ℝ)) * (2 * Real.pi * (M : ℝ)) * (2 * Real.log (X : ℝ)) ^ 2)
        ≤ (Z.card : ℝ) * ((15 * (60000 * (Z.card : ℝ) * Real.log (X : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ))) *
            (2 * Real.pi * (M : ℝ)) * (2 * Real.log (X : ℝ)) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) (by positivity)
              exact mul_le_mul_of_nonneg_left hD_leZ (by norm_num)
      _ = (Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) *
            (7200000 * (Real.log (X : ℝ)) ^ 5 / (X : ℝ) ^ (1 / 1000 : ℝ)) := by
              field_simp [hlogX_pos.ne', (show (X : ℝ) ^ (1 / 1000 : ℝ) ≠ 0 by positivity)]; ring
      _ ≤ (Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * (dispDelta * cV ^ 2) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = dispDelta * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) := by ring
  exact hsum1.trans (h1a_bound.trans (mul_le_mul_of_nonneg_left hV_ratio_lo (by positivity)))

set_option maxHeartbeats 800000 in
private lemma disp_part1b_pair_core (X M z_sieve N0 N1 K D_cut : ℕ) (C0 C1 C2 Cavg Clow cV R : ℝ)
    (z1 z2 : GaussianInt)
    (hC0 : 1 ≤ C0) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hCavg : 0 < Cavg) (hClow : 0 < Clow) (hcV : 0 < cV)
    (hX32 : 32 ≤ X) (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hXpos : (0 : ℝ) < (X : ℝ))
    (hM_16 : 16 ≤ M) (hM_pos : (0 : ℝ) < (M : ℝ))
    (hM_lo_raw : (X : ℝ) ^ (504 / 1000 : ℝ) / 2 ≤ (M : ℝ))
    (hM_le_X : (M : ℝ) ≤ (X : ℝ)) (hMN0_lt : X < (M + 1) * N0)
    (hN0_pos : (0 : ℝ) < (N0 : ℝ)) (hN0_hi : (N0 : ℝ) ≤ (X : ℝ) ^ (496 / 1000 : ℝ))
    (hN1_2N0 : N1 ≤ 2 * N0) (hN1_le_2X : (N1 : ℝ) ≤ 2 * (X : ℝ) ^ (496 / 1000 : ℝ))
    (hMN1_le_2X : M * N1 ≤ 2 * X)
    (hD_cut_ge : (N0 : ℝ) / (2 * (X : ℝ) ^ (1 / 1000 : ℝ)) ≤ (D_cut : ℝ))
    (hK_ge : (X : ℝ) ^ (2 / 1000 : ℝ) / 2 ≤ (K : ℝ)) (hK_le : (K : ℝ) ≤ (X : ℝ) ^ (2 / 1000 : ℝ))
    (he7 : (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) ≤ dispDelta)
    (he9 : (1000 : ℝ) ≤ Real.log (X : ℝ)) (he10d : (4 : ℝ) ≤ (X : ℝ) ^ (4 / 1000 : ℝ))
    (hR_eq : R = (M : ℝ) ^ (1 / 4000 : ℝ)) (hR_pos : 0 < R)
    (hPhi_le : sievePhi (Real.log R / Real.log (z_sieve : ℝ)) ≤ dispDelta)
    (hHP_le1 : sieveHPlus (Real.log R / Real.log (z_sieve : ℝ)) ≤ 1)
    (hlogR_err : (C0 + C1 + C2 + 1) * (Real.log R) ^ (-(1 / 10 : ℝ)) ≤ dispDelta)
    (hV_ratio_lo : cV ^ 2 / (Real.log (X : ℝ)) ^ 2 ≤ sieveV1 z_sieve ^ 2 / sieveV0 z_sieve)
    (hz1 : z1 ∈ oddEvenPrimes N0 N1) (hz2 : z2 ∈ oddEvenPrimes N0 N1)
    (hΔ_gt : D_cut < (z1.re * z2.im - z1.im * z2.re).natAbs)
    (hraw : ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
      Real.pi * (M : ℝ) * pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
        pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs *
        (1 + sievePhi (Real.log R / Real.log (z_sieve : ℝ)) +
          C2 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log R / Real.log (z_sieve : ℝ))) +
      C2 * R ^ (1001 / 1000 : ℝ) * (2 * ((z1.re * z2.im - z1.im * z2.re).natAbs : ℝ) * R) ^ (1 / 4000 : ℝ) *
        ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) /
            ((K : ℝ) * ((z1.re * z2.im - z1.im * z2.re).natAbs : ℝ)) +
          (K : ℝ) * ((max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2))) : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
            (Real.log (4 * ((z1.re * z2.im - z1.im * z2.re).natAbs : ℝ) * R *
              ((max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2))) : ℕ) : ℝ))) ^ 2 /
              ((z1.re * z2.im - z1.im * z2.re).natAbs : ℝ) +
          (K : ℝ) * ((max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2))) : ℕ) : ℝ) *
            (Real.log (4 * ((z1.re * z2.im - z1.im * z2.re).natAbs : ℝ) * R *
              ((max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2))) : ℕ) : ℝ))) ^ 4)) :
    ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
      Real.pi * (M : ℝ) * pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
        pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs * (1 + 2 * dispDelta) +
      dispDelta * Real.pi * (M : ℝ) * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by
  set s : ℝ := Real.log R / Real.log (z_sieve : ℝ)
  have hδ : 0 < dispDelta := dispDelta_pos
  have hC2_nn : 0 ≤ C2 := by linarith only [hC2]
  have hV0_pos : 0 < sieveV0 z_sieve := sieveV0_pos z_sieve
  have hV1_pos : 0 < sieveV1 z_sieve := sieveV1_pos z_sieve
  have hlogR_nn : 0 ≤ Real.log R := by rw [hR_eq, Real.log_rpow hM_pos]; positivity
  set Δ : ℕ := (z1.re * z2.im - z1.im * z2.re).natAbs
  set Y : ℕ := max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2)))
  set Lq : ℝ := Real.log (4 * (Δ : ℝ) * R * (Y : ℝ))
  have hz1_info := mem_oddEvenPrimes.1 hz1
  have hz2_info := mem_oddEvenPrimes.1 hz2
  have hC2err : C2 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s ≤ dispDelta := by
    calc C2 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s
        ≤ C2 * (Real.log R) ^ (-(1 / 10 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hHP_le1 (by positivity)
      _ ≤ (C0 + C1 + C2 + 1) * (Real.log R) ^ (-(1 / 10 : ℝ)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ dispDelta := hlogR_err
  have hmain_p : Real.pi * (M : ℝ) * pairSingSeries Δ * pairV2 z_sieve Δ *
        (1 + sievePhi s + C2 * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) ≤
      Real.pi * (M : ℝ) * pairSingSeries Δ * pairV2 z_sieve Δ * (1 + 2 * dispDelta) := by
    have hps_nn : 0 ≤ pairSingSeries Δ := pairSingSeries_nonneg Δ
    have hpv_nn : 0 ≤ pairV2 z_sieve Δ := pairV2_nonneg z_sieve Δ
    exact mul_le_mul_of_nonneg_left (by linarith only [hPhi_le, hC2err]) (by positivity)
  -- Bound the remainder of siftedBall_pair_upper
  have hΔ_lo : (N0 : ℝ) / (2 * (X : ℝ) ^ (1 / 1000 : ℝ)) ≤ (Δ : ℝ) :=
    hD_cut_ge.trans (by exact_mod_cast hΔ_gt.le)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (by positivity) hΔ_lo
  have hΔ_le : (Δ : ℝ) ≤ 4 * (X : ℝ) := by
    have hcs : ((z1.re * z2.im - z1.im * z2.re) : ℤ) ^ 2 ≤ (gnorm z1 : ℤ) * (gnorm z2 : ℤ) := by
      rw [gnorm_eq_int, gnorm_eq_int]
      have : (z1.re ^ 2 + z1.im ^ 2) * (z2.re ^ 2 + z2.im ^ 2) - (z1.re * z2.im - z1.im * z2.re) ^ 2 =
          (z1.re * z2.re + z1.im * z2.im) ^ 2 := by ring
      nlinarith [sq_nonneg (z1.re * z2.re + z1.im * z2.im)]
    have hsq : Δ ^ 2 ≤ N1 * N1 := by
      have h1 : (Δ : ℤ) ^ 2 ≤ (gnorm z1 : ℤ) * (gnorm z2 : ℤ) := by
        rw [Int.natAbs_sq]; exact hcs
      have h2 : Δ ^ 2 ≤ gnorm z1 * gnorm z2 := by exact_mod_cast h1
      exact h2.trans (Nat.mul_le_mul hz1_info.2.2.1 hz2_info.2.2.1)
    have hΔN1 : Δ ≤ N1 := by nlinarith [Nat.zero_le Δ]
    have hN1X : (N1 : ℝ) ≤ 2 * (X : ℝ) := by
      calc (N1 : ℝ) ≤ 2 * (X : ℝ) ^ (496 / 1000 : ℝ) := hN1_le_2X
        _ ≤ 2 * (X : ℝ) := mul_le_mul_of_nonneg_left
              ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (496 / 1000 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])) (by norm_num)
    have : (Δ : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hΔN1
    linarith
  have hY_le : (Y : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hs1 : (Nat.sqrt (M * gnorm z1) : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : Nat.sqrt (M * gnorm z1) ^ 2 ≤ 2 * X := by
        rw [sq]; exact (Nat.sqrt_le (M * gnorm z1)).trans ((Nat.mul_le_mul_left M hz1_info.2.2.1).trans hMN1_le_2X)
      have h2 : ((Nat.sqrt (M * gnorm z1) : ℝ)) ^ 2 ≤ (2 * (X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        have h3 : (2 * (X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 4 * (X : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hXpos.le]; norm_num
        rw [h3]; have h4 : ((Nat.sqrt (M * gnorm z1) : ℝ)) ^ 2 ≤ 2 * (X : ℝ) := by exact_mod_cast h1
        linarith
      nlinarith only [h2, Nat.cast_nonneg (α := ℝ) (Nat.sqrt (M * gnorm z1)), show (0 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) by positivity]
    have hs2 : (Nat.sqrt (M * gnorm z2) : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : Nat.sqrt (M * gnorm z2) ^ 2 ≤ 2 * X := by
        rw [sq]; exact (Nat.sqrt_le (M * gnorm z2)).trans ((Nat.mul_le_mul_left M hz2_info.2.2.1).trans hMN1_le_2X)
      have h2 : ((Nat.sqrt (M * gnorm z2) : ℝ)) ^ 2 ≤ (2 * (X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        have h3 : (2 * (X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 4 * (X : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hXpos.le]; norm_num
        rw [h3]; have h4 : ((Nat.sqrt (M * gnorm z2) : ℝ)) ^ 2 ≤ 2 * (X : ℝ) := by exact_mod_cast h1
        linarith
      nlinarith only [h2, Nat.cast_nonneg (α := ℝ) (Nat.sqrt (M * gnorm z2)), show (0 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) by positivity]
    have h2le : (2 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
      linarith
    dsimp only [Y]; push_cast
    exact max_le h2le (max_le hs1 hs2)
  have hLq_le : Lq ≤ 4 * Real.log (X : ℝ) := by
    have hR_leX : R ≤ (X : ℝ) := by
      rw [hR_eq]
      exact (Real.rpow_le_rpow hM_pos.le hM_le_X (by norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 4000 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]))
    have hY_leX : (Y : ℝ) ≤ 2 * (X : ℝ) :=
      hY_le.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])) (by norm_num))
    have harg : 4 * (Δ : ℝ) * R * (Y : ℝ) ≤ (X : ℝ) ^ (4 : ℕ) := by
      have h32 : (32 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 32 ≤ X)
      have h1 : 4 * (Δ : ℝ) * R * (Y : ℝ) ≤ 4 * (4 * (X : ℝ)) * (X : ℝ) * (2 * (X : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_left hΔ_le (by norm_num : (0 : ℝ) ≤ 4)
        have hb := mul_le_mul ha hR_leX hR_pos.le (by positivity)
        exact mul_le_mul hb hY_leX (by positivity) (by positivity)
      calc 4 * (Δ : ℝ) * R * (Y : ℝ) ≤ 32 * (X : ℝ) ^ 3 := by linarith
        _ ≤ (X : ℝ) * (X : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h32 (by positivity)
        _ = (X : ℝ) ^ (4 : ℕ) := by ring
    calc Lq ≤ Real.log ((X : ℝ) ^ (4 : ℕ)) := Real.log_le_log (by positivity) harg
      _ = 4 * Real.log (X : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hLq_nn : 0 ≤ Lq := by
    refine Real.log_nonneg ?_
    have h1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
    have h2 : (1 : ℝ) ≤ R := by rw [hR_eq]; exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M)) (by norm_num)
    have h3 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (le_max_left 2 _)
    have h12 : (1 : ℝ) ≤ (Δ : ℝ) * R := by nlinarith only [h1, h2]
    nlinarith only [h12, h3]
  have hpref : R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) ≤ 2 * (X : ℝ) ^ (8 / 10000 : ℝ) := by
    have hp1 : R ^ (1001 / 1000 : ℝ) ≤ (X : ℝ) ^ (1001 / 4000000 : ℝ) := by
      rw [hR_eq, ← Real.rpow_mul hM_pos.le, show (1 / 4000 : ℝ) * (1001 / 1000 : ℝ) = 1001 / 4000000 by norm_num]
      exact Real.rpow_le_rpow hM_pos.le hM_le_X (by norm_num)
    have hp2 : (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) ≤ 2 * (X : ℝ) ^ (2 / 4000 : ℝ) := by
      have hR_leX : R ≤ (X : ℝ) := by
        rw [hR_eq]
        exact (Real.rpow_le_rpow hM_pos.le hM_le_X (by norm_num)).trans
          ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 4000 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]))
      have harg : 2 * (Δ : ℝ) * R ≤ 8 * (X : ℝ) ^ (2 : ℕ) := by
        have ha := mul_le_mul (mul_le_mul_of_nonneg_left hΔ_le (by norm_num : (0 : ℝ) ≤ 2)) hR_leX hR_pos.le (by positivity)
        linarith
      calc (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) ≤ (8 * (X : ℝ) ^ (2 : ℕ)) ^ (1 / 4000 : ℝ) :=
              Real.rpow_le_rpow (by positivity) harg (by norm_num)
        _ = (8 : ℝ) ^ (1 / 4000 : ℝ) * ((X : ℝ) ^ (2 : ℕ)) ^ (1 / 4000 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (X : ℝ) ^ (2 / 4000 : ℝ) := by
              have h8 : (8 : ℝ) ^ (1 / 4000 : ℝ) ≤ 2 := by
                have h1 : (8 : ℝ) ^ (1 / 4000 : ℝ) ≤ (8 : ℝ) ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                have h2 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
                  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
                linarith
              rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_mul hXpos.le,
                show ((2 : ℕ) : ℝ) * (1 / 4000 : ℝ) = 2 / 4000 by norm_num]
              exact mul_le_mul_of_nonneg_right h8 (by positivity)
    calc R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ)
        ≤ (X : ℝ) ^ (1001 / 4000000 : ℝ) * (2 * (X : ℝ) ^ (2 / 4000 : ℝ)) :=
            mul_le_mul hp1 hp2 (by positivity) (by positivity)
      _ = 2 * (X : ℝ) ^ ((1001 / 4000000 : ℝ) + 2 / 4000) := by rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.rpow_add hXpos]
      _ ≤ 2 * (X : ℝ) ^ (8 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by norm_num)
  -- Bound the 3 subterms divided by M
  have ht1 : (M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) / (M : ℝ) ≤
      16 * (X : ℝ) ^ (-(1 / 1000 : ℝ)) := by
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hM_pos.ne']
    have hsq : Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) ≤ (N1 : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : (gnorm z1 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hz1_info.2.2.1
      have h2 : (gnorm z2 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hz2_info.2.2.1
      have h1n : (0 : ℝ) ≤ (gnorm z1 : ℝ) := by positivity
      have h2n : (0 : ℝ) ≤ (gnorm z2 : ℝ) := by positivity
      nlinarith only [h1, h2, h1n, h2n]
    have hN12 : (N1 : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast hN1_2N0
    have hKΔ : ((X : ℝ) ^ (2 / 1000 : ℝ) / 2) * ((N0 : ℝ) / (2 * (X : ℝ) ^ (1 / 1000 : ℝ))) ≤ (K : ℝ) * (Δ : ℝ) :=
      mul_le_mul hK_ge hΔ_lo (by positivity) (by positivity)
    have hKΔ_simp : ((X : ℝ) ^ (2 / 1000 : ℝ) / 2) * ((N0 : ℝ) / (2 * (X : ℝ) ^ (1 / 1000 : ℝ))) =
        (N0 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) / 4 := by
      have hpow : (X : ℝ) ^ (2 / 1000 : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ) = (X : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_sub hXpos]; norm_num
      calc ((X : ℝ) ^ (2 / 1000 : ℝ) / 2) * ((N0 : ℝ) / (2 * (X : ℝ) ^ (1 / 1000 : ℝ)))
          = (N0 : ℝ) * ((X : ℝ) ^ (2 / 1000 : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ)) / 4 := by ring
        _ = (N0 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) / 4 := by rw [hpow]
    calc Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ))
        ≤ (2 * (N0 : ℝ)) / ((N0 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) / 4) :=
            div_le_div₀ (by positivity) (hsq.trans hN12) (by positivity) (by linarith)
      _ = 8 * (X : ℝ) ^ (-(1 / 1000 : ℝ)) := by
            rw [Real.rpow_neg hXpos.le]; field_simp [hN0_pos.ne', (show (X : ℝ) ^ (1 / 1000 : ℝ) ≠ 0 by positivity)]; ring
      _ ≤ 16 * (X : ℝ) ^ (-(1 / 1000 : ℝ)) := by linarith [(by positivity : 0 ≤ (X : ℝ) ^ (-(1 / 1000 : ℝ)))]
  have ht2 : (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) / (M : ℝ) ≤
      2048 * (X : ℝ) ^ (-(1 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by
    have hY32 : (Y : ℝ) ^ (3 / 2 : ℝ) ≤ 4 * (X : ℝ) ^ (3 / 4 : ℝ) := by
      calc (Y : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (X : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hY_le (by norm_num)
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 * (X : ℝ) ^ (3 / 4 : ℝ) := by
              have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
                calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 4 := by norm_num
              rw [← Real.rpow_mul hXpos.le, show (1 / 2 : ℝ) * (3 / 2 : ℝ) = 3 / 4 by norm_num]
              exact mul_le_mul_of_nonneg_right h232 (by positivity)
    have hMΔ : (X : ℝ) ^ (999 / 1000 : ℝ) / 4 ≤ (M : ℝ) * (Δ : ℝ) := by
      have hMN0_lo : (X : ℝ) / 2 ≤ (M : ℝ) * (N0 : ℝ) := by
        have h1 : (X : ℝ) - (N0 : ℝ) ≤ (M : ℝ) * (N0 : ℝ) := by
          have : (X : ℝ) < ((M + 1 : ℕ) : ℝ) * (N0 : ℝ) := by
            exact_mod_cast hMN0_lt
          push_cast at this; linarith
        have h2 : (N0 : ℝ) ≤ (X : ℝ) / 2 := by
          have : (X : ℝ) ^ (496 / 1000 : ℝ) ≤ (X : ℝ) / 2 := by
            have h3 : (X : ℝ) ^ (496 / 1000 : ℝ) * (X : ℝ) ^ (504 / 1000 : ℝ) = (X : ℝ) := by
              rw [← Real.rpow_add hXpos]; norm_num
            have h4 : (2 : ℝ) ≤ (X : ℝ) ^ (504 / 1000 : ℝ) := by
              have h4' := he10d.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (4 / 1000 : ℝ) ≤ 504 / 1000))
              linarith only [h4']
            have hnn' : 0 ≤ (X : ℝ) ^ (496 / 1000 : ℝ) := by positivity
            nlinarith only [h3, h4, hnn']
          linarith only [this, hN0_hi]
        linarith only [h1, h2]
      calc (X : ℝ) ^ (999 / 1000 : ℝ) / 4
          = ((X : ℝ) / 2) / (2 * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
              have h1 : (X : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ) = (X : ℝ) ^ (999 / 1000 : ℝ) := by
                conv_lhs => lhs; rw [← Real.rpow_one (X : ℝ)]
                rw [← Real.rpow_sub hXpos]; norm_num
              rw [div_div, show 2 * (2 * (X : ℝ) ^ (1 / 1000 : ℝ)) = (X : ℝ) ^ (1 / 1000 : ℝ) * 4 by ring,
                  ← div_div, h1]
        _ ≤ ((M : ℝ) * (N0 : ℝ)) / (2 * (X : ℝ) ^ (1 / 1000 : ℝ)) :=
              div_le_div_of_nonneg_right hMN0_lo (by positivity)
        _ = (M : ℝ) * ((N0 : ℝ) / (2 * (X : ℝ) ^ (1 / 1000 : ℝ))) := by ring
        _ ≤ (M : ℝ) * (Δ : ℝ) := mul_le_mul_of_nonneg_left hΔ_lo hM_pos.le
    have hLq2 : Lq ^ 2 ≤ 16 * (Real.log (X : ℝ)) ^ 4 := by
      have hl1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [he9]
      have h1 : Lq ^ 2 ≤ (4 * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ hLq_nn hLq_le 2
      have h2 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
      nlinarith only [h1, h2]
    rw [div_div, mul_comm (Δ : ℝ) (M : ℝ)]
    calc (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / ((M : ℝ) * (Δ : ℝ))
        ≤ ((X : ℝ) ^ (2 / 1000 : ℝ) * (4 * (X : ℝ) ^ (3 / 4 : ℝ)) * (16 * (Real.log (X : ℝ)) ^ 4)) /
            ((X : ℝ) ^ (999 / 1000 : ℝ) / 4) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul hK_le hY32 (by positivity) (by positivity)) hLq2 (by positivity) (by positivity))
              (by positivity) hMΔ
      _ = 256 * ((X : ℝ) ^ ((2 / 1000 : ℝ) + 3 / 4) / (X : ℝ) ^ (999 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by
            rw [Real.rpow_add hXpos]; ring
      _ = 256 * (X : ℝ) ^ (-(247 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by
            rw [← Real.rpow_sub hXpos]; norm_num
      _ ≤ 2048 * (X : ℝ) ^ (-(1 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by
            have hle := Real.rpow_le_rpow_of_exponent_le hX1 (show -(247 / 1000 : ℝ) ≤ -(1 / 1000) by norm_num)
            have hnn : 0 ≤ (Real.log (X : ℝ)) ^ 4 := by positivity
            have hnn2 : 0 ≤ (X : ℝ) ^ (-(1 / 1000 : ℝ)) := by positivity
            nlinarith only [hle, hnn, hnn2]
  have ht3 : (K : ℝ) * (Y : ℝ) * Lq ^ 4 / (M : ℝ) ≤
      1024 * (X : ℝ) ^ (-(2 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by
    have hLq4 : Lq ^ 4 ≤ 256 * (Real.log (X : ℝ)) ^ 4 := by
      have := pow_le_pow_left₀ hLq_nn hLq_le 4
      linarith [show (4 * Real.log (X : ℝ)) ^ 4 = 256 * (Real.log (X : ℝ)) ^ 4 by ring]
    calc (K : ℝ) * (Y : ℝ) * Lq ^ 4 / (M : ℝ)
        ≤ ((X : ℝ) ^ (2 / 1000 : ℝ) * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (256 * (Real.log (X : ℝ)) ^ 4)) /
            ((X : ℝ) ^ (504 / 1000 : ℝ) / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul hK_le hY_le (by positivity) (by positivity)) hLq4 (by positivity) (by positivity))
              (by positivity) hM_lo_raw
      _ = 1024 * ((X : ℝ) ^ ((2 / 1000 : ℝ) + 1 / 2) / (X : ℝ) ^ (504 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by
            rw [Real.rpow_add hXpos]; ring
      _ = 1024 * (X : ℝ) ^ (-(2 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by
            rw [← Real.rpow_sub hXpos]; norm_num
  have hrem_p : C2 * R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) *
        ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
          (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) +
          (K : ℝ) * (Y : ℝ) * Lq ^ 4) ≤
      dispDelta * Real.pi * (M : ℝ) * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by
    have hsum3 : ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
          (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) +
          (K : ℝ) * (Y : ℝ) * Lq ^ 4) / (M : ℝ) ≤
        4000 * (X : ℝ) ^ (-(1 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by
      rw [add_div, add_div]
      have h1l : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
      have ht1' : 16 * (X : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ 16 * (X : ℝ) ^ (-(1 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by
        have := mul_le_mul_of_nonneg_left h1l (show 0 ≤ 16 * (X : ℝ) ^ (-(1 / 1000 : ℝ)) by positivity)
        linarith
      have hpow21 : (X : ℝ) ^ (-(2 / 1000 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 1000 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have ht3' : 1024 * (X : ℝ) ^ (-(2 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 ≤
          1024 * (X : ℝ) ^ (-(1 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow21 (by norm_num)) (by positivity)
      have hnn3 : 0 ≤ (X : ℝ) ^ (-(1 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by positivity
      linarith only [ht1, ht1', ht2, ht3, ht3', hnn3]
    have hdivM : C2 * R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) *
          (((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
            (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) +
            (K : ℝ) * (Y : ℝ) * Lq ^ 4) / (M : ℝ)) ≤
        dispDelta * Real.pi * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) := by
      have h1 : C2 * (R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ)) *
            (((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
              (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) +
              (K : ℝ) * (Y : ℝ) * Lq ^ 4) / (M : ℝ)) ≤
          8000 * C2 * (X : ℝ) ^ (-(1 / 5000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by
        have ha := mul_le_mul (mul_le_mul_of_nonneg_left hpref hC2_nn) hsum3 (by positivity) (by positivity)
        have hexp : (X : ℝ) ^ (8 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 1000 : ℝ)) = (X : ℝ) ^ (-(1 / 5000 : ℝ)) := by
          rw [← Real.rpow_add hXpos]; norm_num
        calc _ ≤ (C2 * (2 * (X : ℝ) ^ (8 / 10000 : ℝ))) * (4000 * (X : ℝ) ^ (-(1 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ 4) := ha
          _ = 8000 * C2 * ((X : ℝ) ^ (8 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 1000 : ℝ))) * (Real.log (X : ℝ)) ^ 4 := by ring
          _ = 8000 * C2 * (X : ℝ) ^ (-(1 / 5000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by rw [hexp]
      have hrew : C2 * R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) =
          C2 * (R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ)) := by ring
      rw [hrew]
      refine h1.trans ?_
      rw [show dispDelta * Real.pi * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) = dispDelta * Real.pi * cV ^ 2 / (Real.log (X : ℝ)) ^ 2 by ring, le_div_iff₀ (by positivity)]
      have hcoef : 8000 * C2 / (Real.pi * cV ^ 2) ≤ 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2 := by
        have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnum : 8000 * C2 ≤ 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) * Real.pi := by
          nlinarith only [hpi3, hC0, hC1, hC2, hCavg, hClow]
        have hmul := mul_le_mul_of_nonneg_right hnum (sq_nonneg cV)
        linarith only [hmul]
      have h2 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) by positivity)
      have h3 : 8000 * C2 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) ≤ dispDelta * Real.pi * cV ^ 2 := by
        have hrew1 : 8000 * C2 / (Real.pi * cV ^ 2) * ((Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) =
            (8000 * C2 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) / (Real.pi * cV ^ 2) := by ring
        have hrew2 : 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2 *
            ((Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) =
            (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) *
              (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) := by ring
        rw [hrew1, hrew2] at h2
        have := (div_le_iff₀ (by positivity)).1 (h2.trans he7)
        linarith
      have h4 : 8000 * C2 * (X : ℝ) ^ (-(1 / 5000 : ℝ)) * (Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ 2 =
          8000 * C2 * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) := by
        rw [Real.rpow_neg hXpos.le]; ring
      linarith
    have hmulM := mul_le_mul_of_nonneg_right hdivM hM_pos.le
    have hlhs : C2 * R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) *
          (((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
            (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) +
            (K : ℝ) * (Y : ℝ) * Lq ^ 4) / (M : ℝ)) * (M : ℝ) =
        C2 * R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) *
          ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
            (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) +
            (K : ℝ) * (Y : ℝ) * Lq ^ 4) := by field_simp [hM_pos.ne']
    have hrhs : dispDelta * Real.pi * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) * (M : ℝ) ≤
        dispDelta * Real.pi * (M : ℝ) * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by
      have : dispDelta * Real.pi * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) * (M : ℝ) =
          dispDelta * Real.pi * (M : ℝ) * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hV_ratio_lo (by positivity)
    linarith
  linarith [hraw, hmain_p, hrem_p]

set_option maxHeartbeats 800000 in
private lemma disp_part1b_avg_core (X M z_sieve N0 N1 D_cut : ℕ) (C0 C1 C2 Cavg Clow cV : ℝ)
    (hC0 : 1 ≤ C0) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hCavg : 0 < Cavg) (hClow : 0 < Clow) (hcV : 0 < cV)
    (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hXpos : (0 : ℝ) < (X : ℝ))
    (hM_pos : (0 : ℝ) < (M : ℝ)) (hM_ge_sqrtX : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ))
    (hN01 : N0 < N1) (hN0_lo : (X : ℝ) ^ (7 / 100 : ℝ) ≤ (N0 : ℝ)) (hN1_2N0 : N1 ≤ 2 * N0)
    (hz_ge_half : (M : ℝ) ^ (1 / 112000 : ℝ) / 2 ≤ (z_sieve : ℝ))
    (he4 : 16 * (Real.log (X : ℝ)) ^ 0 / (X : ℝ) ^ (1 / 448000 : ℝ) ≤ dispDelta)
    (he6 : (10 ^ 9 * Cavg / cV ^ 2 + 1) * ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ dispDelta)
    (he7 : (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) ≤ dispDelta)
    (he9 : (1000 : ℝ) ≤ Real.log (X : ℝ)) (hlogX_pos : 0 < Real.log (X : ℝ))
    (hlogN0_lo : (7 / 100 : ℝ) * Real.log (X : ℝ) ≤ Real.log (N0 : ℝ))
    (hZ_lo_N0 : (N0 : ℝ) / (60000 * Real.log (X : ℝ)) ≤ ((oddEvenPrimes N0 N1).card : ℝ))
    (h2gap_le_Z : 2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ) ≤ (1 + 4 * dispDelta) * ((oddEvenPrimes N0 N1).card : ℝ))
    (hV_ratio_lo : cV ^ 2 / (Real.log (X : ℝ)) ^ 2 ≤ sieveV1 z_sieve ^ 2 / sieveV0 z_sieve)
    (hsum_pair : ∑ z1 ∈ oddEvenPrimes N0 N1,
          ∑ z2 ∈ (oddEvenPrimes N0 N1).filter (fun z2 => D_cut < (z1.re * z2.im - z1.im * z2.re).natAbs),
            ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
        Real.pi * (M : ℝ) * (1 + 2 * dispDelta) *
          (∑ z1 ∈ oddEvenPrimes N0 N1, ∑ z2 ∈ (oddEvenPrimes N0 N1).filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
            pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
              pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs) +
        dispDelta * Real.pi * (M : ℝ) * ((oddEvenPrimes N0 N1).card : ℝ) ^ 2 *
          (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve))
    (havg_bd : ∑ z1 ∈ oddEvenPrimes N0 N1, ∑ z2 ∈ (oddEvenPrimes N0 N1).filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
          pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
            pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs ≤
        ((oddEvenPrimes N0 N1).card : ℝ) * (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
          (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * Real.exp (4 / Real.sqrt (z_sieve : ℝ)) +
        Cavg * ((oddEvenPrimes N0 N1).card : ℝ) *
          ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) + (N1 : ℝ) ^ (3 / 4 : ℝ))) :
    ∑ z1 ∈ oddEvenPrimes N0 N1,
        ∑ z2 ∈ (oddEvenPrimes N0 N1).filter (fun z2 => D_cut < (z1.re * z2.im - z1.im * z2.re).natAbs),
          ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
      Real.pi * (M : ℝ) * ((oddEvenPrimes N0 N1).card : ℝ) ^ 2 *
        (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + 20 * dispDelta) := by
  set Z := oddEvenPrimes N0 N1
  have hδ : 0 < dispDelta := dispDelta_pos
  have hV0_pos : 0 < sieveV0 z_sieve := sieveV0_pos z_sieve
  have hV1_pos : 0 < sieveV1 z_sieve := sieveV1_pos z_sieve
  have hlogN0_pos : 0 < Real.log (N0 : ℝ) := by linarith only [he9, hlogN0_lo]
  have hexp_z : Real.exp (4 / Real.sqrt (z_sieve : ℝ)) ≤ 1 + dispDelta := by
    have hz_lo : (X : ℝ) ^ (1 / 224000 : ℝ) / 2 ≤ (z_sieve : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 224000 : ℝ) ≤ (M : ℝ) ^ (1 / 112000 : ℝ) := by
        calc (X : ℝ) ^ (1 / 224000 : ℝ) = ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 112000 : ℝ) := by
                rw [← Real.rpow_mul hXpos.le]; norm_num
          _ ≤ (M : ℝ) ^ (1 / 112000 : ℝ) := Real.rpow_le_rpow (by positivity) hM_ge_sqrtX (by norm_num)
      linarith
    have hsq_lo : (X : ℝ) ^ (1 / 448000 : ℝ) / 2 ≤ Real.sqrt (z_sieve : ℝ) := by
      calc (X : ℝ) ^ (1 / 448000 : ℝ) / 2
          ≤ (X : ℝ) ^ (1 / 448000 : ℝ) / Real.sqrt 2 :=
              div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by norm_num)) (by rw [Real.sqrt_le_iff]; norm_num)
        _ = Real.sqrt ((X : ℝ) ^ (1 / 224000 : ℝ) / 2) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow ((X : ℝ) ^ _), ← Real.rpow_mul hXpos.le]; norm_num
        _ ≤ Real.sqrt (z_sieve : ℝ) := Real.sqrt_le_sqrt hz_lo
    have h4sq : 4 / Real.sqrt (z_sieve : ℝ) ≤ dispDelta / 2 := by
      calc 4 / Real.sqrt (z_sieve : ℝ)
          ≤ 4 / ((X : ℝ) ^ (1 / 448000 : ℝ) / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_lo
        _ = 8 / (X : ℝ) ^ (1 / 448000 : ℝ) := by ring
        _ = (16 * (Real.log (X : ℝ)) ^ 0 / (X : ℝ) ^ (1 / 448000 : ℝ)) / 2 := by ring
        _ ≤ dispDelta / 2 := div_le_div_of_nonneg_right he4 (by norm_num)
    have hle_half : 4 / Real.sqrt (z_sieve : ℝ) ≤ 1 / 2 := h4sq.trans (by unfold dispDelta; norm_num)
    exact (exp_le_one_add_two_mul (by positivity) hle_half).trans (by linarith)
  have havg_rem : Cavg * (Z.card : ℝ) * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) + (N1 : ℝ) ^ (3 / 4 : ℝ)) ≤
      2 * dispDelta * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by
    have hN1_leZ : (N1 : ℝ) ≤ 120000 * (Z.card : ℝ) * Real.log (X : ℝ) := by
      have h1 : (N0 : ℝ) ≤ 60000 * (Z.card : ℝ) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ (by positivity)).1 hZ_lo_N0; linarith
      have h2 : (N1 : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast hN1_2N0
      linarith
    have hpartA : Cavg * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ)) ≤
        dispDelta * (Z.card : ℝ) * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) := by
      have h1 : 1 / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) ≤
          1 / ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (9 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow (by positivity) hlogN0_lo (by norm_num))
      have h2 : (Real.log (X : ℝ)) ^ 3 / ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (9 / 2 : ℝ) ≤
          (100 / 7 : ℝ) ^ 3 * ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(3 / 2 : ℝ)) := by
        have hrew : (Real.log (X : ℝ)) ^ 3 = (100 / 7 : ℝ) ^ 3 * ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (3 : ℝ) := by
          rw [Real.rpow_ofNat]; ring
        rw [hrew, mul_div_assoc, ← Real.rpow_sub (by positivity)]
        norm_num
      have hstep : Cavg * (120000 * Real.log (X : ℝ)) / ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (9 / 2 : ℝ) ≤
          dispDelta * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) := by
        rw [show dispDelta * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) = dispDelta * cV ^ 2 / (Real.log (X : ℝ)) ^ 2 by ring, le_div_iff₀ (by positivity)]
        have hlhs_eq : Cavg * (120000 * Real.log (X : ℝ)) / ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (9 / 2 : ℝ) *
            (Real.log (X : ℝ)) ^ 2 =
            120000 * Cavg * ((Real.log (X : ℝ)) ^ 3 / ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (9 / 2 : ℝ)) := by ring
        rw [hlhs_eq]
        have hcoef : 120000 * Cavg * (100 / 7 : ℝ) ^ 3 / cV ^ 2 ≤
            10 ^ 9 * Cavg / cV ^ 2 + 1 := by
          have h35 : (120000 : ℝ) * (100 / 7 : ℝ) ^ 3 ≤ 10 ^ 9 := by norm_num
          have h1 : 120000 * Cavg * (100 / 7 : ℝ) ^ 3 / cV ^ 2 ≤ 10 ^ 9 * Cavg / cV ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith only [h35, hCavg]
          linarith
        have h3 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(3 / 2 : ℝ)) by positivity)
        have h4 := h3.trans he6
        have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ cV ^ 2 by positivity)
        have hcancel : 120000 * Cavg * (100 / 7 : ℝ) ^ 3 / cV ^ 2 *
            ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(3 / 2 : ℝ)) * cV ^ 2 =
            120000 * Cavg * ((100 / 7 : ℝ) ^ 3 * ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(3 / 2 : ℝ))) := by
          field_simp [hcV.ne']
        have h6 : 120000 * Cavg * ((Real.log (X : ℝ)) ^ 3 / ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (9 / 2 : ℝ)) ≤
            120000 * Cavg * ((100 / 7 : ℝ) ^ 3 * ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      calc Cavg * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ))
          ≤ Cavg * ((120000 * (Z.card : ℝ) * Real.log (X : ℝ)) / ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (9 / 2 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hCavg.le
              rw [div_eq_mul_inv, div_eq_mul_inv]
              have h1_inv : ((Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ))⁻¹ ≤ (((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (9 / 2 : ℝ))⁻¹ := by
                simpa only [one_div] using h1
              exact mul_le_mul hN1_leZ h1_inv (inv_nonneg.2 (Real.rpow_nonneg hlogN0_pos.le _))
                (show (0 : ℝ) ≤ 120000 * (Z.card : ℝ) * Real.log (X : ℝ) by positivity)
        _ = (Z.card : ℝ) * (Cavg * (120000 * Real.log (X : ℝ)) / ((7 / 100 : ℝ) * Real.log (X : ℝ)) ^ (9 / 2 : ℝ)) := by ring
        _ ≤ (Z.card : ℝ) * (dispDelta * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = dispDelta * (Z.card : ℝ) * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) := by ring
    have hpartB : Cavg * (N1 : ℝ) ^ (3 / 4 : ℝ) ≤ dispDelta * (Z.card : ℝ) * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) := by
      have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast (by omega : 0 < N1)
      have hN1_lo : (X : ℝ) ^ (7 / 100 : ℝ) ≤ (N1 : ℝ) := hN0_lo.trans (by exact_mod_cast hN01.le)
      have hrew : (N1 : ℝ) ^ (3 / 4 : ℝ) = (N1 : ℝ) * (N1 : ℝ) ^ (-(1 / 4 : ℝ)) := by
        conv_rhs => lhs; rw [← Real.rpow_one (N1 : ℝ)]
        rw [← Real.rpow_add hN1_pos]; norm_num
      have hpow : (N1 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 5000 : ℝ)) := by
        calc (N1 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((X : ℝ) ^ (7 / 100 : ℝ)) ^ (-(1 / 4 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hN1_lo (by norm_num)
          _ = (X : ℝ) ^ (-(7 / 400 : ℝ)) := by rw [← Real.rpow_mul hXpos.le]; norm_num
          _ ≤ (X : ℝ) ^ (-(1 / 5000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hlog36 : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ)) ^ 6 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      rw [hrew]
      have h1 : Cavg * ((N1 : ℝ) * (N1 : ℝ) ^ (-(1 / 4 : ℝ))) ≤
          (Z.card : ℝ) * (120000 * Cavg * Real.log (X : ℝ) * (X : ℝ) ^ (-(1 / 5000 : ℝ))) := by
        have := mul_le_mul hN1_leZ hpow (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left this hCavg.le
        linarith
      refine h1.trans ?_
      have hstep : 120000 * Cavg * Real.log (X : ℝ) * (X : ℝ) ^ (-(1 / 5000 : ℝ)) ≤
          dispDelta * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) := by
        rw [show dispDelta * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) = dispDelta * cV ^ 2 / (Real.log (X : ℝ)) ^ 2 by ring, le_div_iff₀ (by positivity)]
        have hl : 120000 * Cavg * Real.log (X : ℝ) * (X : ℝ) ^ (-(1 / 5000 : ℝ)) * (Real.log (X : ℝ)) ^ 2 =
            120000 * Cavg * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 5000 : ℝ) := by
          rw [Real.rpow_neg hXpos.le]; ring
        rw [hl]
        have hcoef : 120000 * Cavg ≤ 10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) := by
          linarith only [hC0, hC1, hC2, hCavg, hClow]
        have hcancel : (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2 *
            (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) * cV ^ 2 =
            10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) * (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ) := by
          field_simp [hcV.ne']
        have h2 : 120000 * Cavg * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ (1 / 5000 : ℝ) ≤
            (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2 *
              (Real.log (X : ℝ)) ^ 6 / (X : ℝ) ^ (1 / 5000 : ℝ)) * cV ^ 2 := by
          rw [hcancel]
          exact div_le_div_of_nonneg_right (mul_le_mul hcoef hlog36 (by positivity) (by positivity)) (by positivity)
        exact h2.trans (mul_le_mul_of_nonneg_right he7 (by positivity))
      have := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (Z.card : ℝ))
      linarith
    have htot : Cavg * (Z.card : ℝ) * ((N1 : ℝ) / (Real.log (N0 : ℝ)) ^ (9 / 2 : ℝ) + (N1 : ℝ) ^ (3 / 4 : ℝ)) ≤
        2 * dispDelta * (Z.card : ℝ) ^ 2 * (cV ^ 2 / (Real.log (X : ℝ)) ^ 2) := by
      have := mul_le_mul_of_nonneg_left (add_le_add hpartA hpartB) (by positivity : 0 ≤ (Z.card : ℝ))
      linarith
    exact htot.trans (mul_le_mul_of_nonneg_left hV_ratio_lo (by positivity))
  have havg_comb : ∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
        pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
          pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs ≤
      (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + 8 * dispDelta) := by
    have hmain1 : (Z.card : ℝ) * (2 * ((N1 - N0 : ℕ) : ℝ) / Real.log (N0 : ℝ)) *
          (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * Real.exp (4 / Real.sqrt (z_sieve : ℝ)) ≤
        (Z.card : ℝ) * ((1 + 4 * dispDelta) * (Z.card : ℝ)) * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + dispDelta) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2gap_le_Z (by positivity)) (by positivity))
        hexp_z (Real.exp_pos _).le (by positivity)
    have hprod : (1 + 4 * dispDelta) * (1 + dispDelta) + 2 * dispDelta ≤ 1 + 8 * dispDelta := dispDelta_prod2
    have hnn : 0 ≤ (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by positivity
    calc _ ≤ (Z.card : ℝ) * ((1 + 4 * dispDelta) * (Z.card : ℝ)) * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + dispDelta) +
            2 * dispDelta * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by linarith [havg_bd, hmain1, havg_rem]
      _ = (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * ((1 + 4 * dispDelta) * (1 + dispDelta) + 2 * dispDelta) := by ring
      _ ≤ (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + 8 * dispDelta) :=
            mul_le_mul_of_nonneg_left hprod hnn
  have hprod2 : (1 + 2 * dispDelta) * (1 + 8 * dispDelta) + dispDelta ≤ 1 + 20 * dispDelta := dispDelta_prod3
  have hnn : 0 ≤ Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by positivity
  calc _ ≤ Real.pi * (M : ℝ) * (1 + 2 * dispDelta) * ((Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + 8 * dispDelta)) +
          dispDelta * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by
            have := mul_le_mul_of_nonneg_left havg_comb (show 0 ≤ Real.pi * (M : ℝ) * (1 + 2 * dispDelta) by positivity)
            linarith [hsum_pair]
    _ = Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) *
          ((1 + 2 * dispDelta) * (1 + 8 * dispDelta) + dispDelta) := by ring
    _ ≤ Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + 20 * dispDelta) :=
          mul_le_mul_of_nonneg_left hprod2 hnn
-- Combine all three terms of the dispersion!

set_option maxHeartbeats 1600000 in
/-- **Single-Box Dispersion Bound (`dispersion_siftedBall`)**:
Combines `siftedBall_card_upper`, `siftedBall_single_z_lower`, `siftedBall_pair_upper`,
`card_gBall_det_abs_le`, `pair_sum_avg_bound`, and `oddEvenPrimes_card_lower` at `s ≥ 28`. -/
theorem dispersion_siftedBall :
    ∃ X_disp : ℕ, 10000 ≤ X_disp ∧ ∀ (X N0 N1 : ℕ),
      X_disp ≤ X →
      (X : ℝ) ^ (7 / 100 : ℝ) ≤ (N0 : ℝ) →
      (N0 : ℝ) ≤ (X : ℝ) ^ (496 / 1000 : ℝ) →
      N0 < N1 →
      N0 / 50000 ≤ N1 - N0 →
      N1 ≤ N0 + N0 / 50000 + 2 →
      let M := X / N0
      let z_sieve := max 5 ⌊(M : ℝ) ^ (1 / 112000 : ℝ)⌋₊
      let Z := oddEvenPrimes N0 N1
      let μ := 2 * sieveV1 z_sieve / sieveV0 z_sieve
      (∑ w ∈ siftedBall M z_sieve,
          ((∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - μ * (Z.card : ℝ)) ^ 2 ≤
        (1 / (10 : ℝ) ^ 26) * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 *
          (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve)) ∧
      (((siftedBall M z_sieve).card : ℝ) ≤ 2 * Real.pi * (M : ℝ) * sieveV0 z_sieve) ∧
      (sieveV0 z_sieve ≤ 6 / Real.log (z_sieve : ℝ)) ∧
      ((M : ℝ) ^ (1 / 112000 : ℝ) / 2 ≤ (z_sieve : ℝ)) ∧
      (z_sieve ≤ ⌊(X : ℝ) ^ (8 / 100 : ℝ)⌋₊) := by
  obtain ⟨C0, hC0, hcard_up⟩ := siftedBall_card_upper
  obtain ⟨C1, hC1, hsing_lo⟩ := siftedBall_single_z_lower
  obtain ⟨C2, hC2, hpair_up⟩ := siftedBall_pair_upper
  obtain ⟨Cavg, hCavg, N_min, hNmin, havg⟩ := pair_sum_avg_bound
  obtain ⟨Clow, hClow, hZ_lo⟩ := oddEvenPrimes_card_lower
  obtain ⟨cV, hcV, hV_bd⟩ := sieveV_bounds
  obtain ⟨z_min, hz_min, hV0_up⟩ := sieveProdB_upper
  have hδ : 0 < dispDelta := dispDelta_pos
  -- Collect all eventual threshold conditions on X : ℝ
  have hE1 : ∀ᶠ x : ℝ in atTop,
      (max 400000 (max (N_min : ℝ) (z_min : ℝ))) ≤ x ^ (7 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 100)).eventually (eventually_ge_atTop _)
  have hE2 : ∀ᶠ x : ℝ in atTop,
      (max 200 (2 * (z_min : ℝ))) ≤ (x ^ (1 / 2 : ℝ)) ^ (1 / 112000 : ℝ) := by
    have h := tendsto_rpow_atTop (show (0 : ℝ) < (1 / 2 : ℝ) * (1 / 112000 : ℝ) by norm_num)
    filter_upwards [h.eventually (eventually_ge_atTop (max 200 (2 * (z_min : ℝ)))), eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rwa [← Real.rpow_mul (by linarith)]
  have hE3 : ∀ᶠ x : ℝ in atTop,
      (C0 + C1 + C2 + 1) * ((1 / 10000 : ℝ) * Real.log x) ^ (-(1 / 10 : ℝ)) ≤ dispDelta :=
    rpow_neg_log_eventually_lt (C0 + C1 + C2 + 1) dispDelta (by positivity) hδ (1 / 10000) (1 / 10) (by norm_num) (by norm_num)
  have hE4 : ∀ᶠ x : ℝ in atTop,
      16 * (Real.log x) ^ 0 / x ^ (1 / 448000 : ℝ) ≤ dispDelta :=
    log_pow_div_rpow_eventually_lt 16 dispDelta (by norm_num) hδ 0 (1 / 448000) (by norm_num)
  have hE5 : ∀ᶠ x : ℝ in atTop,
      (1 : ℝ) * ((7 / 100 : ℝ) * Real.log x) ^ (-(1 : ℝ)) ≤ dispDelta :=
    rpow_neg_log_eventually_lt 1 dispDelta (by norm_num) hδ (7 / 100) 1 (by norm_num) (by norm_num)
  have hE6 : ∀ᶠ x : ℝ in atTop,
      (10 ^ 9 * Cavg / cV ^ 2 + 1) * ((7 / 100 : ℝ) * Real.log x) ^ (-(3 / 2 : ℝ)) ≤ dispDelta :=
    rpow_neg_log_eventually_lt (10 ^ 9 * Cavg / cV ^ 2 + 1) dispDelta (by positivity) hδ (7 / 100) (3 / 2) (by norm_num) (by norm_num)
  have hE7 : ∀ᶠ x : ℝ in atTop,
      (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) * (Real.log x) ^ 6 / x ^ (1 / 5000 : ℝ) ≤ dispDelta :=
    log_pow_div_rpow_eventually_lt (10 ^ 8 * (C0 + C1 + C2 + Cavg + Clow + 1) / cV ^ 2) dispDelta (by positivity) hδ 6 (1 / 5000) (by norm_num)
  have hE8 : ∀ᶠ x : ℝ in atTop,
      (10 ^ 6 * (Clow + 1)) * ((7 / 100 : ℝ) * Real.log x) ^ (-(15 : ℝ)) ≤ dispDelta :=
    rpow_neg_log_eventually_lt (10 ^ 6 * (Clow + 1)) dispDelta (by positivity) hδ (7 / 100) 15 (by norm_num) (by norm_num)
  have hE9 : ∀ᶠ x : ℝ in atTop, (1000 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1000 : ℝ))
  have hE10 : ∀ᶠ x : ℝ in atTop, x ^ (1 / 4000 : ℝ) ≤ x ^ (7 / 100 : ℝ) ∧
      x ^ (1 / 112000 : ℝ) + 2 ≤ x ^ (8 / 100 : ℝ) ∧
      (4 : ℝ) ≤ x ^ (1 / 1000 : ℝ) ∧ (4 : ℝ) ≤ x ^ (4 / 1000 : ℝ) := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (eventually_ge_atTop (4 : ℝ))
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 100)).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [h1, h2, eventually_ge_atTop (10000 : ℝ)] with x hx1 hx2 hx10
    have hx_ge1 : (1 : ℝ) ≤ x := by linarith
    refine ⟨Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num), ?_, hx1, ?_⟩
    · have ha : x ^ (1 / 112000 : ℝ) ≤ x ^ (7 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
      have hb : x ^ (7 / 100 : ℝ) * x ^ (1 / 100 : ℝ) = x ^ (8 / 100 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hc : (2 : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hx_ge1 (show (1 / 1000 : ℝ) ≤ 1 / 100 by norm_num)
        linarith
      nlinarith
    · exact hx1.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num))
  have hAll := hE1.and (hE2.and (hE3.and (hE4.and (hE5.and (hE6.and (hE7.and (hE8.and (hE9.and hE10))))))))
  rw [Filter.eventually_atTop] at hAll
  obtain ⟨X_thr, hX_thr⟩ := hAll
  let X_disp : ℕ := max 100000 ⌈X_thr⌉₊
  refine ⟨X_disp, by dsimp [X_disp]; omega, fun X N0 N1 hX hN0_lo hN0_hi hN01 hgap_lo hgap_hi => ?_⟩
  intro M z_sieve Z μ
  have hX_ge : X_thr ≤ (X : ℝ) := (Nat.le_ceil X_thr).trans (by exact_mod_cast (le_max_right 100000 ⌈X_thr⌉₊).trans hX)
  have hX100k : 100000 ≤ X := (le_max_left 100000 ⌈X_thr⌉₊).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  obtain ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10a, he10b, he10c, he10d⟩ := hX_thr (X : ℝ) hX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  -- Basic bounds on N0, N1, M, z_sieve, R, s
  have hN0_200k : 400000 ≤ N0 := by
    have : (400000 : ℝ) ≤ (N0 : ℝ) := (le_max_left _ _).trans (he1.trans hN0_lo)
    exact_mod_cast this
  have hN0_min : N_min ≤ N0 := by
    have : (N_min : ℝ) ≤ (N0 : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans (he1.trans hN0_lo)
    exact_mod_cast this
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (by omega : 0 < N0)
  have hN1_2N0 : N1 ≤ 2 * N0 := by omega
  have hN1_le_2X : (N1 : ℝ) ≤ 2 * (X : ℝ) ^ (496 / 1000 : ℝ) := by
    have : (N1 : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast hN1_2N0
    linarith
  have hM_lo_raw : (X : ℝ) ^ (504 / 1000 : ℝ) / 2 ≤ (M : ℝ) := by
    have hdiv : (X : ℝ) / (N0 : ℝ) - 1 ≤ (M : ℝ) := by
      have h1 : (X : ℝ) < ((M + 1 : ℕ) : ℝ) * (N0 : ℝ) := by
        rw [mul_comm]
        exact_mod_cast Nat.lt_mul_div_succ X (by omega : 0 < N0)
      push_cast at h1
      rw [sub_le_iff_le_add, div_le_iff₀ hN0_pos]; linarith
    have hxn : (X : ℝ) ^ (504 / 1000 : ℝ) ≤ (X : ℝ) / (N0 : ℝ) := by
      rw [le_div_iff₀ hN0_pos]
      calc (X : ℝ) ^ (504 / 1000 : ℝ) * (N0 : ℝ)
          ≤ (X : ℝ) ^ (504 / 1000 : ℝ) * (X : ℝ) ^ (496 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_left hN0_hi (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    have hge4 : (4 : ℝ) ≤ (X : ℝ) ^ (504 / 1000 : ℝ) :=
      he10d.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    linarith
  have hM_ge_sqrtX : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (4 / 1000 : ℝ) = (X : ℝ) ^ (504 / 1000 : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    nlinarith
  have hM_le_X : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X N0
  have hM_16 : 16 ≤ M := by
    have h4 : (16 : ℝ) ≤ (M : ℝ) := by
      have : (16 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (16 : ℝ) = (256 : ℝ) ^ (1 / 2 : ℝ) by norm_num]
        exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (by omega : 256 ≤ X)) (by norm_num)
      linarith
    exact_mod_cast h4
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMN1_le_2X : M * N1 ≤ 2 * X := by
    have hMN0 : M * N0 ≤ X := Nat.div_mul_le_self X N0
    have h1 : M * N1 ≤ M * (2 * N0) := Nat.mul_le_mul_left M hN1_2N0
    nlinarith
  have hz_pow_ge : max 200 (2 * (z_min : ℝ)) ≤ (M : ℝ) ^ (1 / 112000 : ℝ) :=
    he2.trans (Real.rpow_le_rpow (by positivity) hM_ge_sqrtX (by norm_num))
  have hz_eq_fl : z_sieve = ⌊(M : ℝ) ^ (1 / 112000 : ℝ)⌋₊ := by
    dsimp only [z_sieve]
    refine max_eq_right (Nat.le_floor ?_)
    have : (200 : ℝ) ≤ (M : ℝ) ^ (1 / 112000 : ℝ) := (le_max_left _ _).trans hz_pow_ge
    linarith
  have hz_ge_half : (M : ℝ) ^ (1 / 112000 : ℝ) / 2 ≤ (z_sieve : ℝ) := by
    rw [hz_eq_fl]
    have h1 := Nat.lt_floor_add_one ((M : ℝ) ^ (1 / 112000 : ℝ))
    have h2 : (200 : ℝ) ≤ (M : ℝ) ^ (1 / 112000 : ℝ) := (le_max_left _ _).trans hz_pow_ge
    linarith
  have hz_le_pow : (z_sieve : ℝ) ≤ (M : ℝ) ^ (1 / 112000 : ℝ) := by
    rw [hz_eq_fl]; exact Nat.floor_le (by positivity)
  have hz_ge_zmin : z_min ≤ z_sieve := by
    have : (z_min : ℝ) ≤ (z_sieve : ℝ) := by
      have h1 : 2 * (z_min : ℝ) ≤ (M : ℝ) ^ (1 / 112000 : ℝ) := (le_max_right _ _).trans hz_pow_ge
      linarith
    exact_mod_cast this
  have hz_ge_100 : 100 ≤ z_sieve := by
    have h1 : (200 : ℝ) ≤ (M : ℝ) ^ (1 / 112000 : ℝ) := (le_max_left _ _).trans hz_pow_ge
    have : (100 : ℝ) ≤ (z_sieve : ℝ) := by linarith
    exact_mod_cast this
  have hz_le_z0 : z_sieve ≤ ⌊(X : ℝ) ^ (8 / 100 : ℝ)⌋₊ := by
    rw [hz_eq_fl]
    exact Nat.floor_mono (le_trans (Real.rpow_le_rpow hM_pos.le hM_le_X (by norm_num)) (by linarith))
  have hV0_info := hV0_up z_sieve hz_ge_zmin
  have hV0_pos : 0 < sieveV0 z_sieve := sieveV0_pos z_sieve
  have hV1_pos : 0 < sieveV1 z_sieve := sieveV1_pos z_sieve
  have hV_info := hV_bd z_sieve (by omega)
  have hV1_div_V0_le : sieveV1 z_sieve / sieveV0 z_sieve ≤ 3 / 2 := by
    have h1 : sieveV1 z_sieve / sieveV0 z_sieve ≤ partialBias z_sieve := by
      rw [sieveV1_eq_sieveProdA, ← partialBias_mul_sieveProdB, div_le_iff₀ hV0_pos]
      exact mul_le_mul_of_nonneg_left (sieveProdB_le_sieveV0 z_sieve) (by linarith [(partialBias_bounds z_sieve).1])
    exact h1.trans (partialBias_bounds z_sieve).2
  have hμ_le : μ ≤ 3 := by dsimp only [μ]; rw [mul_div_assoc]; linarith only [hV1_div_V0_le]
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  -- R = M^{1/4000} and s = log R / log z_sieve ≥ 28
  set R : ℝ := (M : ℝ) ^ (1 / 4000 : ℝ)
  have hR_pos : 0 < R := by positivity
  have hzR : (z_sieve : ℝ) ≤ R := hz_le_pow.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M)) (by norm_num))
  have hRN0 : R ≤ (N0 : ℝ) :=
    (Real.rpow_le_rpow hM_pos.le hM_le_X (by norm_num)).trans (he10a.trans hN0_lo)
  have hlogM_lo : Real.log (X : ℝ) / 2 ≤ Real.log (M : ℝ) := by
    have := Real.log_le_log (by positivity) hM_ge_sqrtX
    rw [Real.log_rpow hXpos] at this; linarith
  have hlogR_eq : Real.log R = (1 / 4000 : ℝ) * Real.log (M : ℝ) := Real.log_rpow hM_pos _
  have hlogR_lo : (1 / 10000 : ℝ) * Real.log (X : ℝ) ≤ Real.log R := by linarith
  have hlogR_pos : 0 < Real.log R := by linarith
  have hlogz_pos : 0 < Real.log (z_sieve : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z_sieve))
  have hlogz_le : Real.log (z_sieve : ℝ) ≤ (1 / 112000 : ℝ) * Real.log (M : ℝ) := by
    calc Real.log (z_sieve : ℝ) ≤ Real.log ((M : ℝ) ^ (1 / 112000 : ℝ)) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < z_sieve)) hz_le_pow
      _ = (1 / 112000 : ℝ) * Real.log (M : ℝ) := Real.log_rpow hM_pos _
  have hlogz_le_X : Real.log (z_sieve : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < z_sieve))
      (hz_le_pow.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M)) (by norm_num : (1 / 112000 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]; exact hM_le_X)))
  set s : ℝ := Real.log R / Real.log (z_sieve : ℝ)
  have hs28 : (28 : ℝ) ≤ s := by
    dsimp only [s]; rw [le_div_iff₀ hlogz_pos]; linarith
  have hPhi_le : sievePhi s ≤ dispDelta := sievePhi_le_of_ge_28 hs28
  have hPsi_le : sievePsi s ≤ dispDelta := sievePsi_le_of_ge_28 hs28
  have hHP_le1 : sieveHPlus s ≤ 1 := by
    have h1 : sieveHPlus s = Real.exp (-s) := by unfold sieveHPlus; exact if_neg (by linarith only [hs28])
    rw [h1]; exact Real.exp_le_one_iff.2 (by linarith only [hs28])
  have hHM_le1 : sieveHMinus s ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hs28])
  have hlogR_err : (C0 + C1 + C2 + 1) * (Real.log R) ^ (-(1 / 10 : ℝ)) ≤ dispDelta := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) he3
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hlogR_lo (by norm_num)
  have hV_ratio_lo : cV ^ 2 / (Real.log (X : ℝ)) ^ 2 ≤ sieveV1 z_sieve ^ 2 / sieveV0 z_sieve := by
    have h1 : cV / Real.log (X : ℝ) ≤ sieveV1 z_sieve :=
      (div_le_div_of_nonneg_left hcV.le hlogz_pos hlogz_le_X).trans hV_info.2.1
    calc cV ^ 2 / (Real.log (X : ℝ)) ^ 2 = (cV / Real.log (X : ℝ)) ^ 2 / 1 := by ring
      _ ≤ sieveV1 z_sieve ^ 2 / sieveV0 z_sieve :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2) hV0_pos hV_info.2.2.1
  have hV0_lo_X : cV / Real.log (X : ℝ) ≤ sieveV0 z_sieve :=
    (div_le_div_of_nonneg_left hcV.le hlogz_pos hlogz_le_X).trans hV_info.1
  -- Lower bound on |Z| and comparison 2(N1-N0)/log N0 ≤ (1 + 4δ)|Z|
  have hlogN0_lo : (7 / 100 : ℝ) * Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) := by
    have := Real.log_le_log (by positivity) hN0_lo
    rwa [Real.log_rpow hXpos] at this
  have hlogN0_pos : 0 < Real.log (N0 : ℝ) := by linarith
  have hlogN1_le_X : Real.log (N1 : ℝ) ≤ Real.log (X : ℝ) := by
    refine Real.log_le_log (by exact_mod_cast (by omega : 0 < N1)) ?_
    calc (N1 : ℝ) ≤ 2 * (X : ℝ) ^ (496 / 1000 : ℝ) := hN1_le_2X
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
            have h1 : (X : ℝ) ^ (496 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
            have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
              have : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
                he10d.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
              linarith
            nlinarith only [h1, h2]
      _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  have hlogN1_pos : 0 < Real.log (N1 : ℝ) :=
    lt_of_lt_of_le hlogN0_pos (Real.log_le_log hN0_pos (by exact_mod_cast hN01.le))
  have hgap_R : (N0 : ℝ) / 60000 ≤ ((N1 - N0 : ℕ) : ℝ) := by
    have h1 : (N0 / 50000 : ℕ) ≤ N1 - N0 := hgap_lo
    have h2 : (N0 : ℝ) / 50000 - 1 ≤ ((N0 / 50000 : ℕ) : ℝ) := by
      have : (N0 : ℝ) < (((N0 / 50000) + 1 : ℕ) : ℝ) * 50000 := by
        rw [mul_comm]
        exact_mod_cast Nat.lt_mul_div_succ N0 (by norm_num : 0 < 50000)
      push_cast at this; linarith
    have h3 : (400000 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0_200k
    have h4 : ((N0 / 50000 : ℕ) : ℝ) ≤ ((N1 - N0 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hZ_lo_raw := hZ_lo N0 N1 (by omega) hN01
  obtain ⟨h2gap_le_Z, hZ_lo_N0⟩ := disp_setup_Z X N0 N1 C0 C1 C2 Cavg Clow cV
    hC0 hC1 hC2 hCavg hClow hcV hV_bd hX1 hXpos hN0_lo hN0_pos hN01 hN1_2N0
    hlogN0_lo hlogN0_pos hlogN1_le_X hlogN1_pos hgap_R he5 he7 he8 he9 hZ_lo_raw
  have hZ_pos : (0 : ℝ) < (Z.card : ℝ) := lt_of_lt_of_le (by positivity) hZ_lo_N0
  -- Helper bound: any C_err * (log X)^6 / X^{1/5000} ≤ dispDelta (for C_err ≤ 10^8 * (C0+C1+C2+Cavg+Clow+1) / cV^2)
  have hcV_le2 : cV ≤ 2 := by
    have h5 := hV_bd 5 le_rfl
    have hdiv : cV / Real.log (5 : ℝ) ≤ 1 := by
      simpa using h5.1.trans h5.2.2.1
    have hl5_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
    rw [div_le_iff₀ hl5_pos] at hdiv
    have hl5_le : Real.log (5 : ℝ) ≤ 2 := by
      calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) (by
            have h1 := Real.exp_one_gt_d9
            rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
            nlinarith only [h1])
        _ = 2 := Real.log_exp 2
    linarith only [hdiv, hl5_le]
  -- Term 3 (Case 0: siftedBall_card_upper)
  -- Term 3 (Case 0: siftedBall_card_upper)
  have hB_up_tight : ((siftedBall M z_sieve).card : ℝ) ≤
      (Real.pi * (M : ℝ) / 4) * sieveV0 z_sieve * (1 + 3 * dispDelta) :=
    disp_term3_core X M z_sieve C0 C1 C2 Cavg Clow cV R
      hC0 hC1 hC2 hCavg hClow hcV hcV_le2 hX1 hXpos hM_pos hM_ge_sqrtX he7 he9 hlogX_pos
      rfl hV0_lo_X hPhi_le hHP_le1 hlogR_err (hcard_up M z_sieve R hM_16 (by omega) hzR)
  have hB_up_2pi : ((siftedBall M z_sieve).card : ℝ) ≤ 2 * Real.pi * (M : ℝ) * sieveV0 z_sieve := by
    have h1 : (1 + 3 * dispDelta) / 4 ≤ 2 := dispDelta_div4_le2
    have hnn : 0 ≤ Real.pi * (M : ℝ) * sieveV0 z_sieve := by positivity
    nlinarith only [hB_up_tight, h1, hnn]
  have hTerm3 : μ ^ 2 * (Z.card : ℝ) ^ 2 * ((siftedBall M z_sieve).card : ℝ) ≤
      Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + 3 * dispDelta) := by
    have hmul := mul_le_mul_of_nonneg_left hB_up_tight (show 0 ≤ μ ^ 2 * (Z.card : ℝ) ^ 2 by positivity)
    have hrew : μ ^ 2 * (Z.card : ℝ) ^ 2 * ((Real.pi * (M : ℝ) / 4) * sieveV0 z_sieve * (1 + 3 * dispDelta)) =
        Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + 3 * dispDelta) := by
      dsimp only [μ]; field_simp [hV0_pos.ne']; ring
    linarith only [hmul, hrew]
  -- Term 2 (Case 1: siftedBall_single_z_lower)
  have hTerm2 : (Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve * (Z.card : ℝ) * (1 - 3 * dispDelta) ≤
      ∑ z ∈ Z, ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z).re.natAbs := by
    have hpt : ∀ z ∈ Z, (Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve * (1 - 3 * dispDelta) ≤
        ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z).re.natAbs := fun z hz =>
      disp_term2_core X M z_sieve N0 N1 C0 C1 C2 Cavg Clow cV R z
        hC0 hC1 hC2 hCavg hClow hcV hcV_le2 hX1 hXpos hM_16 hM_pos hM_lo_raw hM_ge_sqrtX hM_le_X hMN1_le_2X
        he7 he9 hlogX_pos hlogz_pos hlogz_le_X hV_info rfl hPsi_le hHM_le1 hlogR_err hz
        (hsing_lo M z_sieve N0 N1 R z hM_16 (by omega) hzR hRN0 hz)
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    linarith only [hsum, show (Z.card : ℝ) * ((Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve * (1 - 3 * dispDelta)) =
      (Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve * (Z.card : ℝ) * (1 - 3 * dispDelta) by ring]
  set D_cut : ℕ := ⌊(N0 : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ)⌋₊
  set K : ℕ := ⌊(X : ℝ) ^ (2 / 1000 : ℝ)⌋₊
  have hD_cut_ge : (N0 : ℝ) / (2 * (X : ℝ) ^ (1 / 1000 : ℝ)) ≤ (D_cut : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((N0 : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ))
    have h2 : (4 : ℝ) ≤ (N0 : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have ha : (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) ≤ (X : ℝ) ^ (7 / 100 : ℝ) := by
        rw [← Real.rpow_add hXpos]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      nlinarith only [ha, he10c, hN0_lo]
    have hrew : (N0 : ℝ) / (2 * (X : ℝ) ^ (1 / 1000 : ℝ)) = ((N0 : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ)) / 2 := by ring
    dsimp only [D_cut]; linarith only [h1, h2, hrew]
  have hD_cut_ge1 : 1 ≤ D_cut := by
    have : (1 : ℝ) ≤ (D_cut : ℝ) := by
      have h2 : (2 : ℝ) ≤ (N0 : ℝ) / (2 * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have ha : (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) ≤ (X : ℝ) ^ (7 / 100 : ℝ) := by
          rw [← Real.rpow_add hXpos]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        nlinarith only [ha, he10c, hN0_lo]
      linarith only [h2, hD_cut_ge]
    exact_mod_cast this
  have hD_cut_le : (D_cut : ℝ) ≤ (N0 : ℝ) / (X : ℝ) ^ (1 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hK_ge : (X : ℝ) ^ (2 / 1000 : ℝ) / 2 ≤ (K : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((X : ℝ) ^ (2 / 1000 : ℝ))
    have h2 : (4 : ℝ) ≤ (X : ℝ) ^ (2 / 1000 : ℝ) :=
      he10c.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    dsimp only [K]; linarith
  have hK_ge1 : 1 ≤ K := by
    have h2 : (4 : ℝ) ≤ (X : ℝ) ^ (2 / 1000 : ℝ) :=
      he10c.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    exact_mod_cast (show (1 : ℝ) ≤ (K : ℝ) by linarith)
  have hK_le : (K : ℝ) ≤ (X : ℝ) ^ (2 / 1000 : ℝ) := Nat.floor_le (by positivity)
  -- Split double sum over Z × Z into Δ ≤ D_cut (Part 1a) and Δ > D_cut (Part 1b)
  have hsplit_pair : ∑ z1 ∈ Z, ∑ z2 ∈ Z, ∑ w ∈ siftedBall M z_sieve,
        vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs =
      (∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut),
          ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) +
      (∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => D_cut < (z1.re * z2.im - z1.im * z2.re).natAbs),
          ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext z2; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; by_cases hle : (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rw [Finset.disjoint_left]; intro z2 h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  -- Part 1a: Δ ≤ D_cut
  -- Part 1a: Δ ≤ D_cut
  have hPart1a : ∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut),
        ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
      dispDelta * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) :=
    disp_part1a_core X M z_sieve N0 N1 D_cut C0 C1 C2 Cavg Clow cV
      hC0 hC1 hC2 hCavg hClow hcV (by omega) hX1 hXpos hM_pos hN0_200k hN1_2N0 hMN1_le_2X
      hD_cut_ge1 hD_cut_le he7 he9 hlogX_pos hZ_lo_N0 hB_up_2pi hV_info hV_ratio_lo
  -- Part 1b: Δ > D_cut (apply siftedBall_pair_upper + pair_sum_avg_bound)
  have hPart1b : ∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => D_cut < (z1.re * z2.im - z1.im * z2.re).natAbs),
        ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
      Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + 20 * dispDelta) := by
    have hMN0_lt : X < (M + 1) * N0 := by rw [mul_comm]; exact Nat.lt_mul_div_succ X (by omega : 0 < N0)
    have hpt_pair : ∀ z1 ∈ Z, ∀ z2 ∈ Z.filter (fun z2 => D_cut < (z1.re * z2.im - z1.im * z2.re).natAbs),
        ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
          Real.pi * (M : ℝ) * pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
            pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs * (1 + 2 * dispDelta) +
          dispDelta * Real.pi * (M : ℝ) * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by
      intro z1 hz1 z2 hz2f
      rcases Finset.mem_filter.1 hz2f with ⟨hz2, hΔ_gt⟩
      have hΔ_ne : z1.re * z2.im - z1.im * z2.re ≠ 0 := by
        intro h0; rw [h0, Int.natAbs_zero] at hΔ_gt; omega
      exact disp_part1b_pair_core X M z_sieve N0 N1 K D_cut C0 C1 C2 Cavg Clow cV R z1 z2
        hC0 hC1 hC2 hCavg hClow hcV (by omega) hX1 hXpos hM_16 hM_pos hM_lo_raw hM_le_X hMN0_lt
        hN0_pos hN0_hi hN1_2N0 hN1_le_2X hMN1_le_2X hD_cut_ge hK_ge hK_le he7 he9 he10d rfl hR_pos
        hPhi_le hHP_le1 hlogR_err hV_ratio_lo hz1 hz2 hΔ_gt
        (hpair_up M z_sieve N0 N1 K R z1 z2 hM_16 (by omega) hzR hRN0 hK_ge1 hz1 hz2 hΔ_ne)
    have hsum_pair : ∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => D_cut < (z1.re * z2.im - z1.im * z2.re).natAbs),
          ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
        Real.pi * (M : ℝ) * (1 + 2 * dispDelta) *
          (∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
            pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
              pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs) +
        dispDelta * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by
      have h1 := Finset.sum_le_sum fun z1 hz1 => Finset.sum_le_sum (hpt_pair z1 hz1)
      simp_rw [Finset.sum_add_distrib] at h1
      have hmain_sub : ∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => D_cut < (z1.re * z2.im - z1.im * z2.re).natAbs),
            Real.pi * (M : ℝ) * pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
              pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs * (1 + 2 * dispDelta) ≤
          Real.pi * (M : ℝ) * (1 + 2 * dispDelta) *
            (∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => z1.re * z2.im - z1.im * z2.re ≠ 0),
              pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
                pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z1 _ => ?_
        rw [Finset.mul_sum]
        have hrew : ∀ z2 : GaussianInt,
            Real.pi * (M : ℝ) * pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
              pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs * (1 + 2 * dispDelta) =
            Real.pi * (M : ℝ) * (1 + 2 * dispDelta) *
              (pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs *
                pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs) := fun _ => by ring
        simp_rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z2 hz2 => ?_) (fun z2 _ _ => ?_)
        · rcases Finset.mem_filter.1 hz2 with ⟨hz2Z, hgt⟩
          refine Finset.mem_filter.2 ⟨hz2Z, fun h0 => ?_⟩
          rw [h0, Int.natAbs_zero] at hgt; omega
        · have hps_nn : 0 ≤ pairSingSeries (z1.re * z2.im - z1.im * z2.re).natAbs := pairSingSeries_nonneg _
          have hpv_nn : 0 ≤ pairV2 z_sieve (z1.re * z2.im - z1.im * z2.re).natAbs := pairV2_nonneg _ _
          positivity
      have hrem_sub : ∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => D_cut < (z1.re * z2.im - z1.im * z2.re).natAbs),
            dispDelta * Real.pi * (M : ℝ) * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) ≤
          dispDelta * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by
        calc ∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => D_cut < (z1.re * z2.im - z1.im * z2.re).natAbs),
                dispDelta * Real.pi * (M : ℝ) * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve)
            ≤ ∑ z1 ∈ Z, ∑ _z2 ∈ Z, dispDelta * Real.pi * (M : ℝ) * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) :=
                Finset.sum_le_sum fun z1 _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = dispDelta * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    -- Apply pair_sum_avg_bound!
    exact disp_part1b_avg_core X M z_sieve N0 N1 D_cut C0 C1 C2 Cavg Clow cV
      hC0 hC1 hC2 hCavg hClow hcV hX1 hXpos hM_pos hM_ge_sqrtX hN01 hN0_lo hN1_2N0 hz_ge_half
      he4 he6 he7 he9 hlogX_pos hlogN0_lo hZ_lo_N0 h2gap_le_Z hV_ratio_lo hsum_pair
      (havg z_sieve N0 N1 (by omega) hN0_min hN01 hN1_2N0)
  have hdisp_expand : ∑ w ∈ siftedBall M z_sieve,
        ((∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - μ * (Z.card : ℝ)) ^ 2 =
      (∑ z1 ∈ Z, ∑ z2 ∈ Z, ∑ w ∈ siftedBall M z_sieve,
          vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) -
      2 * μ * (Z.card : ℝ) * (∑ z ∈ Z, ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z).re.natAbs) +
      μ ^ 2 * (Z.card : ℝ) ^ 2 * ((siftedBall M z_sieve).card : ℝ) := by
    have hsq : ∀ w : GaussianInt,
        ((∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - μ * (Z.card : ℝ)) ^ 2 =
          (∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) ^ 2 -
          2 * μ * (Z.card : ℝ) * (∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) +
          μ ^ 2 * (Z.card : ℝ) ^ 2 := fun _ => by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm (s := siftedBall M z_sieve) (t := Z)]
    congr 1
    · congr 1
      have hsq2 : ∀ w : GaussianInt,
          (∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) ^ 2 =
            ∑ z1 ∈ Z, ∑ z2 ∈ Z, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs := fun w => by
        rw [sq, Finset.sum_mul_sum]
      simp_rw [hsq2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z1 _ => ?_
      rw [Finset.sum_comm]
    · ring
  have hTerm2_neg : -2 * μ * (Z.card : ℝ) * (∑ z ∈ Z, ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z).re.natAbs) ≤
      -2 * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 - 3 * dispDelta) := by
    have hmul := mul_le_mul_of_nonneg_left hTerm2 (show 0 ≤ 2 * μ * (Z.card : ℝ) by positivity)
    have hrew : 2 * μ * (Z.card : ℝ) * ((Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve * (Z.card : ℝ) * (1 - 3 * dispDelta)) =
        2 * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 - 3 * dispDelta) := by
      dsimp only [μ]; field_simp [hV0_pos.ne']
    linarith
  have hdisp_final : ∑ w ∈ siftedBall M z_sieve,
        ((∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - μ * (Z.card : ℝ)) ^ 2 ≤
      (1 / (10 : ℝ) ^ 26) * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 *
        (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by
    rw [hdisp_expand, hsplit_pair]
    have h30 : 30 * dispDelta ≤ 1 / (10 : ℝ) ^ 26 := dispDelta_30_le
    have hnn : 0 ≤ Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by positivity
    have hcomb : (1 + 20 * dispDelta) + dispDelta - 2 * (1 - 3 * dispDelta) + (1 + 3 * dispDelta) = 30 * dispDelta := by ring
    have hle1 : ∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut),
            ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs +
          ∑ z1 ∈ Z, ∑ z2 ∈ Z.filter (fun z2 => D_cut < (z1.re * z2.im - z1.im * z2.re).natAbs),
            ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs -
          2 * μ * (Z.card : ℝ) * (∑ z ∈ Z, ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z).re.natAbs) +
          μ ^ 2 * (Z.card : ℝ) ^ 2 * ((siftedBall M z_sieve).card : ℝ) ≤
        Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (30 * dispDelta) := by
      have h1 : Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (30 * dispDelta) =
          dispDelta * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) +
          Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + 20 * dispDelta) -
          2 * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 - 3 * dispDelta) +
          Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 + 3 * dispDelta) := by ring
      linarith [hPart1a, hPart1b, hTerm2_neg, hTerm3]
    calc _ ≤ Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (30 * dispDelta) := hle1
      _ ≤ Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 * (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) * (1 / (10 : ℝ) ^ 26) :=
            mul_le_mul_of_nonneg_left h30 hnn
      _ = (1 / (10 : ℝ) ^ 26) * Real.pi * (M : ℝ) * (Z.card : ℝ) ^ 2 *
            (sieveV1 z_sieve ^ 2 / sieveV0 z_sieve) := by ring
  exact ⟨hdisp_final, hB_up_2pi, hV0_info.2.2.1, hz_ge_half, hz_le_z0⟩

end FouvryIwaniec1997
