import Mathlib
import Conjectures.Erdos.Beal55DigitPhase.FourierDigits
import Conjectures.Erdos.Beal55DigitPhase.CosetL2
import Conjectures.Erdos.Beal55DigitPhase.SumTools
import Conjectures.Erdos.Beal55DigitPhase.TypeTwoBilinear

open scoped BigOperators
open Finset

/- Adapted from Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond
   in goldbach-proofs at 9fa89c4cdf73341c84acc2a7f45eef5346152ebf (Apache-2.0).
   Renamed the namespace and adjusted module references for this proof. -/
namespace BealDigitMR

noncomputable section

-- Raw Type II bilinear rectangle bound assembling CS + CS + vdC + carry + linearized shift
lemma type2_rect_raw_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ)
    (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    {M₁ M N₁ N lam R H : ℕ} {Δ D δ₁ C₂ η₂ : ℝ}
    (hM : 1 ≤ M) (hN₁ : 1 ≤ N₁) (hN : 1 ≤ N)
    (hR1 : 1 ≤ R) (hRM : R ≤ M)
    (hH : 1 ≤ H) (hΔ : Δ ≤ 1 / (6 * (H : ℝ)))
    (h2HN : 2 * H * (N₁ + N) < q ^ lam)
    (hRN : ((R * (N₁ + N) : ℕ) : ℝ) ≤ ((q ^ lam : ℕ) : ℝ) * Δ)
    (hNQ : N ≤ q ^ lam)
    (hC₂ : 0 ≤ C₂) (hη₂ : 0 < η₂) (hD : 0 < D)
    (hL1 : ∑ h ∈ range (q ^ lam), ‖fHat q α lam (h : ℤ)‖ ≤
      (q : ℝ) * ((q ^ lam : ℕ) : ℝ) ^ ((1 - δ₁) / 2))
    (hL2 : ∀ (w h₀ : ℕ), w ∣ q ^ lam → 1 ≤ w →
      ∑ x ∈ (range (q ^ lam)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α lam (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂)) :
    let Q := q ^ lam
    let K_Q := M / Q + 1
    let L_bd :=
      (K_Q : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) +
      (K_Q : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
      (K_Q : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
        (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (R : ℝ)) ^ (-η₂))
    let B_bad :=
      4 * (M : ℝ) * (N : ℝ) / (H : ℝ) +
      4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))
    ‖∑ m ∈ Finset.Ico M₁ (M₁ + M), ∑ n ∈ Finset.Ico N₁ (N₁ + N),
        a m * b n * fDigit q α (m * n)‖ ^ 4 ≤
      ((M : ℝ) * (N : ℝ)) ^ 4 *
        (2 / (R : ℝ) + 8 * L_bd / ((M : ℝ) * (N : ℝ)) + 32 * B_bad / ((M : ℝ) * (N : ℝ))) := by
  intro Q K_Q L_bd B_bad
  set I_M := Finset.Ico M₁ (M₁ + M)
  set I_N := Finset.Ico N₁ (N₁ + N)
  set S := ∑ m ∈ I_M, ∑ n ∈ I_N, a m * b n * fDigit q α (m * n)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  -- Step 1: First Cauchy-Schwarz in m ∈ I_M
  have hcs1 : ‖S‖ ^ 2 ≤ (M : ℝ) *
      ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, ‖∑ m ∈ I_M, fDigit q α (m * n₁) * star (fDigit q α (m * n₂))‖ := by
    have h1 : ‖S‖ ≤ ∑ m ∈ I_M, ‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖ := by
      have hS_eq : S = ∑ m ∈ I_M, a m * ∑ n ∈ I_N, b n * fDigit q α (m * n) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hS_eq]
      calc _ ≤ ∑ m ∈ I_M, ‖a m * ∑ n ∈ I_N, b n * fDigit q α (m * n)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ I_M, ‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖ := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [norm_mul]
              calc ‖a m‖ * ‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖
                  ≤ 1 * ‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖ :=
                    mul_le_mul_of_nonneg_right (ha m) (norm_nonneg _)
                _ = ‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖ := one_mul _
    have hsq1 : ‖S‖ ^ 2 ≤ (M : ℝ) * ∑ m ∈ I_M, ‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hcs := sq_sum_le_card_mul_sum_sq (s := I_M) (f := fun m => ‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖)
      rw [show I_M.card = M by simp [I_M]] at hcs
      exact le_trans hsq hcs
    have hexp : ∑ m ∈ I_M, ‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖ ^ 2 ≤
        ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, ‖∑ m ∈ I_M, fDigit q α (m * n₁) * star (fDigit q α (m * n₂))‖ := by
      have hC : ((∑ m ∈ I_M, ‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖ ^ 2 : ℝ) : ℂ) =
          ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
            b n₁ * star (b n₂) * ∑ m ∈ I_M, fDigit q α (m * n₁) * star (fDigit q α (m * n₂)) := by
        simp only [Complex.ofReal_sum]
        have hpt : ∀ m ∈ I_M,
            ((‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖ ^ 2 : ℝ) : ℂ) =
            ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
              b n₁ * star (b n₂) * (fDigit q α (m * n₁) * star (fDigit q α (m * n₂))) := by
          intro m _
          have h2 : ((‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖ ^ 2 : ℝ) : ℂ) =
              (∑ n₁ ∈ I_N, b n₁ * fDigit q α (m * n₁)) *
                star (∑ n₂ ∈ I_N, b n₂ * fDigit q α (m * n₂)) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [h2, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₂ _ => ?_
          rw [star_mul]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n₂ _ => (Finset.mul_sum _ _ _).symm
      have hre : ∑ m ∈ I_M, ‖∑ n ∈ I_N, b n * fDigit q α (m * n)‖ ^ 2 =
          ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
            (b n₁ * star (b n₂) * ∑ m ∈ I_M, fDigit q α (m * n₁) * star (fDigit q α (m * n₂))).re := by
        have h := congrArg Complex.re hC
        rw [Complex.ofReal_re, Complex.re_sum] at h
        rw [h]
        exact Finset.sum_congr rfl fun n₁ _ => Complex.re_sum _ _
      rw [hre]
      refine Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ => ?_
      calc (b n₁ * star (b n₂) * ∑ m ∈ I_M, fDigit q α (m * n₁) * star (fDigit q α (m * n₂))).re
          ≤ ‖b n₁ * star (b n₂) * ∑ m ∈ I_M, fDigit q α (m * n₁) * star (fDigit q α (m * n₂))‖ :=
            Complex.re_le_norm _
        _ = ‖b n₁‖ * ‖b n₂‖ * ‖∑ m ∈ I_M, fDigit q α (m * n₁) * star (fDigit q α (m * n₂))‖ := by
            rw [norm_mul, norm_mul, norm_star]
        _ ≤ 1 * 1 * ‖∑ m ∈ I_M, fDigit q α (m * n₁) * star (fDigit q α (m * n₂))‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul (hb n₁) (hb n₂) (norm_nonneg _) zero_le_one
        _ = _ := by ring
    exact le_trans hsq1 (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg M))
  -- Step 2: Second Cauchy-Schwarz in (n₁, n₂) ∈ I_N ×ˢ I_N
  have hcs2 : ‖S‖ ^ 4 ≤ (M : ℝ) ^ 2 * (N : ℝ) ^ 2 *
      ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, ‖∑ m ∈ I_M, fDigit q α (m * n₁) * star (fDigit q α (m * n₂))‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (sq_nonneg ‖S‖) hcs1 2
    rw [show (‖S‖ ^ 2) ^ 2 = ‖S‖ ^ 4 by ring, mul_pow] at hsq
    have hprod_cs := sq_sum_le_card_mul_sum_sq (s := I_N ×ˢ I_N)
      (f := fun p => ‖∑ m ∈ I_M, fDigit q α (m * p.1) * star (fDigit q α (m * p.2))‖)
    rw [Finset.card_product, show I_N.card = N by simp [I_N], Nat.cast_mul, ← sq,
      Finset.sum_product, Finset.sum_product] at hprod_cs
    have hmul := mul_le_mul_of_nonneg_left hprod_cs (sq_nonneg (M : ℝ))
    linarith
  -- Step 3: Apply vdC + carry truncation + carry bad pairs + linearized shift
  have hvdc := vdc_bilinear_bound (fDigit q α) (fun n => by rw [norm_fDigit])
    (M₁ := M₁) (M := M) (N₁ := N₁) (N := N) hR1 hRM
  have hbad := carry_bad_pairs_bound (Q := Q) (M₁ := M₁) (M := M) (N₁ := N₁) (N := N) hH hN₁ hΔ h2HN
  have hr_bd : ∀ r ∈ Finset.Ico 1 R,
      ∑ m ∈ I_M, ‖∑ n ∈ I_N, fDigit q α ((m + r) * n) * star (fDigit q α (m * n))‖ ^ 2 ≤
        2 * (N : ℝ) * L_bd + 8 * (N : ℝ) * B_bad := by
    intro r hr_mem
    simp only [Finset.mem_Ico] at hr_mem
    have hrN : ((r * (N₁ + N) : ℕ) : ℝ) ≤ (Q : ℝ) * Δ := by
      have h1 : r * (N₁ + N) ≤ R * (N₁ + N) := Nat.mul_le_mul_right (N₁ + N) (le_of_lt hr_mem.2)
      exact le_trans (by exact_mod_cast h1) hRN
    have hct := carry_truncation_mul_bound hq α (M₁ := M₁) (M := M) (N₁ := N₁) (N := N) hrN
    have hsq_to_lin :
        ∑ m ∈ I_M, ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ^ 2 ≤
        (N : ℝ) * ∑ m ∈ I_M, ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      have hleN : ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ≤ (N : ℝ) := by
        calc _ ≤ ∑ n ∈ I_N, ‖fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ := norm_sum_le _ _
          _ = ∑ _n ∈ I_N, (1 : ℝ) := Finset.sum_congr rfl fun n _ => by
                rw [norm_mul, norm_star, norm_fTrunc, norm_fTrunc, mul_one]
          _ = (N : ℝ) := by simp [I_N]
      rw [sq]
      exact mul_le_mul_of_nonneg_right hleN (norm_nonneg _)
    have hlin := linearized_mul_shift_bound hq α (M₁ := M₁) (M := M) (N₁ := N₁) (N := N)
      hN hNQ hr_mem.1 hC₂ hη₂ hD hL1 hL2
    have hrpow_rR : (D / (r : ℝ)) ^ (-η₂) ≤ (D / (R : ℝ)) ^ (-η₂) := by
      have hposR : 0 < D / (R : ℝ) := by positivity
      have hle : D / (R : ℝ) ≤ D / (r : ℝ) :=
        div_le_div_of_nonneg_left (le_of_lt hD) (by exact_mod_cast hr_mem.1) (by exact_mod_cast le_of_lt hr_mem.2)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hposR)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hposR η₂)
        (Real.rpow_le_rpow (le_of_lt hposR) hle (le_of_lt hη₂))
    have hlin_R :
        ∑ m ∈ I_M, ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ≤ L_bd := by
      have hterm3 :
          (K_Q : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
            (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (r : ℝ)) ^ (-η₂)) ≤
          (K_Q : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
            (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (R : ℝ)) ^ (-η₂)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hrpow_rR (by positivity)
      linarith
    have h1 := le_trans hsq_to_lin (mul_le_mul_of_nonneg_left hlin_R (Nat.cast_nonneg N))
    have h2 := mul_le_mul_of_nonneg_left hbad (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ))
    linarith
  have hsum_r :
      ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ I_M,
        ‖∑ n ∈ I_N, fDigit q α ((m + r) * n) * star (fDigit q α (m * n))‖ ^ 2 ≤
      (R : ℝ) * (2 * (N : ℝ) * L_bd + 8 * (N : ℝ) * B_bad) := by
    have hcard_le : ((Finset.Ico 1 R).card : ℝ) ≤ (R : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le R 1
    have hnn : 0 ≤ 2 * (N : ℝ) * L_bd + 8 * (N : ℝ) * B_bad := by
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < q) lam)
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ1
      have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH)
      have hlogN_nn : 0 ≤ Real.log ((N₁ + N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₁ + N))
      have hL_nn : 0 ≤ L_bd := by
        dsimp only [L_bd]
        have h1 : 0 ≤ (Q : ℝ) ^ (1 - δ₁) := Real.rpow_nonneg (Nat.cast_nonneg Q) _
        have h2 : 0 ≤ (D / (R : ℝ)) ^ (-η₂) := Real.rpow_nonneg (by positivity) _
        positivity
      have hB_nn : 0 ≤ B_bad := by dsimp only [B_bad]; positivity
      positivity
    calc _ ≤ ∑ _r ∈ Finset.Ico 1 R, (2 * (N : ℝ) * L_bd + 8 * (N : ℝ) * B_bad) :=
            Finset.sum_le_sum hr_bd
      _ = ((Finset.Ico 1 R).card : ℝ) * (2 * (N : ℝ) * L_bd + 8 * (N : ℝ) * B_bad) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard_le hnn
  have hvdc_fin :
      ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, ‖∑ m ∈ I_M, fDigit q α (m * n₁) * star (fDigit q α (m * n₂))‖ ^ 2 ≤
      2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 / (R : ℝ) +
      8 * (M : ℝ) * (N : ℝ) * L_bd + 32 * (M : ℝ) * (N : ℝ) * B_bad := by
    have hmul := mul_le_mul_of_nonneg_left hsum_r (by positivity : (0 : ℝ) ≤ 4 * (M : ℝ) / (R : ℝ))
    have hsimp : (4 * (M : ℝ) / (R : ℝ)) * ((R : ℝ) * (2 * (N : ℝ) * L_bd + 8 * (N : ℝ) * B_bad)) =
        8 * (M : ℝ) * (N : ℝ) * L_bd + 32 * (M : ℝ) * (N : ℝ) * B_bad := by
      field_simp [ne_of_gt hRpos]; ring
    linarith
  have hcomb := le_trans hcs2 (mul_le_mul_of_nonneg_left hvdc_fin (by positivity))
  have hrhs_eq :
      (M : ℝ) ^ 2 * (N : ℝ) ^ 2 *
        (2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 / (R : ℝ) +
          8 * (M : ℝ) * (N : ℝ) * L_bd + 32 * (M : ℝ) * (N : ℝ) * B_bad) =
      ((M : ℝ) * (N : ℝ)) ^ 4 *
        (2 / (R : ℝ) + 8 * L_bd / ((M : ℝ) * (N : ℝ)) + 32 * B_bad / ((M : ℝ) * (N : ℝ))) := by
    field_simp [ne_of_gt hMpos, ne_of_gt hNpos, ne_of_gt hRpos]
  rwa [hrhs_eq] at hcomb


-- Elementary polylog-beats-exponential helper
lemma exists_poly_mul_rpow_le {q : ℕ} (hq : 2 ≤ q) (A c : ℝ) (hc : 0 < c) (K : ℕ) :
    ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      A * ((ν + 1 : ℕ) : ℝ) ^ K * (q : ℝ) ^ (-c * (ν : ℝ)) ≤ 1 / 6 := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  set r : ℝ := c * Real.log (q : ℝ)
  have hr : 0 < r := mul_pos hc hlogq
  set A' : ℝ := max A 1
  have hA' : 1 ≤ A' := le_max_right _ _
  have hAA' : A ≤ A' := le_max_left _ _
  set C₀ : ℝ := 6 * A' * (2 : ℝ) ^ K * (((K + 1).factorial : ℕ) : ℝ) / r ^ (K + 1)
  refine ⟨max 1 (Nat.ceil C₀), ?_⟩
  intro ν hν
  have hν1 : 1 ≤ ν := le_trans (le_max_left _ _) hν
  have hν_ge : C₀ ≤ (ν : ℝ) :=
    le_trans (Nat.le_ceil C₀) (by exact_mod_cast le_trans (le_max_right _ _) hν)
  have hνpos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν1
  have hpow_exp : (r * (ν : ℝ)) ^ (K + 1) / (((K + 1).factorial : ℕ) : ℝ) ≤ Real.exp (r * (ν : ℝ)) :=
    Real.pow_div_factorial_le_exp (r * (ν : ℝ)) (by positivity) (K + 1)
  have hfac_pos : (0 : ℝ) < (((K + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (K + 1)
  have hq_exp : (q : ℝ) ^ (-c * (ν : ℝ)) = (Real.exp (r * (ν : ℝ)))⁻¹ := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (q : ℝ)), ← Real.exp_neg]
    congr 1; dsimp only [r]; ring
  have hinv_le : (Real.exp (r * (ν : ℝ)))⁻¹ ≤ (((K + 1).factorial : ℕ) : ℝ) / (r * (ν : ℝ)) ^ (K + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hpow_exp (le_of_lt (inv_pos.mpr (Real.exp_pos (r * (ν : ℝ)))))
    rw [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos _))] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hfac_pos)
    have h3 : (((K + 1).factorial : ℕ) : ℝ) * ((r * (ν : ℝ)) ^ (K + 1) / (((K + 1).factorial : ℕ) : ℝ) *
        (Real.exp (r * (ν : ℝ)))⁻¹) = (Real.exp (r * (ν : ℝ)))⁻¹ * (r * (ν : ℝ)) ^ (K + 1) := by
      field_simp [ne_of_gt hfac_pos]
    linarith
  have hnu1_le : ((ν + 1 : ℕ) : ℝ) ^ K ≤ (2 : ℝ) ^ K * (ν : ℝ) ^ K := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ K
    have : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν1
    rw [Nat.cast_add, Nat.cast_one]; linarith
  have hrpow_nn : 0 ≤ (q : ℝ) ^ (-c * (ν : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg q) _
  calc A * ((ν + 1 : ℕ) : ℝ) ^ K * (q : ℝ) ^ (-c * (ν : ℝ))
      ≤ A' * ((ν + 1 : ℕ) : ℝ) ^ K * (q : ℝ) ^ (-c * (ν : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAA' (by positivity)) hrpow_nn
    _ ≤ A' * ((2 : ℝ) ^ K * (ν : ℝ) ^ K) * ((((K + 1).factorial : ℕ) : ℝ) / (r * (ν : ℝ)) ^ (K + 1)) := by
        rw [hq_exp]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hnu1_le (by linarith)) hinv_le
          (inv_nonneg.mpr (le_of_lt (Real.exp_pos _))) (by positivity)
    _ = (C₀ / 6) / (ν : ℝ) := by
        dsimp only [C₀]
        rw [mul_pow, pow_succ (ν : ℝ) K]
        field_simp [ne_of_gt hνpos, ne_of_gt hr]
    _ ≤ ((ν : ℝ) / 6) / (ν : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hν_ge (by norm_num)) (le_of_lt hνpos)
    _ = 1 / 6 := by field_simp [ne_of_gt hνpos]

lemma exists_rpow_ge {q : ℕ} (hq : 2 ≤ q) (B c : ℝ) (hc : 0 < c) :
    ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → B ≤ (q : ℝ) ^ (c * (ν : ℝ)) := by
  rcases exists_poly_mul_rpow_le hq (max B 1) c hc 0 with ⟨ν₀, hν₀⟩
  refine ⟨ν₀, fun ν hν => ?_⟩
  have h1 := hν₀ ν hν
  simp only [pow_zero, mul_one] at h1
  have hpos : (0 : ℝ) < (q : ℝ) ^ (c * (ν : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  have hneg : (q : ℝ) ^ (-c * (ν : ℝ)) = ((q : ℝ) ^ (c * (ν : ℝ)))⁻¹ := by
    rw [neg_mul, Real.rpow_neg (Nat.cast_nonneg q)]
  rw [hneg] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at h2
  have h3 : B ≤ max B 1 := le_max_left _ _
  linarith


-- Power-saving Type II bilinear rectangle bound
set_option maxHeartbeats 800000 in
theorem type2_rect_power_saving {q : ℕ} (hq : 2 ≤ q) (α : ℝ)
    (halpha : ∀ k : ℤ, ((q - 1 : ℕ) : ℝ) * α ≠ k) :
    ∃ (β_rect : ℝ) (ν₀ : ℕ), 0 < β_rect ∧ β_rect ≤ 1 / 128 ∧
      ∀ (a b : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ∀ (M₁ M N₁ N : ℕ) (τ : ℝ),
        1 ≤ M → 1 ≤ N₁ → 1 ≤ N → 1 ≤ τ →
        ν₀ ≤ Nat.log q (N₁ + N) + 1 →
        ((N₁ + N : ℕ) : ℝ) ≤ 4 * τ * (M : ℝ) →
        ((N₁ + N : ℕ) : ℝ) ≤ 4 * τ * (N : ℝ) →
        τ ≤ (q : ℝ) ^ (2 * β_rect * ((Nat.log q (N₁ + N) + 1 : ℕ) : ℝ)) →
        ‖∑ m ∈ Finset.Ico M₁ (M₁ + M), ∑ n ∈ Finset.Ico N₁ (N₁ + N),
            a m * b n * fDigit q α (m * n)‖ ≤
          (M : ℝ) * (N : ℝ) * ((N₁ + N : ℕ) : ℝ) ^ (-β_rect) := by
  rcases l1_fHat_bound hq α with ⟨δ₁, hδ₁_pos, hδ₁_le1, hL1_all⟩
  rcases coset_l2_fHat_bound hq α halpha with ⟨C₂, η₂_raw, hC₂_pos, hη₂_raw_pos, hL2_raw⟩
  set η₂ : ℝ := min η₂_raw 1
  have hη₂_pos : 0 < η₂ := lt_min hη₂_raw_pos zero_lt_one
  have hη₂_le1 : η₂ ≤ 1 := min_le_right _ _
  have hL2_all : ∀ (μ w h₀ : ℕ), w ∣ q ^ μ → 1 ≤ w →
      ∑ x ∈ (range (q ^ μ)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α μ (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂) := by
    intro μ w h₀ hwd hw1
    refine le_trans (hL2_raw μ w h₀ hwd hw1) ?_
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC₂_pos)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hw1) (by linarith [min_le_left η₂_raw 1])
  set β : ℝ := min (1 / 16) (min (δ₁ / 32) (δ₁ * η₂ / 64))
  have hβ_pos : 0 < β := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hβ_le16 : β ≤ 1 / 16 := min_le_left _ _
  have hβ_le_d : β ≤ δ₁ / 32 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hβ_le_de : β ≤ δ₁ * η₂ / 64 := le_trans (min_le_right _ _) (min_le_right _ _)
  set β_rect : ℝ := β / 8
  have hβr_pos : 0 < β_rect := by dsimp only [β_rect]; linarith
  have hβr_le : β_rect ≤ 1 / 128 := by dsimp only [β_rect]; linarith
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by positivity
  set A_tot : ℝ :=
    2 * (q : ℝ) + 1536 * (q : ℝ) + 24576 * (q : ℝ) ^ 3 * (2 * (q : ℝ) + 3) ^ 2 +
    160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3) + 40 * (q : ℝ) ^ 3 +
    1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * C₂
  rcases exists_rpow_ge hq (12 * (q : ℝ)) β hβ_pos with ⟨ν_H, hν_H⟩
  rcases exists_rpow_ge hq (4 * (q : ℝ)) (1 / 2) (by norm_num) with ⟨ν_M, hν_M⟩
  rcases exists_poly_mul_rpow_le hq A_tot (β / 4) (by linarith) (q + 2) with ⟨ν_poly, hν_poly⟩
  set ν_base : ℕ := Nat.ceil (4 / β) + 4
  set ν₀ : ℕ := max ν_base (max ν_H (max ν_M ν_poly))
  refine ⟨β_rect, ν₀, hβr_pos, hβr_le, ?_⟩
  intro a b ha hb M₁ M N₁ N τ hM hN₁ hN hτ hν_ge hM_lb hN_lb hτ_ub
  set ν : ℕ := Nat.log q (N₁ + N) + 1
  have hν_base : ν_base ≤ ν := le_trans (le_max_left _ _) hν_ge
  have hν_H' : ν_H ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν_ge
  have hν_M' : ν_M ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hν_ge
  have hν_poly' : ν_poly ≤ ν := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hν_ge
  have hν1 : 1 ≤ ν := by omega
  have hNsum_pos : 0 < N₁ + N := by omega
  have hNsum_lt : N₁ + N < q ^ ν := Nat.lt_pow_succ_log_self (by omega) (N₁ + N)
  have hNsum_ge : q ^ (ν - 1) ≤ N₁ + N := by
    have : ν - 1 = Nat.log q (N₁ + N) := by omega
    rw [this]; exact Nat.pow_log_le_self q (by omega)
  set ρ : ℕ := Nat.floor (β * (ν : ℝ))
  have hβν_ge4 : 4 ≤ β * (ν : ℝ) := by
    have h1 : (4 / β : ℝ) ≤ (ν : ℝ) :=
      le_trans (Nat.le_ceil (4 / β)) (by exact_mod_cast (by omega : Nat.ceil (4 / β) ≤ ν))
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hβ_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hβ_pos)] at h2
  have hρ_le : (ρ : ℝ) ≤ β * (ν : ℝ) := Nat.floor_le (by linarith)
  have hρ_ge : β * (ν : ℝ) - 1 ≤ (ρ : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
  have hρ1 : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ (ρ : ℝ) := by linarith
    exact_mod_cast this
  set lam : ℕ := ν + ρ + ρ
  set Q : ℕ := q ^ lam
  set R : ℕ := q ^ ρ
  set H : ℕ := q ^ ρ / 6
  set Δ : ℝ := 1 / ((q ^ ρ : ℕ) : ℝ)
  set D : ℝ := (Q : ℝ) ^ (δ₁ / 2)
  have hQ_eq : (Q : ℝ) = (q : ℝ) ^ (lam : ℝ) := by
    simp only [Q, Nat.cast_pow]; rw [Real.rpow_natCast]
  have hR_eq : (R : ℝ) = (q : ℝ) ^ (ρ : ℝ) := by
    simp only [R, Nat.cast_pow]; rw [Real.rpow_natCast]
  have hR_ge : (q : ℝ) ^ (β * (ν : ℝ)) / (q : ℝ) ≤ (R : ℝ) := by
    rw [hR_eq, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hqR_pos]
    exact Real.rpow_le_rpow_of_exponent_le hqR_ge1 (by linarith)
  have hR_le : (R : ℝ) ≤ (q : ℝ) ^ (β * (ν : ℝ)) := by
    rw [hR_eq]; exact Real.rpow_le_rpow_of_exponent_le hqR_ge1 hρ_le
  have hR_ge12 : 12 ≤ R := by
    have h1 : (12 : ℝ) ≤ (R : ℝ) := by
      have h2 := hν_H ν hν_H'
      have h3 : (12 : ℝ) ≤ (q : ℝ) ^ (β * (ν : ℝ)) / (q : ℝ) := by
        rw [le_div_iff₀ hqR_pos]; linarith
      linarith
    exact_mod_cast h1
  have hH1 : 1 ≤ H := by dsimp only [H]; omega
  have hH_ge : (R : ℝ) / 12 ≤ (H : ℝ) := by
    have h1 : R ≤ 12 * H := by dsimp only [H, R]; omega
    have h2 : (R : ℝ) ≤ 12 * (H : ℝ) := by exact_mod_cast h1
    linarith
  have hH_inv : 1 / (H : ℝ) ≤ 12 * (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
    have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
    have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
    have h1 : 1 / (H : ℝ) ≤ 12 / (R : ℝ) := by
      rw [div_le_div_iff₀ hHpos hRpos]; linarith
    have h2 : 12 / (R : ℝ) ≤ 12 * (q : ℝ) / (q : ℝ) ^ (β * (ν : ℝ)) := by
      rw [div_le_div_iff₀ hRpos (Real.rpow_pos_of_pos hqR_pos _)]
      have h3 := mul_le_mul_of_nonneg_left hR_ge (by positivity : (0 : ℝ) ≤ 12 * (q : ℝ))
      have h4 : 12 * (q : ℝ) * ((q : ℝ) ^ (β * (ν : ℝ)) / (q : ℝ)) = 12 * (q : ℝ) ^ (β * (ν : ℝ)) := by
        field_simp [ne_of_gt hqR_pos]
      linarith
    have h3 : 12 * (q : ℝ) / (q : ℝ) ^ (β * (ν : ℝ)) = 12 * (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg q), neg_mul]
    linarith
  have hR_inv : 1 / (R : ℝ) ≤ (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
    have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
    have h1 : 1 / (R : ℝ) ≤ (q : ℝ) / (q : ℝ) ^ (β * (ν : ℝ)) := by
      rw [div_le_div_iff₀ hRpos (Real.rpow_pos_of_pos hqR_pos _)]
      have h2 := mul_le_mul_of_nonneg_left hR_ge (le_of_lt hqR_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hqR_pos)] at h2; linarith
    have h2 : (q : ℝ) / (q : ℝ) ^ (β * (ν : ℝ)) = (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg q), neg_mul]
    linarith
  have hτ_le : τ ≤ (q : ℝ) ^ ((β / 4) * (ν : ℝ)) := by
    have : 2 * β_rect = β / 4 := by dsimp only [β_rect]; ring
    rwa [this] at hτ_ub
  have hM_inv : 1 / (M : ℝ) ≤ 4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) := by
    have hqnu : (q : ℝ) ^ (ν : ℝ) / (q : ℝ) ≤ ((N₁ + N : ℕ) : ℝ) := by
      have h1 : ((q ^ (ν - 1) : ℕ) : ℝ) ≤ ((N₁ + N : ℕ) : ℝ) := by exact_mod_cast hNsum_ge
      have h2 : ((q ^ (ν - 1) : ℕ) : ℝ) = (q : ℝ) ^ (ν : ℝ) / (q : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg_one,
          ← Real.rpow_add hqR_pos, Nat.cast_sub hν1, Nat.cast_one]; ring_nf
      linarith
    have hM_ge : (q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) / (4 * (q : ℝ)) ≤ (M : ℝ) := by
      have h1 : (q : ℝ) ^ (ν : ℝ) / (q : ℝ) ≤ 4 * (q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (M : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le (by norm_num : (0 : ℝ) ≤ 4))
          (Nat.cast_nonneg M)
        linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (q : ℝ))]
      have h3 : (q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) = (q : ℝ) ^ (ν : ℝ) / (q : ℝ) ^ ((β / 4) * (ν : ℝ)) := by
        rw [← Real.rpow_sub hqR_pos]; congr 1; ring
      rw [h3, div_le_iff₀ (Real.rpow_pos_of_pos hqR_pos _)]
      have h4 := mul_le_mul_of_nonneg_left h1 (le_of_lt hqR_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hqR_pos)] at h4
      linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    rw [div_le_iff₀ hMpos]
    have h5 := mul_le_mul_of_nonneg_left hM_ge (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)))
    have h6 : 4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) * ((q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) / (4 * (q : ℝ))) = 1 := by
      have hmul : (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) * (q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) = 1 := by
        rw [← Real.rpow_add hqR_pos, show (β / 4 - 1) * (ν : ℝ) + (1 - β / 4) * (ν : ℝ) = 0 by ring, Real.rpow_zero]
      calc 4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) * ((q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) / (4 * (q : ℝ)))
          = (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) * (q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) := by
            field_simp [ne_of_gt hqR_pos]
        _ = 1 := hmul
    linarith
  have hRM : R ≤ M := by
    have hRM_R : (R : ℝ) ≤ (M : ℝ) := by
      have h1 : 4 * (q : ℝ) ≤ (q : ℝ) ^ ((1 / 2 : ℝ) * (ν : ℝ)) := hν_M ν hν_M'
      have h2 : (R : ℝ) / (M : ℝ) ≤ 1 := by
        calc (R : ℝ) / (M : ℝ) = (R : ℝ) * (1 / (M : ℝ)) := by ring
          _ ≤ (q : ℝ) ^ (β * (ν : ℝ)) * (4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) :=
                mul_le_mul hR_le hM_inv (by positivity) (by positivity)
          _ = 4 * (q : ℝ) * (q : ℝ) ^ ((5 / 4 * β - 1) * (ν : ℝ)) := by
                rw [show (q : ℝ) ^ (β * (ν : ℝ)) * (4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) =
                  4 * (q : ℝ) * ((q : ℝ) ^ (β * (ν : ℝ)) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) by ring,
                  ← Real.rpow_add hqR_pos]; congr 2; ring
          _ ≤ (q : ℝ) ^ ((1 / 2 : ℝ) * (ν : ℝ)) * (q : ℝ) ^ ((-1 / 2 : ℝ) * (ν : ℝ)) := by
                refine mul_le_mul h1 ?_ (by positivity) (by positivity)
                exact Real.rpow_le_rpow_of_exponent_le hqR_ge1
                  (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg ν))
          _ = 1 := by
                rw [← Real.rpow_add hqR_pos,
                  show (1 / 2 : ℝ) * (ν : ℝ) + (-1 / 2 : ℝ) * (ν : ℝ) = 0 by ring, Real.rpow_zero]
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      rwa [div_le_one hMpos] at h2
    exact_mod_cast hRM_R
  -- Verify remaining preconditions of type2_rect_raw_bound
  have hΔ : Δ ≤ 1 / (6 * (H : ℝ)) := by
    have h6H : 6 * H ≤ q ^ ρ := Nat.mul_div_le (q ^ ρ) 6
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h6H)
  have h2HN : 2 * H * (N₁ + N) < Q := by
    have h2H_lt : 2 * H < q ^ ρ := by dsimp only [H]; omega
    have h1 : 2 * H * (N₁ + N) < q ^ ρ * q ^ ν := Nat.mul_lt_mul_of_lt_of_lt h2H_lt hNsum_lt
    have h2 : q ^ ρ * q ^ ν ≤ Q := by
      dsimp only [Q, lam]
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hRN : ((R * (N₁ + N) : ℕ) : ℝ) ≤ (Q : ℝ) * Δ := by
    have hQΔ : (Q : ℝ) * Δ = ((q ^ (ν + ρ) : ℕ) : ℝ) := by
      dsimp only [Q, Δ, lam]
      rw [pow_add, Nat.cast_mul]
      have hne : ((q ^ ρ : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hQΔ]
    have hnat : R * (N₁ + N) ≤ q ^ (ν + ρ) := by
      dsimp only [R]; rw [add_comm ν ρ, pow_add]
      exact Nat.mul_le_mul_left (q ^ ρ) (le_of_lt hNsum_lt)
    exact_mod_cast hnat
  have hNQ : N ≤ Q := by
    have h1 : N ≤ q ^ ν := by omega
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  -- Apply type2_rect_raw_bound
  have hraw := type2_rect_raw_bound hq α a b ha hb (M₁ := M₁) (D := D) hM hN₁ hN
    (pow_pos (by omega : 0 < q) ρ) hRM hH1 hΔ h2HN hRN hNQ (le_of_lt hC₂_pos) hη₂_pos
    (Real.rpow_pos_of_pos (by positivity) (δ₁ / 2)) (hL1_all lam) (hL2_all lam)
  -- Bound the 6 error terms by (1/6) * q^(-(β/2)*ν) each
  set Uν : ℝ := ((ν + 1 : ℕ) : ℝ)
  have hUν_ge1 : 1 ≤ Uν := by dsimp only [Uν]; exact_mod_cast (by omega : 1 ≤ ν + 1)
  have hlam_le : lam ≤ 2 * ν := by
    have h1 : (2 * ρ : ℝ) ≤ (ν : ℝ) := by nlinarith only [hρ_le, hβ_le16, show (0 : ℝ) ≤ (ν : ℝ) by positivity]
    have h2 : 2 * ρ ≤ ν := by exact_mod_cast h1
    omega
  have hQN_le : (Q : ℝ) / (N : ℝ) ≤ 4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) := by
    have h1 : (Q : ℝ) = (q : ℝ) * ((q ^ (ν - 1) : ℕ) : ℝ) * ((q ^ ρ : ℕ) : ℝ) ^ 2 := by
      dsimp only [Q, lam]
      have : ν + ρ + ρ = 1 + (ν - 1) + (ρ + ρ) := by omega
      rw [this, pow_add, pow_add, pow_one, pow_add, sq]; push_cast; ring
    have h2 : ((q ^ (ν - 1) : ℕ) : ℝ) ≤ 4 * τ * (N : ℝ) := le_trans (by exact_mod_cast hNsum_ge) hN_lb
    have h3 : ((q ^ ρ : ℕ) : ℝ) ^ 2 ≤ (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
      have hsq := pow_le_pow_left₀ (by positivity) hR_le 2
      have heq : ((q : ℝ) ^ (β * (ν : ℝ))) ^ 2 = (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; push_cast; ring
      rwa [heq] at hsq
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ)), h1]
    calc (q : ℝ) * ((q ^ (ν - 1) : ℕ) : ℝ) * ((q ^ ρ : ℕ) : ℝ) ^ 2
        ≤ (q : ℝ) * (4 * τ * (N : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (le_of_lt hqR_pos)) h3 (by positivity) (by positivity)
      _ ≤ (q : ℝ) * (4 * (q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (N : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hqR_pos)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le (by norm_num)) (Nat.cast_nonneg N)
      _ = 4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (N : ℝ) := by
          rw [show (q : ℝ) * (4 * (q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (N : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) =
            4 * (q : ℝ) * ((q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ))) * (N : ℝ) by ring,
            ← Real.rpow_add hqR_pos,
            show (β / 4) * (ν : ℝ) + (2 * β) * (ν : ℝ) = (9 / 4 * β) * (ν : ℝ) by ring]
  have hKQM_le : (((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ) ≤ 5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) := by
    have h1 : (((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ) ≤ 1 + (Q : ℝ) / (M : ℝ) := by
      have hMQ : ((M / Q : ℕ) : ℝ) * (Q : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le M Q)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div]
      refine add_le_add ?_ le_rfl
      rw [div_le_one (by positivity : (0 : ℝ) < (M : ℝ))]; exact hMQ
    have hQM_le : (Q : ℝ) / (M : ℝ) ≤ 4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) := by
      have h1' : (Q : ℝ) = (q : ℝ) * ((q ^ (ν - 1) : ℕ) : ℝ) * ((q ^ ρ : ℕ) : ℝ) ^ 2 := by
        dsimp only [Q, lam]
        have : ν + ρ + ρ = 1 + (ν - 1) + (ρ + ρ) := by omega
        rw [this, pow_add, pow_add, pow_one, pow_add, sq]; push_cast; ring
      have h2' : ((q ^ (ν - 1) : ℕ) : ℝ) ≤ 4 * τ * (M : ℝ) := le_trans (by exact_mod_cast hNsum_ge) hM_lb
      have h3' : ((q ^ ρ : ℕ) : ℝ) ^ 2 ≤ (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
        have hsq := pow_le_pow_left₀ (by positivity) hR_le 2
        have heq : ((q : ℝ) ^ (β * (ν : ℝ))) ^ 2 = (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; push_cast; ring
        rwa [heq] at hsq
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)), h1']
      calc (q : ℝ) * ((q ^ (ν - 1) : ℕ) : ℝ) * ((q ^ ρ : ℕ) : ℝ) ^ 2
          ≤ (q : ℝ) * (4 * τ * (M : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2' (le_of_lt hqR_pos)) h3' (by positivity) (by positivity)
        _ ≤ (q : ℝ) * (4 * (q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (M : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hqR_pos)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le (by norm_num)) (Nat.cast_nonneg M)
        _ = 4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (M : ℝ) := by
            rw [show (q : ℝ) * (4 * (q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (M : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) =
              4 * (q : ℝ) * ((q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ))) * (M : ℝ) by ring,
              ← Real.rpow_add hqR_pos,
              show (β / 4) * (ν : ℝ) + (2 * β) * (ν : ℝ) = (9 / 4 * β) * (ν : ℝ) by ring]
    have hge1 : 1 ≤ (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hqR_ge1 (Real.one_le_rpow hqR_ge1 (by positivity))
    linarith
  have hlogQ_le : 3 + Real.log (Q : ℝ) ≤ (2 * (q : ℝ) + 3) * Uν := by
    have hlogq : Real.log (q : ℝ) ≤ (q : ℝ) := le_trans (Real.log_le_sub_one_of_pos hqR_pos) (by linarith)
    have h1 : Real.log (Q : ℝ) ≤ (2 * (q : ℝ)) * (ν : ℝ) := by
      rw [hQ_eq, Real.log_rpow hqR_pos]
      have hlamR : (lam : ℝ) ≤ 2 * (ν : ℝ) := by exact_mod_cast hlam_le
      nlinarith only [hlamR, hlogq, Real.log_nonneg hqR_ge1, show (0 : ℝ) ≤ (ν : ℝ) by positivity]
    have hνU : (ν : ℝ) ≤ Uν := by dsimp only [Uν]; exact_mod_cast Nat.le_succ ν
    nlinarith only [h1, hνU, hUν_ge1, hqR_ge1]
  have hJ_le : ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) ≤ (2 * (q : ℝ) + 3) * Uν := by
    have hq_pow : q ≤ 2 ^ q := le_of_lt Nat.lt_two_pow_self
    have hQ1_lt : Q + 1 < 2 ^ (q * lam + 1) := by
      have h1 : Q ≤ (2 ^ q) ^ lam := Nat.pow_le_pow_left hq_pow lam
      rw [← pow_mul] at h1
      have hqlam_pos : 1 ≤ q * lam := by
        have hlam1 : 1 ≤ lam := by omega
        exact Nat.mul_pos (by omega) hlam1
      have h2 : 2 ≤ 2 ^ (q * lam) := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hqlam_pos)
      rw [pow_succ]; omega
    have hlog2 : Nat.log 2 (Q + 1) ≤ q * lam := by
      have hlt : Nat.log 2 (Q + 1) < q * lam + 1 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hQ1_lt
      omega
    have hnat : Nat.log 2 (Q + 1) + 2 ≤ (2 * q + 3) * (ν + 1) := by
      have h1 : q * lam ≤ q * (2 * ν) := Nat.mul_le_mul_left q hlam_le
      have h2 : (2 * q + 3) * (ν + 1) = q * (2 * ν) + 2 * q + 3 * ν + 3 := by ring
      omega
    dsimp only [Uν]
    have hR : ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) ≤ (((2 * q + 3) * (ν + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR ⊢; exact hR
  have hlam_pow : ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) ≤ (2 * (q : ℝ) + 1) ^ (q + 1) * Uν ^ (q + 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ (q + 1)
    have h1 : lam * q + 1 ≤ (2 * q + 1) * (ν + 1) := by
      have h2 : lam * q ≤ (2 * ν) * q := Nat.mul_le_mul_right q hlam_le
      have h3 : (2 * q + 1) * (ν + 1) = (2 * ν) * q + 2 * q + ν + 1 := by ring
      omega
    dsimp only [Uν]
    have hR : ((lam * q + 1 : ℕ) : ℝ) ≤ (((2 * q + 1) * (ν + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at hR ⊢; exact hR
  -- Unified polylog-exponential bound: A_tot * Uν^(q+2) * q^(-(3/4)*β*ν) ≤ (1/6) * q^(-(β/2)*ν)
  have hmaster : A_tot * Uν ^ (q + 2) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) ≤
      (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
    have hsplit : (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) =
        (q : ℝ) ^ (-(β / 4) * (ν : ℝ)) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      rw [← Real.rpow_add hqR_pos]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    have hpoly := hν_poly ν hν_poly'
    have hneg : -(β / 4) * (ν : ℝ) = -(β / 4) * (ν : ℝ) := rfl
    exact mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  have hU_pow : ∀ k ≤ q + 2, Uν ^ k ≤ Uν ^ (q + 2) := fun k hk => pow_le_pow_right₀ hUν_ge1 hk
  have hE_le : ∀ E : ℝ, 3 / 4 * β ≤ E → (q : ℝ) ^ (-E * (ν : ℝ)) ≤ (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
    fun E hE => Real.rpow_le_rpow_of_exponent_le hqR_ge1
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg ν))
  have hAtot_pos : 0 < A_tot := by dsimp only [A_tot]; positivity
  -- Bound the sum of all terms in hraw by q^(-(β/2)*ν)
  have hbracket :
      2 / (R : ℝ) +
      8 * ((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) /
          ((M : ℝ) * (N : ℝ)) +
      8 * ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) /
          ((M : ℝ) * (N : ℝ)) +
      8 * ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
          (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (R : ℝ)) ^ (-η₂)) /
          ((M : ℝ) * (N : ℝ)) +
      32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ)) / ((M : ℝ) * (N : ℝ)) +
      32 * (4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
          ((M : ℝ) * (N : ℝ)) ≤
      (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
    have hA1 : (0 : ℝ) ≤ 2 * (q : ℝ) := by positivity
    have hA2 : (0 : ℝ) ≤ 1536 * (q : ℝ) := by positivity
    have hA3 : (0 : ℝ) ≤ 24576 * (q : ℝ) ^ 3 * (2 * (q : ℝ) + 3) ^ 2 := by positivity
    have hA4 : (0 : ℝ) ≤ 160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3) := by positivity
    have hA5 : (0 : ℝ) ≤ 40 * (q : ℝ) ^ 3 := by positivity
    have hA6 : (0 : ℝ) ≤ 1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * C₂ := by positivity
    have hT1 : 2 / (R : ℝ) ≤ (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have h1 : 2 / (R : ℝ) ≤ (2 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
        calc 2 / (R : ℝ) = 2 * (1 / (R : ℝ)) := by ring
          _ ≤ 2 * ((q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ))) := mul_le_mul_of_nonneg_left hR_inv (by norm_num)
          _ = (2 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := by ring
      have h2 : 2 * (q : ℝ) ≤ A_tot := by dsimp only [A_tot]; linarith only [hA2, hA3, hA4, hA5, hA6]
      have h3 : (1 : ℝ) ≤ Uν ^ (q + 2) := one_le_pow₀ hUν_ge1
      calc 2 / (R : ℝ) ≤ (2 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := h1
        _ ≤ (A_tot * Uν ^ (q + 2)) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
            mul_le_mul (by nlinarith only [h2, h3, hAtot_pos]) (hE_le β (by linarith)) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    have hT5 : 32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ)) / ((M : ℝ) * (N : ℝ)) ≤
        (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have heq : 32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ)) / ((M : ℝ) * (N : ℝ)) = 128 * (1 / (H : ℝ)) := by
        field_simp [show (M : ℝ) ≠ 0 by positivity, show (N : ℝ) ≠ 0 by positivity]; ring
      rw [heq]
      have h1 : 128 * (1 / (H : ℝ)) ≤ (1536 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
        calc 128 * (1 / (H : ℝ)) ≤ 128 * (12 * (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ))) :=
              mul_le_mul_of_nonneg_left hH_inv (by norm_num)
          _ = (1536 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := by ring
      have h2 : 1536 * (q : ℝ) ≤ A_tot := by dsimp only [A_tot]; linarith only [hA1, hA3, hA4, hA5, hA6]
      have h3 : (1 : ℝ) ≤ Uν ^ (q + 2) := one_le_pow₀ hUν_ge1
      calc 128 * (1 / (H : ℝ)) ≤ (1536 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := h1
        _ ≤ (A_tot * Uν ^ (q + 2)) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
            mul_le_mul (by nlinarith only [h2, h3, hAtot_pos]) (hE_le β (by linarith)) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    have hT6 : 32 * (4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
        ((M : ℝ) * (N : ℝ)) ≤ (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have hlogH : 1 + Real.log (H : ℝ) ≤ (2 * (q : ℝ) + 3) * Uν := by
        have hHQ : (H : ℝ) ≤ (Q : ℝ) := by
          have : H ≤ Q := le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_right (by omega) (by omega))
          exact_mod_cast this
        linarith [Real.log_le_log (by positivity : (0 : ℝ) < (H : ℝ)) hHQ]
      have hlogN : 1 + Real.log ((N₁ + N : ℕ) : ℝ) ≤ (2 * (q : ℝ) + 3) * Uν := by
        have hNQ' : ((N₁ + N : ℕ) : ℝ) ≤ (Q : ℝ) := by
          have : N₁ + N ≤ Q := le_trans (le_of_lt hNsum_lt) (Nat.pow_le_pow_right (by omega) (by omega))
          exact_mod_cast this
        linarith [Real.log_le_log (by exact_mod_cast hNsum_pos) hNQ']
      have heq : 32 * (4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
          ((M : ℝ) * (N : ℝ)) =
          128 * (1 / (H : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (1 / (M : ℝ)) *
            ((1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) := by ring
      rw [heq]
      have hlog_prod : (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ)) ≤
          (2 * (q : ℝ) + 3) ^ 2 * Uν ^ 2 := by
        have hnn1 : 0 ≤ 1 + Real.log (H : ℝ) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast hH1)]
        have hnn2 : 0 ≤ 1 + Real.log ((N₁ + N : ℕ) : ℝ) := by
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((N₁ + N : ℕ) : ℝ) by exact_mod_cast hNsum_pos)]
        calc _ ≤ ((2 * (q : ℝ) + 3) * Uν) * ((2 * (q : ℝ) + 3) * Uν) :=
              mul_le_mul hlogH hlogN hnn2 (by positivity)
          _ = _ := by ring
      have hfac1 : 128 * (1 / (H : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (1 / (M : ℝ)) ≤
          24576 * (q : ℝ) ^ 3 * (q : ℝ) ^ (-(1 - 3 / 2 * β) * (ν : ℝ)) := by
        have h1 : 128 * (1 / (H : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (1 / (M : ℝ)) ≤
            128 * (12 * (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hH_inv (by norm_num)) hQN_le (by positivity) (by positivity))
            hM_inv (by positivity) (by positivity)
        have h2 : 128 * (12 * (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) =
            24576 * (q : ℝ) ^ 3 * (q : ℝ) ^ (-(1 - 3 / 2 * β) * (ν : ℝ)) := by
          have hr : (q : ℝ) ^ (-β * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
              (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) = (q : ℝ) ^ (-(1 - 3 / 2 * β) * (ν : ℝ)) := by
            rw [← Real.rpow_add hqR_pos, ← Real.rpow_add hqR_pos]; congr 1; ring
          calc _ = 24576 * (q : ℝ) ^ 3 * ((q : ℝ) ^ (-β * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
                (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) := by ring
            _ = _ := by rw [hr]
        linarith
      have hcoef : 24576 * (q : ℝ) ^ 3 * (2 * (q : ℝ) + 3) ^ 2 ≤ A_tot := by
        dsimp only [A_tot]; linarith only [hA1, hA2, hA4, hA5, hA6]
      calc _ ≤ (24576 * (q : ℝ) ^ 3 * (q : ℝ) ^ (-(1 - 3 / 2 * β) * (ν : ℝ))) *
                ((2 * (q : ℝ) + 3) ^ 2 * Uν ^ 2) :=
              mul_le_mul hfac1 hlog_prod (by
                have h1 := Real.log_nonneg (show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast hH1)
                have h2 := Real.log_nonneg (show (1 : ℝ) ≤ ((N₁ + N : ℕ) : ℝ) by exact_mod_cast hNsum_pos)
                positivity) (by positivity)
        _ = (24576 * (q : ℝ) ^ 3 * (2 * (q : ℝ) + 3) ^ 2) * Uν ^ 2 * (q : ℝ) ^ (-(1 - 3 / 2 * β) * (ν : ℝ)) := by ring
        _ ≤ A_tot * Uν ^ (q + 2) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
              mul_le_mul (mul_le_mul hcoef (hU_pow 2 (by omega)) (by positivity) (le_of_lt hAtot_pos))
                (hE_le (1 - 3 / 2 * β) (by linarith)) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    have hT2 :
        8 * ((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) /
          ((M : ℝ) * (N : ℝ)) ≤ (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have hQsplit : (Q : ℝ) ^ (1 - δ₁) = (Q : ℝ) * (Q : ℝ) ^ (-δ₁) := by
        rw [sub_eq_add_neg, Real.rpow_add (by positivity : (0 : ℝ) < (Q : ℝ)), Real.rpow_one]
      have hQneg : (Q : ℝ) ^ (-δ₁) ≤ (q : ℝ) ^ (-δ₁ * (ν : ℝ)) := by
        rw [hQ_eq, ← Real.rpow_mul (Nat.cast_nonneg q)]
        exact Real.rpow_le_rpow_of_exponent_le hqR_ge1
          (by have : (ν : ℝ) ≤ (lam : ℝ) := by exact_mod_cast (by omega : ν ≤ lam)
              nlinarith only [this, hδ₁_pos])
      have heq : 8 * ((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) /
            ((M : ℝ) * (N : ℝ)) =
          8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (q : ℝ) ^ 2 *
            (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (-δ₁) := by rw [hQsplit]; ring
      rw [heq]
      have hfac : 8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (q : ℝ) ^ 2 *
            (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (-δ₁) ≤
          (160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3)) * Uν * (q : ℝ) ^ (-(δ₁ - 9 / 2 * β) * (ν : ℝ)) := by
        have h1 : 8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (q : ℝ) ^ 2 *
              (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (-δ₁) ≤
            8 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) * (q : ℝ) ^ 2 *
            ((2 * (q : ℝ) + 3) * Uν) * (q : ℝ) ^ (-δ₁ * (ν : ℝ)) := by
          have hlog_nn : 0 ≤ 3 + Real.log (Q : ℝ) := by
            linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast pow_pos (by omega : 0 < q) lam)]
          refine mul_le_mul ?_ hQneg (Real.rpow_nonneg (Nat.cast_nonneg Q) _) (by positivity)
          refine mul_le_mul ?_ hlogQ_le hlog_nn (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hKQM_le (by norm_num)) hQN_le (by positivity) (by positivity)
        have h2 : 8 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) * (q : ℝ) ^ 2 *
            ((2 * (q : ℝ) + 3) * Uν) * (q : ℝ) ^ (-δ₁ * (ν : ℝ)) =
            (160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3)) * Uν * (q : ℝ) ^ (-(δ₁ - 9 / 2 * β) * (ν : ℝ)) := by
          have hr : (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
              (q : ℝ) ^ (-δ₁ * (ν : ℝ)) = (q : ℝ) ^ (-(δ₁ - 9 / 2 * β) * (ν : ℝ)) := by
            rw [← Real.rpow_add hqR_pos, ← Real.rpow_add hqR_pos]; congr 1; ring
          calc _ = (160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3)) * Uν *
                ((q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
                  (q : ℝ) ^ (-δ₁ * (ν : ℝ))) := by ring
            _ = _ := by rw [hr]
        linarith
      have hcoef : 160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3) ≤ A_tot := by
        dsimp only [A_tot]; linarith only [hA1, hA2, hA3, hA5, hA6]
      calc _ ≤ (160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3)) * Uν ^ 1 * (q : ℝ) ^ (-(δ₁ - 9 / 2 * β) * (ν : ℝ)) := by
              simpa only [pow_one] using hfac
        _ ≤ A_tot * Uν ^ (q + 2) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
              mul_le_mul (mul_le_mul hcoef (hU_pow 1 (by omega)) (by positivity) (le_of_lt hAtot_pos))
                (hE_le (δ₁ - 9 / 2 * β) (by linarith)) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    have hT3 :
        8 * ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) /
          ((M : ℝ) * (N : ℝ)) ≤ (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have hDQ : D * (Q : ℝ) ^ (1 - δ₁) = (Q : ℝ) * (Q : ℝ) ^ (-(δ₁ / 2)) := by
        dsimp only [D]
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (Q : ℝ)),
          show δ₁ / 2 + (1 - δ₁) = 1 + -(δ₁ / 2) by ring,
          Real.rpow_add (by positivity : (0 : ℝ) < (Q : ℝ)), Real.rpow_one]
      have hQneg : (Q : ℝ) ^ (-(δ₁ / 2)) ≤ (q : ℝ) ^ (-(δ₁ / 2) * (ν : ℝ)) := by
        rw [hQ_eq, ← Real.rpow_mul (Nat.cast_nonneg q)]
        exact Real.rpow_le_rpow_of_exponent_le hqR_ge1
          (by have : (ν : ℝ) ≤ (lam : ℝ) := by exact_mod_cast (by omega : ν ≤ lam)
              nlinarith only [this, hδ₁_pos])
      have heq : 8 * ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) /
            ((M : ℝ) * (N : ℝ)) =
          8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (-(δ₁ / 2)) := by
        have hNne : (N : ℝ) ≠ 0 := by positivity
        calc _ = 8 * ((M / Q + 1 : ℕ) : ℝ) * (D * (Q : ℝ) ^ (1 - δ₁)) * (N : ℝ) * (q : ℝ) ^ 2 /
              ((M : ℝ) * (N : ℝ)) := by ring
          _ = 8 * ((M / Q + 1 : ℕ) : ℝ) * ((Q : ℝ) * (Q : ℝ) ^ (-(δ₁ / 2))) * (N : ℝ) * (q : ℝ) ^ 2 /
              ((M : ℝ) * (N : ℝ)) := by rw [hDQ]
          _ = _ := by field_simp [hNne]
      rw [heq]
      have hfac : 8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (-(δ₁ / 2)) ≤
          (40 * (q : ℝ) ^ 3) * (q : ℝ) ^ (-(δ₁ / 2 - 9 / 4 * β) * (ν : ℝ)) := by
        have h1 : 8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (-(δ₁ / 2)) ≤
            8 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) * (q : ℝ) ^ 2 *
            (q : ℝ) ^ (-(δ₁ / 2) * (ν : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKQM_le (by norm_num)) (by positivity))
            hQneg (Real.rpow_nonneg (Nat.cast_nonneg Q) _) (by positivity)
        have h2 : 8 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) * (q : ℝ) ^ 2 *
            (q : ℝ) ^ (-(δ₁ / 2) * (ν : ℝ)) =
            (40 * (q : ℝ) ^ 3) * (q : ℝ) ^ (-(δ₁ / 2 - 9 / 4 * β) * (ν : ℝ)) := by
          have hr : (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ (-(δ₁ / 2) * (ν : ℝ)) =
              (q : ℝ) ^ (-(δ₁ / 2 - 9 / 4 * β) * (ν : ℝ)) := by
            rw [← Real.rpow_add hqR_pos]; congr 1; ring
          calc _ = (40 * (q : ℝ) ^ 3) * ((q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ (-(δ₁ / 2) * (ν : ℝ))) := by ring
            _ = _ := by rw [hr]
        linarith
      have hcoef : 40 * (q : ℝ) ^ 3 ≤ A_tot := by
        dsimp only [A_tot]; linarith only [hA1, hA2, hA3, hA4, hA6]
      have h3 : (1 : ℝ) ≤ Uν ^ (q + 2) := one_le_pow₀ hUν_ge1
      calc _ ≤ (40 * (q : ℝ) ^ 3) * (q : ℝ) ^ (-(δ₁ / 2 - 9 / 4 * β) * (ν : ℝ)) := hfac
        _ ≤ (A_tot * Uν ^ (q + 2)) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
              mul_le_mul (by nlinarith only [hcoef, h3, hAtot_pos])
                (hE_le (δ₁ / 2 - 9 / 4 * β) (by linarith)) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    have hT4 :
        8 * ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
          (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (R : ℝ)) ^ (-η₂)) /
          ((M : ℝ) * (N : ℝ)) ≤ (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have hDR_ge : (q : ℝ) ^ ((δ₁ / 4) * (ν : ℝ)) ≤ D / (R : ℝ) := by
        have hD_ge : (q : ℝ) ^ ((δ₁ / 2) * (ν : ℝ)) ≤ D := by
          dsimp only [D]; rw [hQ_eq, ← Real.rpow_mul (Nat.cast_nonneg q)]
          exact Real.rpow_le_rpow_of_exponent_le hqR_ge1
            (by have : (ν : ℝ) ≤ (lam : ℝ) := by exact_mod_cast (by omega : ν ≤ lam)
                nlinarith only [this, hδ₁_pos])
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (R : ℝ))]
        calc (q : ℝ) ^ ((δ₁ / 4) * (ν : ℝ)) * (R : ℝ)
            ≤ (q : ℝ) ^ ((δ₁ / 4) * (ν : ℝ)) * (q : ℝ) ^ (β * (ν : ℝ)) :=
              mul_le_mul_of_nonneg_left hR_le (by positivity)
          _ = (q : ℝ) ^ ((δ₁ / 4 + β) * (ν : ℝ)) := by rw [← Real.rpow_add hqR_pos]; congr 1; ring
          _ ≤ (q : ℝ) ^ ((δ₁ / 2) * (ν : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hqR_ge1
                (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg ν))
          _ ≤ D := hD_ge
      have hDR_pow : (D / (R : ℝ)) ^ (-η₂) ≤ (q : ℝ) ^ (-(δ₁ * η₂ / 4) * (ν : ℝ)) := by
        have hbase_pos : 0 < (q : ℝ) ^ ((δ₁ / 4) * (ν : ℝ)) := Real.rpow_pos_of_pos hqR_pos _
        have h1 : (D / (R : ℝ)) ^ (-η₂) ≤ ((q : ℝ) ^ ((δ₁ / 4) * (ν : ℝ))) ^ (-η₂) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hbase_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos η₂)
            (Real.rpow_le_rpow (le_of_lt hbase_pos) hDR_ge (le_of_lt hη₂_pos))
        have h2 : ((q : ℝ) ^ ((δ₁ / 4) * (ν : ℝ))) ^ (-η₂) = (q : ℝ) ^ (-(δ₁ * η₂ / 4) * (ν : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; ring
        linarith
      have heq : 8 * ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
            (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (R : ℝ)) ^ (-η₂)) /
            ((M : ℝ) * (N : ℝ)) =
          80 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) *
            ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (D / (R : ℝ)) ^ (-η₂) := by ring
      rw [heq]
      have hfac :
          80 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) *
            ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (D / (R : ℝ)) ^ (-η₂) ≤
          (1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * C₂) * Uν ^ (q + 2) *
            (q : ℝ) ^ (-(δ₁ * η₂ / 4 - 9 / 2 * β) * (ν : ℝ)) := by
        have h1 :
            80 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) *
              ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (D / (R : ℝ)) ^ (-η₂) ≤
            80 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            ((2 * (q : ℝ) + 1) ^ (q + 1) * Uν ^ (q + 1)) * ((2 * (q : ℝ) + 3) * Uν) * C₂ *
            (q : ℝ) ^ (-(δ₁ * η₂ / 4) * (ν : ℝ)) := by
          refine mul_le_mul ?_ hDR_pow (Real.rpow_nonneg (by positivity) _) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hC₂_pos)
          refine mul_le_mul ?_ hJ_le (by positivity) (by positivity)
          refine mul_le_mul ?_ hlam_pow (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hKQM_le (by norm_num)) hQN_le (by positivity) (by positivity)
        have h2 :
            80 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            ((2 * (q : ℝ) + 1) ^ (q + 1) * Uν ^ (q + 1)) * ((2 * (q : ℝ) + 3) * Uν) * C₂ *
            (q : ℝ) ^ (-(δ₁ * η₂ / 4) * (ν : ℝ)) =
            (1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * C₂) * Uν ^ (q + 2) *
              (q : ℝ) ^ (-(δ₁ * η₂ / 4 - 9 / 2 * β) * (ν : ℝ)) := by
          have hr : (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
              (q : ℝ) ^ (-(δ₁ * η₂ / 4) * (ν : ℝ)) = (q : ℝ) ^ (-(δ₁ * η₂ / 4 - 9 / 2 * β) * (ν : ℝ)) := by
            rw [← Real.rpow_add hqR_pos, ← Real.rpow_add hqR_pos]; congr 1; ring
          rw [show q + 2 = (q + 1) + 1 by omega, pow_succ Uν (q + 1)]
          calc _ = (1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * C₂) * (Uν ^ (q + 1) * Uν) *
                ((q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
                  (q : ℝ) ^ (-(δ₁ * η₂ / 4) * (ν : ℝ))) := by ring
            _ = _ := by rw [hr]
        linarith
      have hcoef : 1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * C₂ ≤ A_tot := by
        dsimp only [A_tot]; linarith only [hA1, hA2, hA3, hA4, hA5]
      calc _ ≤ (1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * C₂) * Uν ^ (q + 2) *
                (q : ℝ) ^ (-(δ₁ * η₂ / 4 - 9 / 2 * β) * (ν : ℝ)) := hfac
        _ ≤ A_tot * Uν ^ (q + 2) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity))
                (hE_le (δ₁ * η₂ / 4 - 9 / 2 * β) (by linarith)) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    linarith
  have hpow4 : ‖∑ m ∈ Finset.Ico M₁ (M₁ + M), ∑ n ∈ Finset.Ico N₁ (N₁ + N),
        a m * b n * fDigit q α (m * n)‖ ^ 4 ≤
      ((M : ℝ) * (N : ℝ) * (q : ℝ) ^ (-β_rect * (ν : ℝ))) ^ 4 := by
    have hsplit_raw :
        2 / (R : ℝ) +
        8 * (((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) +
          ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
          ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
            (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (R : ℝ)) ^ (-η₂))) /
            ((M : ℝ) * (N : ℝ)) +
        32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ) +
          4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
            ((M : ℝ) * (N : ℝ)) ≤
        (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have heq :
          2 / (R : ℝ) +
          8 * (((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) +
            ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
            ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
              (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (R : ℝ)) ^ (-η₂))) /
              ((M : ℝ) * (N : ℝ)) +
          32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ) +
            4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
              ((M : ℝ) * (N : ℝ)) =
          2 / (R : ℝ) +
          8 * ((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) /
              ((M : ℝ) * (N : ℝ)) +
          8 * ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) /
              ((M : ℝ) * (N : ℝ)) +
          8 * ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
              (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (R : ℝ)) ^ (-η₂)) /
              ((M : ℝ) * (N : ℝ)) +
          32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ)) / ((M : ℝ) * (N : ℝ)) +
          32 * (4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
              ((M : ℝ) * (N : ℝ)) := by ring
      rw [heq]; exact hbracket
    have h4 : ((M : ℝ) * (N : ℝ) * (q : ℝ) ^ (-β_rect * (ν : ℝ))) ^ 4 =
        ((M : ℝ) * (N : ℝ)) ^ 4 * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (-β_rect * (ν : ℝ))) 4,
        ← Real.rpow_mul (Nat.cast_nonneg q)]
      congr 2; dsimp only [β_rect]; push_cast; ring
    rw [h4]
    exact le_trans hraw (mul_le_mul_of_nonneg_left hsplit_raw (by positivity))
  have hnorm_le : ‖∑ m ∈ Finset.Ico M₁ (M₁ + M), ∑ n ∈ Finset.Ico N₁ (N₁ + N),
        a m * b n * fDigit q α (m * n)‖ ≤
      (M : ℝ) * (N : ℝ) * (q : ℝ) ^ (-β_rect * (ν : ℝ)) := by
    by_contra hlt
    push Not at hlt
    have h4lt := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    linarith
  have hrpow_N : (q : ℝ) ^ (-β_rect * (ν : ℝ)) ≤ ((N₁ + N : ℕ) : ℝ) ^ (-β_rect) := by
    have hltR : ((N₁ + N : ℕ) : ℝ) ≤ (q : ℝ) ^ (ν : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast le_of_lt hNsum_lt
    have hpos : (0 : ℝ) < ((N₁ + N : ℕ) : ℝ) := by exact_mod_cast hNsum_pos
    have h1 : ((q : ℝ) ^ (ν : ℝ)) ^ (-β_rect) ≤ ((N₁ + N : ℕ) : ℝ) ^ (-β_rect) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hpos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos β_rect)
        (Real.rpow_le_rpow (le_of_lt hpos) hltR (le_of_lt hβr_pos))
    have h2 : ((q : ℝ) ^ (ν : ℝ)) ^ (-β_rect) = (q : ℝ) ^ (-β_rect * (ν : ℝ)) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; ring
    linarith
  exact le_trans hnorm_le (mul_le_mul_of_nonneg_left hrpow_N (by positivity))


-- Single dyadic box hyperbola bound (assuming L₁ ≤ K₁)
lemma type2_dyadic_box_ordered {q : ℕ} (hq : 2 ≤ q) (α : ℝ)
    (a b : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ l, ‖b l‖ ≤ 1)
    {β_rect : ℝ} {ν₀ : ℕ} (hβ_pos : 0 < β_rect)
    (hrect : ∀ (M₁ M N₁ N : ℕ) (τ : ℝ),
      1 ≤ M → 1 ≤ N₁ → 1 ≤ N → 1 ≤ τ →
      ν₀ ≤ Nat.log q (N₁ + N) + 1 →
      ((N₁ + N : ℕ) : ℝ) ≤ 4 * τ * (M : ℝ) →
      ((N₁ + N : ℕ) : ℝ) ≤ 4 * τ * (N : ℝ) →
      τ ≤ (q : ℝ) ^ (2 * β_rect * ((Nat.log q (N₁ + N) + 1 : ℕ) : ℝ)) →
      ‖∑ m ∈ Finset.Ico M₁ (M₁ + M), ∑ n ∈ Finset.Ico N₁ (N₁ + N),
          a m * b n * fDigit q α (m * n)‖ ≤
        (M : ℝ) * (N : ℝ) * ((N₁ + N : ℕ) : ℝ) ^ (-β_rect))
    {N K₁ K₂ L₁ L₂ T : ℕ}
    (hN1 : 1 ≤ N) (hL1 : 1 ≤ L₁) (hLK : L₁ ≤ K₁)
    (hK2 : K₂ ≤ 2 * K₁) (hL2 : L₂ ≤ 2 * L₁)
    (hT1 : 1 ≤ T)
    (hν_L1 : ν₀ ≤ Nat.log q L₁ + 1)
    (hT_sq : ((T : ℝ) ^ 2) ≤ (q : ℝ) ^ (2 * β_rect * ((Nat.log q L₁ + 1 : ℕ) : ℝ))) :
    ‖∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
        a k * b l * fDigit q α (k * l)‖ ≤
      4 * (N : ℝ) / (T : ℝ) +
      4 * (T : ℝ) * Real.sqrt (N : ℝ) +
      4 * (T : ℝ) * ((N : ℝ) / (L₁ : ℝ)) +
      (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hL1pos : (0 : ℝ) < (L₁ : ℝ) := by positivity
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hrhs_nn : 0 ≤ 4 * (N : ℝ) / (T : ℝ) + 4 * (T : ℝ) * Real.sqrt (N : ℝ) +
      4 * (T : ℝ) * ((N : ℝ) / (L₁ : ℝ)) + (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
    have : 0 ≤ (L₁ : ℝ) ^ (-β_rect) := Real.rpow_nonneg (Nat.cast_nonneg L₁) _
    positivity
  -- Trivial case: K₁ * L₁ > N → filter is empty
  by_cases hgtN : N < K₁ * L₁
  · have hzero : ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
        a k * b l * fDigit q α (k * l) = 0 := by
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl => ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk hl
      have : K₁ * L₁ ≤ k * l := Nat.mul_le_mul hk.1 hl.1.1
      omega
    rw [hzero, norm_zero]; exact hrhs_nn
  push Not at hgtN
  have hL1_sq : (L₁ : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : L₁ * L₁ ≤ N := le_trans (Nat.mul_le_mul_right L₁ hLK) hgtN
    have h2 : (L₁ : ℝ) ^ 2 ≤ (N : ℝ) := by rw [sq]; exact_mod_cast h1
    exact Real.le_sqrt_of_sq_le h2
  have hK1_le : (K₁ : ℝ) ≤ (N : ℝ) / (L₁ : ℝ) := by
    rw [le_div_iff₀ hL1pos]; exact_mod_cast hgtN
  set K := K₂ - K₁
  set L := L₂ - L₁
  have hK_le : K ≤ K₁ := by omega
  have hL_le : L ≤ L₁ := by omega
  -- Helper: trivial box bound ≤ K * L
  have htriv : ‖∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
        a k * b l * fDigit q α (k * l)‖ ≤ (K : ℝ) * (L : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.Ico K₁ K₂, ‖∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
              a k * b l * fDigit q α (k * l)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ico K₁ K₂, (L : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc _ ≤ ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
                      ‖a k * b l * fDigit q α (k * l)‖ := norm_sum_le _ _
              _ ≤ ∑ _l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), (1 : ℝ) :=
                    Finset.sum_le_sum fun l _ => by
                      rw [norm_mul, norm_mul, norm_fDigit, mul_one]
                      calc ‖a k‖ * ‖b l‖ ≤ 1 * 1 := mul_le_mul (ha k) (hb l) (norm_nonneg _) zero_le_one
                        _ = 1 := one_mul 1
              _ = (((Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N)).card : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              _ ≤ (L : ℝ) := by
                    have h1 : ((Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N)).card ≤ L := by
                      have := Finset.card_filter_le (Finset.Ico L₁ L₂) (fun l => k * l ≤ N)
                      rw [Nat.card_Ico] at this; exact this
                    exact_mod_cast h1
      _ = (K : ℝ) * (L : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hterm_nn1 : 0 ≤ 4 * (N : ℝ) / (T : ℝ) := by positivity
  have hterm_nn2 : 0 ≤ (T : ℝ) * Real.sqrt (N : ℝ) := by positivity
  have hterm_nn3 : 0 ≤ (T : ℝ) * ((N : ℝ) / (L₁ : ℝ)) := by positivity
  have hterm_nn4 : 0 ≤ (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := mul_nonneg hNnn (Real.rpow_nonneg (Nat.cast_nonneg L₁) _)
  -- Degenerate subcases handled trivially
  by_cases hK_small : K < 2 * T
  · have h1 : (K : ℝ) * (L : ℝ) ≤ 2 * (T : ℝ) * Real.sqrt (N : ℝ) := by
      have hKR : (K : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast le_of_lt hK_small
      have hLR : (L : ℝ) ≤ Real.sqrt (N : ℝ) := le_trans (by exact_mod_cast hL_le) hL1_sq
      exact mul_le_mul hKR hLR (Nat.cast_nonneg L) (by positivity)
    linarith only [htriv, h1, hterm_nn1, hterm_nn2, hterm_nn3, hterm_nn4]
  by_cases hL_small : L < 2 * T
  · have h1 : (K : ℝ) * (L : ℝ) ≤ 2 * (T : ℝ) * ((N : ℝ) / (L₁ : ℝ)) := by
      have hKR : (K : ℝ) ≤ (N : ℝ) / (L₁ : ℝ) := le_trans (by exact_mod_cast hK_le) hK1_le
      have hLR : (L : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast le_of_lt hL_small
      calc (K : ℝ) * (L : ℝ) ≤ ((N : ℝ) / (L₁ : ℝ)) * (2 * (T : ℝ)) :=
            mul_le_mul hKR hLR (Nat.cast_nonneg L) (by positivity)
        _ = _ := by ring
    linarith only [htriv, h1, hterm_nn1, hterm_nn2, hterm_nn3, hterm_nn4]
  by_cases hK_thin : K * T < K₁
  · have h1 : (K : ℝ) * (L : ℝ) ≤ (N : ℝ) / (T : ℝ) := by
      rw [le_div_iff₀ hTpos]
      have hnat : K * L * T ≤ N := by
        calc K * L * T = (K * T) * L := by ring
          _ ≤ K₁ * L₁ := Nat.mul_le_mul (le_of_lt hK_thin) hL_le
          _ ≤ N := hgtN
      exact_mod_cast hnat
    have h4NT : (N : ℝ) / (T : ℝ) ≤ 4 * (N : ℝ) / (T : ℝ) := by
      rw [mul_div_assoc]
      have hnn : 0 ≤ (N : ℝ) / (T : ℝ) := by positivity
      linarith
    linarith only [htriv, h1, h4NT, hterm_nn2, hterm_nn3, hterm_nn4]
  push Not at hK_small hL_small hK_thin
  -- Main case: partition Ico K₁ K₂ into T blocks of length ΔK = K / T plus remainder
  set ΔK := K / T
  have hΔK_ge2 : 2 ≤ ΔK := by
    have : 2 * T ≤ K := hK_small
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hΔK_pos : 1 ≤ ΔK := by omega
  have hTΔK_le : T * ΔK ≤ K := Nat.mul_div_le K T
  have hrem_lt : K - T * ΔK < T := by
    have h1 : T * ΔK + K % T = K := Nat.div_add_mod K T
    have h2 : K % T < T := Nat.mod_lt K (by omega)
    omega
  have hK1_le_2T2ΔK : K₁ ≤ 2 * T * T * ΔK := by
    have hK_le_2TΔK : K ≤ 2 * T * ΔK := by
      have h1 : T * ΔK + K % T = K := Nat.div_add_mod K T
      have h2 : K % T < T := Nat.mod_lt K (by omega)
      nlinarith only [h1, h2, hΔK_ge2, hT1]
    have h3 : K * T ≤ (2 * T * ΔK) * T := Nat.mul_le_mul_right T hK_le_2TΔK
    calc K₁ ≤ K * T := hK_thin
      _ ≤ (2 * T * ΔK) * T := h3
      _ = 2 * T * T * ΔK := by ring
  -- Split outer k-sum into T blocks + remainder
  have hsplit_k :
      ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
        a k * b l * fDigit q α (k * l) =
      (∑ j ∈ range T, ∑ k ∈ Finset.Ico (K₁ + j * ΔK) (K₁ + (j + 1) * ΔK),
        ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l)) +
      (∑ k ∈ Finset.Ico (K₁ + T * ΔK) K₂,
        ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l)) := by
    have hpart : ∀ m : ℕ,
        ∑ k ∈ Finset.Ico K₁ (K₁ + m * ΔK),
          ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l) =
        ∑ j ∈ range m, ∑ k ∈ Finset.Ico (K₁ + j * ΔK) (K₁ + (j + 1) * ΔK),
          ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hIco : Finset.Ico K₁ (K₁ + (m + 1) * ΔK) =
            Finset.Ico K₁ (K₁ + m * ΔK) ∪ Finset.Ico (K₁ + m * ΔK) (K₁ + (m + 1) * ΔK) := by
          ext k; simp only [Finset.mem_union, Finset.mem_Ico]
          have : (m + 1) * ΔK = m * ΔK + ΔK := by ring
          omega
        have hdisj : Disjoint (Finset.Ico K₁ (K₁ + m * ΔK)) (Finset.Ico (K₁ + m * ΔK) (K₁ + (m + 1) * ΔK)) := by
          rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
        rw [hIco, Finset.sum_union hdisj]
    have hIco_all : Finset.Ico K₁ K₂ = Finset.Ico K₁ (K₁ + T * ΔK) ∪ Finset.Ico (K₁ + T * ΔK) K₂ := by
      ext k; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_all : Disjoint (Finset.Ico K₁ (K₁ + T * ΔK)) (Finset.Ico (K₁ + T * ΔK) K₂) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hIco_all, Finset.sum_union hdisj_all, hpart T]
  -- Remainder block norm ≤ T * √N
  have hrem_bd :
      ‖∑ k ∈ Finset.Ico (K₁ + T * ΔK) K₂,
        ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l)‖ ≤
      (T : ℝ) * Real.sqrt (N : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.Ico (K₁ + T * ΔK) K₂, (L : ℝ) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
            calc _ ≤ ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), (1 : ℝ) :=
                  le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => by
                    rw [norm_mul, norm_mul, norm_fDigit, mul_one]
                    calc ‖a k‖ * ‖b l‖ ≤ 1 * 1 := mul_le_mul (ha k) (hb l) (norm_nonneg _) zero_le_one
                      _ = 1 := one_mul 1)
              _ ≤ (L : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                    have h1 := Finset.card_filter_le (Finset.Ico L₁ L₂) (fun l => k * l ≤ N)
                    rw [Nat.card_Ico] at h1; exact_mod_cast h1
      _ = ((K₂ - (K₁ + T * ΔK) : ℕ) : ℝ) * (L : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (T : ℝ) * Real.sqrt (N : ℝ) := by
            have h1 : ((K₂ - (K₁ + T * ΔK) : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : K₂ - (K₁ + T * ΔK) ≤ T)
            have h2 : (L : ℝ) ≤ Real.sqrt (N : ℝ) := le_trans (by exact_mod_cast hL_le) hL1_sq
            exact mul_le_mul h1 h2 (Nat.cast_nonneg L) (by positivity)
  -- For each j ∈ range T, split into pure rectangle + boundary strip
  have hj_bd : ∀ j ∈ range T,
      ‖∑ k ∈ Finset.Ico (K₁ + j * ΔK) (K₁ + (j + 1) * ΔK),
        ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l)‖ ≤
      (ΔK : ℝ) * ((N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK) : ℕ) : ℝ) +
      (ΔK : ℝ) * ((L₁ / T : ℕ) : ℝ) +
      (ΔK : ℝ) * (L₁ : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
    intro j _
    set k_lo := K₁ + j * ΔK
    set k_hi := K₁ + (j + 1) * ΔK
    set L_cut := max L₁ (min L₂ (N / k_hi + 1))
    -- Split l-filter into Ico L₁ L_cut (pure rectangle) and boundary l ≥ L_cut
    have hsplit_l : ∀ k ∈ Finset.Ico k_lo k_hi,
        (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N) =
        Finset.Ico L₁ L_cut ∪ (Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hl1, hl2⟩, hkl⟩
        by_cases hlt : l < L_cut
        · exact Or.inl ⟨hl1, hlt⟩
        · exact Or.inr ⟨⟨by omega, hl2⟩, hkl⟩
      · rintro (⟨hl1, hlt⟩ | ⟨⟨hge, hl2⟩, hkl⟩)
        · have hl2 : l < L₂ := by dsimp only [L_cut] at hlt; omega
          have hkl : k * l ≤ N := by
            have hle_div : l ≤ N / k_hi := by dsimp only [L_cut] at hlt; omega
            calc k * l ≤ k_hi * l := Nat.mul_le_mul_right l (le_of_lt hk.2)
              _ ≤ k_hi * (N / k_hi) := Nat.mul_le_mul_left k_hi hle_div
              _ ≤ N := Nat.mul_div_le N k_hi
          exact ⟨⟨hl1, hl2⟩, hkl⟩
        · exact ⟨⟨by dsimp only [L_cut] at hge; omega, hl2⟩, hkl⟩
    have hdisj_l : ∀ k, Disjoint (Finset.Ico L₁ L_cut) ((Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N)) := by
      intro k; rw [Finset.disjoint_left]; intro l h1 h2
      simp only [Finset.mem_Ico, Finset.mem_filter] at h1 h2; omega
    have hsum_eq :
        ∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
          a k * b l * fDigit q α (k * l) =
        (∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ Finset.Ico L₁ L_cut, a k * b l * fDigit q α (k * l)) +
        (∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ (Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N),
          a k * b l * fDigit q α (k * l)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hsplit_l k hk, Finset.sum_union (hdisj_l k)]
    rw [hsum_eq]
    -- Boundary strip norm ≤ ΔK * (N / k_lo - N / k_hi)
    have hbdry :
        ‖∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ (Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N),
          a k * b l * fDigit q α (k * l)‖ ≤
        (ΔK : ℝ) * ((N / k_lo - N / k_hi : ℕ) : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.Ico k_lo k_hi, ((N / k_lo - N / k_hi : ℕ) : ℝ) := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
              simp only [Finset.mem_Ico] at hk
              have hsub : (Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N) ⊆
                  Finset.Ico (N / k_hi + 1) (N / k_lo + 1) := by
                intro l hl
                simp only [Finset.mem_filter, Finset.mem_Ico] at hl ⊢
                have hl_le : l ≤ N / k_lo := by
                  rw [Nat.le_div_iff_mul_le (by omega)]
                  calc l * k_lo = k_lo * l := mul_comm _ _
                    _ ≤ k * l := Nat.mul_le_mul_right l hk.1
                    _ ≤ N := hl.2
                have hl_ge : N / k_hi + 1 ≤ l := by dsimp only [L_cut] at hl; omega
                omega
              calc _ ≤ ∑ l ∈ (Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N), (1 : ℝ) :=
                    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => by
                      rw [norm_mul, norm_mul, norm_fDigit, mul_one]
                      calc ‖a k‖ * ‖b l‖ ≤ 1 * 1 := mul_le_mul (ha k) (hb l) (norm_nonneg _) zero_le_one
                        _ = 1 := one_mul 1)
                _ ≤ ((N / k_lo - N / k_hi : ℕ) : ℝ) := by
                      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                      have h1 := Finset.card_le_card hsub
                      rw [Nat.card_Ico] at h1
                      have h2 : N / k_lo + 1 - (N / k_hi + 1) = N / k_lo - N / k_hi := by omega
                      rw [h2] at h1; exact_mod_cast h1
        _ = (ΔK : ℝ) * ((N / k_lo - N / k_hi : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, show k_hi - k_lo = ΔK by dsimp only [k_lo, k_hi]; ring_nf; omega,
                nsmul_eq_mul]
    -- Pure rectangle norm
    set N_j := L_cut - L₁
    have hrect_eq : Finset.Ico k_lo k_hi = Finset.Ico k_lo (k_lo + ΔK) := by
      congr 1; dsimp only [k_lo, k_hi]; ring
    have hrect_l : Finset.Ico L₁ L_cut = Finset.Ico L₁ (L₁ + N_j) := by
      congr 1; dsimp only [N_j, L_cut]; omega
    have hrect_bd :
        ‖∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ Finset.Ico L₁ L_cut, a k * b l * fDigit q α (k * l)‖ ≤
        (ΔK : ℝ) * ((L₁ / T : ℕ) : ℝ) + (ΔK : ℝ) * (L₁ : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
      have hrp_nn : 0 ≤ (L₁ : ℝ) ^ (-β_rect) := Real.rpow_nonneg (Nat.cast_nonneg L₁) _
      by_cases hNj_small : N_j ≤ L₁ / T
      · have h1 : ‖∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ Finset.Ico L₁ L_cut, a k * b l * fDigit q α (k * l)‖ ≤
            (ΔK : ℝ) * (N_j : ℝ) := by
          rw [hrect_eq, hrect_l]
          calc _ ≤ ∑ _k ∈ Finset.Ico k_lo (k_lo + ΔK), (N_j : ℝ) := by
                  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
                  calc _ ≤ ∑ _l ∈ Finset.Ico L₁ (L₁ + N_j), (1 : ℝ) :=
                        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => by
                          rw [norm_mul, norm_mul, norm_fDigit, mul_one]
                          calc ‖a k‖ * ‖b l‖ ≤ 1 * 1 := mul_le_mul (ha k) (hb l) (norm_nonneg _) zero_le_one
                            _ = 1 := one_mul 1)
                    _ = (N_j : ℝ) := by simp
            _ = (ΔK : ℝ) * (N_j : ℝ) := by simp
        have h2 : (ΔK : ℝ) * (N_j : ℝ) ≤ (ΔK : ℝ) * ((L₁ / T : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hNj_small) (Nat.cast_nonneg ΔK)
        nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg ΔK) (Nat.cast_nonneg L₁)) hrp_nn]
      · push Not at hNj_small
        have hNj1 : 1 ≤ N_j := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hNj_small)
        have hNj_le_L1 : N_j ≤ L₁ := by dsimp only [N_j, L_cut]; omega
        have hL1Nj_le : L₁ + N_j ≤ 2 * L₁ := by omega
        have hτ_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hT1)
        have hν_ge : ν₀ ≤ Nat.log q (L₁ + N_j) + 1 :=
          le_trans hν_L1 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
        have hM_lb : ((L₁ + N_j : ℕ) : ℝ) ≤ 4 * ((T : ℝ) ^ 2) * (ΔK : ℝ) := by
          have hnat : L₁ + N_j ≤ 4 * T * T * ΔK := by
            calc L₁ + N_j ≤ 2 * L₁ := hL1Nj_le
              _ ≤ 2 * K₁ := Nat.mul_le_mul_left 2 hLK
              _ ≤ 2 * (2 * T * T * ΔK) := Nat.mul_le_mul_left 2 hK1_le_2T2ΔK
              _ = 4 * T * T * ΔK := by ring
          have hR : ((L₁ + N_j : ℕ) : ℝ) ≤ ((4 * T * T * ΔK : ℕ) : ℝ) := by exact_mod_cast hnat
          calc ((L₁ + N_j : ℕ) : ℝ) ≤ ((4 * T * T * ΔK : ℕ) : ℝ) := hR
            _ = 4 * ((T : ℝ) ^ 2) * (ΔK : ℝ) := by push_cast; ring
        have hN_lb : ((L₁ + N_j : ℕ) : ℝ) ≤ 4 * ((T : ℝ) ^ 2) * (N_j : ℝ) := by
          have hL1_le_2TNj : L₁ ≤ 2 * T * N_j := by
            have h1 := Nat.div_add_mod L₁ T
            have h2 : L₁ % T < T := Nat.mod_lt L₁ (by omega)
            have h3 : T * (L₁ / T) ≤ T * N_j := Nat.mul_le_mul_left T (le_of_lt hNj_small)
            have h4 : T ≤ T * N_j := Nat.le_mul_of_pos_right T hNj1
            calc L₁ = T * (L₁ / T) + L₁ % T := h1.symm
              _ ≤ T * N_j + T := Nat.add_le_add h3 (le_of_lt h2)
              _ ≤ T * N_j + T * N_j := Nat.add_le_add_left h4 _
              _ = 2 * T * N_j := by ring
          have hnat : L₁ + N_j ≤ 4 * T * T * N_j := by
            have hTge : T * N_j ≤ T * T * N_j := by
              calc T * N_j = 1 * (T * N_j) := (one_mul _).symm
                _ ≤ T * (T * N_j) := Nat.mul_le_mul_right _ hT1
                _ = T * T * N_j := by ring
            have h1 : L₁ + N_j ≤ 2 * L₁ := hL1Nj_le
            calc L₁ + N_j ≤ 2 * L₁ := h1
              _ ≤ 2 * (2 * T * N_j) := Nat.mul_le_mul_left 2 hL1_le_2TNj
              _ = 4 * (T * N_j) := by ring
              _ ≤ 4 * (T * T * N_j) := Nat.mul_le_mul_left 4 hTge
              _ = 4 * T * T * N_j := by ring
          have hR : ((L₁ + N_j : ℕ) : ℝ) ≤ ((4 * T * T * N_j : ℕ) : ℝ) := by exact_mod_cast hnat
          calc ((L₁ + N_j : ℕ) : ℝ) ≤ ((4 * T * T * N_j : ℕ) : ℝ) := hR
            _ = 4 * ((T : ℝ) ^ 2) * (N_j : ℝ) := by push_cast; ring
        have hτ_ub : ((T : ℝ) ^ 2) ≤ (q : ℝ) ^ (2 * β_rect * ((Nat.log q (L₁ + N_j) + 1 : ℕ) : ℝ)) := by
          refine le_trans hT_sq (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) ?_)
          have hlog : ((Nat.log q L₁ + 1 : ℕ) : ℝ) ≤ ((Nat.log q (L₁ + N_j) + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
          exact mul_le_mul_of_nonneg_left hlog (by linarith)
        have hr := hrect k_lo ΔK L₁ N_j ((T : ℝ) ^ 2) hΔK_pos hL1 hNj1 hτ_ge1 hν_ge hM_lb hN_lb hτ_ub
        rw [hrect_eq, hrect_l]
        have hrpow_le : ((L₁ + N_j : ℕ) : ℝ) ^ (-β_rect) ≤ (L₁ : ℝ) ^ (-β_rect) := by
          rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg L₁)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hL1pos β_rect)
            (Real.rpow_le_rpow (le_of_lt hL1pos) (by exact_mod_cast (by omega : L₁ ≤ L₁ + N_j)) (le_of_lt hβ_pos))
        have h1 : (ΔK : ℝ) * (N_j : ℝ) * ((L₁ + N_j : ℕ) : ℝ) ^ (-β_rect) ≤
            (ΔK : ℝ) * (L₁ : ℝ) * (L₁ : ℝ) ^ (-β_rect) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hNj_le_L1) (Nat.cast_nonneg ΔK))
            hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        have hnn : 0 ≤ (ΔK : ℝ) * ((L₁ / T : ℕ) : ℝ) := by positivity
        linarith
    exact le_trans (norm_add_le _ _) (by linarith)
  -- Sum hj_bd over j ∈ range T and telescope the boundary term!
  have hsum_j :
      ‖∑ j ∈ range T, ∑ k ∈ Finset.Ico (K₁ + j * ΔK) (K₁ + (j + 1) * ΔK),
        ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l)‖ ≤
      2 * (N : ℝ) / (T : ℝ) + (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
    have h1 := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hj_bd)
    simp_rw [Finset.sum_add_distrib] at h1
    -- Telescoping boundary sum: ∑_{j < T} (N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK)) = N / K₁ - N / (K₁ + T * ΔK) ≤ N / K₁
    have htele : ∑ j ∈ range T, ((N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK) : ℕ) : ℝ) ≤ (N : ℝ) / (K₁ : ℝ) := by
      have hnat : ∀ m : ℕ, ∑ j ∈ range m, (N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK)) =
          N / K₁ - N / (K₁ + m * ΔK) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hmono1 : N / (K₁ + (m + 1) * ΔK) ≤ N / (K₁ + m * ΔK) :=
            Nat.div_le_div_left (by nlinarith) (by omega)
          have hmono2 : N / (K₁ + m * ΔK) ≤ N / K₁ :=
            Nat.div_le_div_left (by omega) (by omega)
          omega
      have hcast : ∑ j ∈ range T, ((N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK) : ℕ) : ℝ) =
          ((N / K₁ - N / (K₁ + T * ΔK) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hnat T]
      rw [hcast]
      have hle : N / K₁ - N / (K₁ + T * ΔK) ≤ N / K₁ := Nat.sub_le _ _
      calc ((N / K₁ - N / (K₁ + T * ΔK) : ℕ) : ℝ)
          ≤ ((N / K₁ : ℕ) : ℝ) := by exact_mod_cast hle
        _ ≤ (N : ℝ) / (K₁ : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < K₁) : (0 : ℝ) < (K₁ : ℝ))]
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N K₁)
    have hterm1 :
        ∑ j ∈ range T, (ΔK : ℝ) * ((N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK) : ℕ) : ℝ) ≤
        (N : ℝ) / (T : ℝ) := by
      rw [← Finset.mul_sum]
      calc (ΔK : ℝ) * ∑ j ∈ range T, ((N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK) : ℕ) : ℝ)
          ≤ (ΔK : ℝ) * ((N : ℝ) / (K₁ : ℝ)) := mul_le_mul_of_nonneg_left htele (Nat.cast_nonneg ΔK)
        _ ≤ (N : ℝ) / (T : ℝ) := by
            have hK1pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
            rw [show (ΔK : ℝ) * ((N : ℝ) / (K₁ : ℝ)) = (ΔK : ℝ) * (N : ℝ) / (K₁ : ℝ) by ring,
              div_le_div_iff₀ hK1pos hTpos]
            have hnat : ΔK * T ≤ K₁ := le_trans (by rw [mul_comm]; exact hTΔK_le) hK_le
            have hR : (ΔK : ℝ) * (T : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hnat
            nlinarith
    have hterm2 : ∑ _j ∈ range T, (ΔK : ℝ) * ((L₁ / T : ℕ) : ℝ) ≤ (N : ℝ) / (T : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_div_iff₀ hTpos]
      have hnat : T * ΔK * (L₁ / T) * T ≤ N := by
        calc T * ΔK * (L₁ / T) * T = (T * ΔK) * (T * (L₁ / T)) := by ring
          _ ≤ K₁ * L₁ := Nat.mul_le_mul (le_trans hTΔK_le hK_le) (Nat.mul_div_le L₁ T)
          _ ≤ N := hgtN
      have hR : ((T * ΔK * (L₁ / T) * T : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
      push_cast at hR; linarith
    have hterm3 : ∑ _j ∈ range T, (ΔK : ℝ) * (L₁ : ℝ) * (L₁ : ℝ) ^ (-β_rect) ≤ (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnat : T * ΔK * L₁ ≤ N := by
        calc T * ΔK * L₁ ≤ K₁ * L₁ := Nat.mul_le_mul_right L₁ (le_trans hTΔK_le hK_le)
          _ ≤ N := hgtN
      have hR : (T : ℝ) * ((ΔK : ℝ) * (L₁ : ℝ)) ≤ (N : ℝ) := by
        have : ((T * ΔK * L₁ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
        push_cast at this; linarith
      have hrp_nn : 0 ≤ (L₁ : ℝ) ^ (-β_rect) := Real.rpow_nonneg (Nat.cast_nonneg L₁) _
      calc (T : ℝ) * ((ΔK : ℝ) * (L₁ : ℝ) * (L₁ : ℝ) ^ (-β_rect))
          = ((T : ℝ) * ((ΔK : ℝ) * (L₁ : ℝ))) * (L₁ : ℝ) ^ (-β_rect) := by ring
        _ ≤ (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := mul_le_mul_of_nonneg_right hR hrp_nn
    have h2NT : (N : ℝ) / (T : ℝ) + (N : ℝ) / (T : ℝ) = 2 * (N : ℝ) / (T : ℝ) := by ring
    linarith only [h1, hterm1, hterm2, hterm3, h2NT]
  rw [hsplit_k]
  have htri := norm_add_le
    (∑ j ∈ range T, ∑ k ∈ Finset.Ico (K₁ + j * ΔK) (K₁ + (j + 1) * ΔK),
      ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l))
    (∑ k ∈ Finset.Ico (K₁ + T * ΔK) K₂,
      ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l))
  have h24 : 2 * (N : ℝ) / (T : ℝ) ≤ 4 * (N : ℝ) / (T : ℝ) := by
    have : 0 ≤ (N : ℝ) / (T : ℝ) := by positivity
    have h1 : 2 * (N : ℝ) / (T : ℝ) = 2 * ((N : ℝ) / (T : ℝ)) := by ring
    have h2 : 4 * (N : ℝ) / (T : ℝ) = 4 * ((N : ℝ) / (T : ℝ)) := by ring
    linarith
  linarith only [htri, hsum_j, hrem_bd, h24, hterm_nn2, hterm_nn3]


-- Full Type II hyperbola sum bound via dyadic decomposition + subinterval cutting
theorem type2_hyperbola_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ)
    (halpha : ∀ k : ℤ, ((q - 1 : ℕ) : ℝ) * α ≠ k)
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_le : θ₀ ≤ 1 / 4) :
    ∃ (σ₂ : ℝ) (N₀ : ℕ), 0 < σ₂ ∧ σ₂ ≤ 1 / 64 ∧
      ∀ (a b : ℕ → ℂ), (∀ k, ‖a k‖ ≤ 1) → (∀ l, ‖b l‖ ≤ 1) →
      ∀ (N U V : ℕ), N₀ ≤ N →
        (N : ℝ) ^ θ₀ / 2 ≤ (U : ℝ) → (N : ℝ) ^ θ₀ / 2 ≤ (V : ℝ) →
        1 ≤ U → 1 ≤ V → U * V ≤ N →
        ‖∑ k ∈ Finset.Ioc U (N / V), a k * ∑ l ∈ Finset.Ioc V (N / k), b l * fDigit q α (k * l)‖ ≤
          (N : ℝ) ^ (1 - σ₂) := by
  rcases type2_rect_power_saving hq α halpha with ⟨β_rect, ν₀, hβ_pos, hβ_le, hrect⟩
  set σ₂ : ℝ := β_rect * θ₀ / 8
  have hσ₂_pos : 0 < σ₂ := by positivity
  have hσ₂_le : σ₂ ≤ 1 / 64 := by dsimp only [σ₂]; nlinarith only [hβ_le, hθ₀_le, hβ_pos, hθ₀_pos]
  -- Choose N₀ large enough for all asymptotic threshold conditions
  have h2ge2 : (2 : ℕ) ≤ 2 := le_rfl
  rcases exists_rpow_ge h2ge2 (2 * ((q ^ ν₀ : ℕ) : ℝ)) θ₀ hθ₀_pos with ⟨m₁, hm₁⟩
  rcases exists_rpow_ge h2ge2 (4 : ℝ) (β_rect * θ₀ / 4) (by positivity) with ⟨m₂, hm₂⟩
  rcases exists_rpow_ge h2ge2 (4 : ℝ) (β_rect * θ₀) (by positivity) with ⟨m₃, hm₃⟩
  rcases exists_poly_mul_rpow_le h2ge2 (30 : ℝ) σ₂ hσ₂_pos 2 with ⟨m₄, hm₄⟩
  set m₀ : ℕ := max 4 (max m₁ (max m₂ (max m₃ m₄)))
  refine ⟨σ₂, 2 ^ m₀, hσ₂_pos, hσ₂_le, ?_⟩
  intro a b ha hb N U V hN_ge hU_lb hV_lb hU1 hV1 hUVN
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow m₀ 2 (by norm_num)) hN_ge
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  set J := Nat.log 2 N
  have hJ_ge_m0 : m₀ ≤ J := by
    have h1 : Nat.log 2 (2 ^ m₀) ≤ Nat.log 2 N := Nat.log_mono_right hN_ge
    rwa [Nat.log_pow (by norm_num) m₀] at h1
  have h2J_le_N : ((2 ^ J : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2J_rpow : (2 : ℝ) ^ (J : ℝ) ≤ (N : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hN_rpow_ge : ∀ c : ℝ, 0 ≤ c → (2 : ℝ) ^ (c * (J : ℝ)) ≤ (N : ℝ) ^ c := by
    intro c hc
    calc (2 : ℝ) ^ (c * (J : ℝ)) = ((2 : ℝ) ^ (J : ℝ)) ^ c := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (N : ℝ) ^ c := Real.rpow_le_rpow (by positivity) h2J_rpow hc
  -- Define T = ⌊N^(2 * σ₂)⌋₊ (note 2 * σ₂ = β_rect * θ₀ / 4)
  set T : ℕ := Nat.floor ((N : ℝ) ^ (2 * σ₂))
  have hN2s_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ (2 * σ₂) := by
    have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ ((β_rect * θ₀ / 4) * (J : ℝ)) :=
      hm₂ J (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hJ_ge_m0)
    have h2 : β_rect * θ₀ / 4 = 2 * σ₂ := by dsimp only [σ₂]; ring
    rw [h2] at h1
    exact le_trans h1 (hN_rpow_ge (2 * σ₂) (by positivity))
  have hT_ge2 : 2 ≤ T := by
    have : (2 : ℝ) ≤ (N : ℝ) ^ (2 * σ₂) := by linarith
    exact Nat.le_floor this
  have hT1 : 1 ≤ T := by omega
  have hT_le : (T : ℝ) ≤ (N : ℝ) ^ (2 * σ₂) := Nat.floor_le (by positivity)
  have hT_ge : (N : ℝ) ^ (2 * σ₂) / 2 ≤ (T : ℝ) := by
    have h1 : (N : ℝ) ^ (2 * σ₂) - 1 < (T : ℝ) := Nat.sub_one_lt_floor _
    linarith
  -- Step 1: Rewrite hyperbola sum on Ico (U+1) (N/V+1) × Ico (V+1) (N/U+1) with filter k * l ≤ N
  have hrew :
      ∑ k ∈ Finset.Ioc U (N / V), a k * ∑ l ∈ Finset.Ioc V (N / k), b l * fDigit q α (k * l) =
      ∑ k ∈ Finset.Ico (U + 1) (N / V + 1),
        ∑ l ∈ (Finset.Ico (V + 1) (N / U + 1)).filter (fun l => k * l ≤ N),
          a k * b l * fDigit q α (k * l) := by
    have hI1 : Finset.Ioc U (N / V) = Finset.Ico (U + 1) (N / V + 1) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hI1]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ (fun _ _ => by ring)
    ext l; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hlV, hlk⟩
      have hkl : k * l ≤ N := by
        calc k * l ≤ k * (N / k) := Nat.mul_le_mul_left k hlk
          _ ≤ N := Nat.mul_div_le N k
      have hlU : l ≤ N / U := le_trans hlk (Nat.div_le_div_left (by omega) (by omega))
      omega
    · rintro ⟨⟨hlV, _⟩, hkl⟩
      have hlk : l ≤ N / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hkl)
      omega
  rw [hrew]
  -- Step 2: Dyadic partition of any Ico A B with 1 ≤ A and B ≤ N + 1
  have hdyad_part : ∀ (A B : ℕ) (g : ℕ → ℂ), 1 ≤ A → B ≤ N + 1 →
      ∑ x ∈ Finset.Ico A B, g x =
      ∑ i ∈ range (J + 1), ∑ x ∈ Finset.Ico (max A (2 ^ i)) (min B (2 ^ (i + 1))), g x := by
    intro A B g hA hB
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro hx
        refine ⟨Nat.log 2 x, ?_, ?_, ?_⟩
        · have : Nat.log 2 x ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
          omega
        · exact max_le hx.1 (Nat.pow_log_le_self 2 (by omega))
        · exact lt_min hx.2 (Nat.lt_pow_succ_log_self (by norm_num) x)
      · rintro ⟨i, _, hx1, hx2⟩
        exact ⟨le_trans (le_max_left _ _) hx1, lt_of_lt_of_le hx2 (min_le_left _ _)⟩
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      have h1 : 2 ^ i₁ ≤ x ∧ x < 2 ^ (i₁ + 1) :=
        ⟨le_trans (le_max_right _ _) hx1.1, lt_of_lt_of_le hx1.2 (min_le_right _ _)⟩
      have h2 : 2 ^ i₂ ≤ x ∧ x < 2 ^ (i₂ + 1) :=
        ⟨le_trans (le_max_right _ _) hx2.1, lt_of_lt_of_le hx2.2 (min_le_right _ _)⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (i₁ + 1) ≤ 2 ^ i₂ := Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have : 2 ^ (i₂ + 1) ≤ 2 ^ i₁ := Nat.pow_le_pow_right (by norm_num) hgt
        omega
  have hbox_decomp :
      ∑ k ∈ Finset.Ico (U + 1) (N / V + 1),
        ∑ l ∈ (Finset.Ico (V + 1) (N / U + 1)).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l) =
      ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1),
        ∑ k ∈ Finset.Ico (max (U + 1) (2 ^ i)) (min (N / V + 1) (2 ^ (i + 1))),
          ∑ l ∈ (Finset.Ico (max (V + 1) (2 ^ j)) (min (N / U + 1) (2 ^ (j + 1)))).filter (fun l => k * l ≤ N),
            a k * b l * fDigit q α (k * l) := by
    rw [hdyad_part (U + 1) (N / V + 1) _ (by omega) (by have := Nat.div_le_self N V; omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ k,
        ∑ l ∈ (Finset.Ico (V + 1) (N / U + 1)).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l) =
        ∑ j ∈ range (J + 1),
          ∑ l ∈ (Finset.Ico (max (V + 1) (2 ^ j)) (min (N / U + 1) (2 ^ (j + 1)))).filter (fun l => k * l ≤ N),
            a k * b l * fDigit q α (k * l) := by
      intro k
      rw [Finset.sum_filter,
        hdyad_part (V + 1) (N / U + 1) _ (by omega) (by have := Nat.div_le_self N U; omega)]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hbox_decomp]
  -- Helper: any M ≥ N^θ₀ / 2 satisfies ν₀ ≤ log_q M + 1 and T^2 ≤ q^(2 β_rect (log_q M + 1))
  have hM_good : ∀ M : ℕ, (N : ℝ) ^ θ₀ / 2 ≤ (M : ℝ) →
      ν₀ ≤ Nat.log q M + 1 ∧ ((T : ℝ) ^ 2) ≤ (q : ℝ) ^ (2 * β_rect * ((Nat.log q M + 1 : ℕ) : ℝ)) := by
    intro M hM_lb
    have hM_ge_qnu : q ^ ν₀ ≤ M := by
      have h1 : 2 * ((q ^ ν₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (θ₀ * (J : ℝ)) :=
        hm₁ J (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hJ_ge_m0)
      have h2 : 2 * ((q ^ ν₀ : ℕ) : ℝ) ≤ (N : ℝ) ^ θ₀ := le_trans h1 (hN_rpow_ge θ₀ (le_of_lt hθ₀_pos))
      have h3 : ((q ^ ν₀ : ℕ) : ℝ) ≤ (M : ℝ) := by linarith
      exact_mod_cast h3
    constructor
    · have h1 : Nat.log q (q ^ ν₀) ≤ Nat.log q M := Nat.log_mono_right hM_ge_qnu
      rw [Nat.log_pow (by omega) ν₀] at h1; omega
    · have hM_lt : (M : ℝ) ≤ (q : ℝ) ^ ((Nat.log q M + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by omega) M)
      have hTsq_le : (T : ℝ) ^ 2 ≤ (N : ℝ) ^ (4 * σ₂) := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le 2
        have hr : ((N : ℝ) ^ (2 * σ₂)) ^ 2 = (N : ℝ) ^ (4 * σ₂) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNnn]; congr 1; push_cast; ring
        rwa [hr] at hsq
      have h4le : (4 : ℝ) ≤ (N : ℝ) ^ (β_rect * θ₀) :=
        le_trans (hm₃ J (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) hJ_ge_m0)) (hN_rpow_ge _ (by positivity))
      have hN4s_le : (N : ℝ) ^ (4 * σ₂) ≤ ((N : ℝ) ^ θ₀ / 2) ^ (2 * β_rect) := by
        have h2pow : (2 : ℝ) ^ (2 * β_rect) ≤ (4 : ℝ) := by
          have : (2 : ℝ) ^ (2 * β_rect) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          norm_num at this; exact this
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hNnn, le_div_iff₀ (by positivity)]
        calc (N : ℝ) ^ (4 * σ₂) * (2 : ℝ) ^ (2 * β_rect)
            ≤ (N : ℝ) ^ (4 * σ₂) * (N : ℝ) ^ (β_rect * θ₀) :=
              mul_le_mul_of_nonneg_left (le_trans h2pow h4le) (by positivity)
          _ = (N : ℝ) ^ (4 * σ₂ + β_rect * θ₀) := (Real.rpow_add hNpos _ _).symm
          _ ≤ (N : ℝ) ^ (θ₀ * (2 * β_rect)) :=
              Real.rpow_le_rpow_of_exponent_le hNge1 (by dsimp only [σ₂]; nlinarith)
      calc (T : ℝ) ^ 2 ≤ ((N : ℝ) ^ θ₀ / 2) ^ (2 * β_rect) := le_trans hTsq_le hN4s_le
        _ ≤ (M : ℝ) ^ (2 * β_rect) := Real.rpow_le_rpow (by positivity) hM_lb (by positivity)
        _ ≤ ((q : ℝ) ^ ((Nat.log q M + 1 : ℕ) : ℝ)) ^ (2 * β_rect) :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) hM_lt (by positivity)
        _ = (q : ℝ) ^ (2 * β_rect * ((Nat.log q M + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; ring
  -- Step 3: Bound every dyadic box (i, j) uniformly by 30 * N^(1 - 2*σ₂)
  have hbox_bd : ∀ i ∈ range (J + 1), ∀ j ∈ range (J + 1),
      ‖∑ k ∈ Finset.Ico (max (U + 1) (2 ^ i)) (min (N / V + 1) (2 ^ (i + 1))),
        ∑ l ∈ (Finset.Ico (max (V + 1) (2 ^ j)) (min (N / U + 1) (2 ^ (j + 1)))).filter (fun l => k * l ≤ N),
          a k * b l * fDigit q α (k * l)‖ ≤
      30 * (N : ℝ) ^ (1 - 2 * σ₂) := by
    intro i _ j _
    set K₁ := max (U + 1) (2 ^ i)
    set K₂ := min (N / V + 1) (2 ^ (i + 1))
    set L₁ := max (V + 1) (2 ^ j)
    set L₂ := min (N / U + 1) (2 ^ (j + 1))
    have hK1_lb : (N : ℝ) ^ θ₀ / 2 ≤ (K₁ : ℝ) :=
      le_trans hU_lb (by exact_mod_cast (by omega : U ≤ K₁))
    have hL1_lb : (N : ℝ) ^ θ₀ / 2 ≤ (L₁ : ℝ) :=
      le_trans hV_lb (by exact_mod_cast (by omega : V ≤ L₁))
    have hK2_le : K₂ ≤ 2 * K₁ := by
      have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, mul_comm]
      have : K₂ ≤ 2 ^ (i + 1) := min_le_right _ _
      have : 2 ^ i ≤ K₁ := le_max_right _ _
      omega
    have hL2_le : L₂ ≤ 2 * L₁ := by
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
      have : L₂ ≤ 2 ^ (j + 1) := min_le_right _ _
      have : 2 ^ j ≤ L₁ := le_max_right _ _
      omega
    -- Common bound on 4*N/T + 4*T*√N + 4*T*(N/M) + N*M^(-β_rect) whenever M ≥ N^θ₀ / 2
    have hcomb_M : ∀ M : ℕ, (N : ℝ) ^ θ₀ / 2 ≤ (M : ℝ) →
        4 * (N : ℝ) / (T : ℝ) + 4 * (T : ℝ) * Real.sqrt (N : ℝ) +
        4 * (T : ℝ) * ((N : ℝ) / (M : ℝ)) + (N : ℝ) * (M : ℝ) ^ (-β_rect) ≤
        30 * (N : ℝ) ^ (1 - 2 * σ₂) := by
      intro M hM_lb
      have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lb
      have ht1 : 4 * (N : ℝ) / (T : ℝ) ≤ 8 * (N : ℝ) ^ (1 - 2 * σ₂) := by
        have h1 : 4 * (N : ℝ) / (T : ℝ) ≤ 8 * (N : ℝ) / (N : ℝ) ^ (2 * σ₂) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hT_ge, hNpos]
        have h2 : 8 * (N : ℝ) / (N : ℝ) ^ (2 * σ₂) = 8 * (N : ℝ) ^ (1 - 2 * σ₂) := by
          rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one, Real.rpow_neg hNnn, div_eq_mul_inv]; ring
        linarith
      have ht2 : 4 * (T : ℝ) * Real.sqrt (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 - 2 * σ₂) := by
        rw [Real.sqrt_eq_rpow]
        calc 4 * (T : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)
            ≤ 4 * (N : ℝ) ^ (2 * σ₂) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_le (by norm_num)) (by positivity)
          _ = 4 * (N : ℝ) ^ (2 * σ₂ + 1 / 2) := by rw [mul_assoc, ← Real.rpow_add hNpos]
          _ ≤ 4 * (N : ℝ) ^ (1 - 2 * σ₂) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)) (by norm_num)
      have ht3 : 4 * (T : ℝ) * ((N : ℝ) / (M : ℝ)) ≤ 8 * (N : ℝ) ^ (1 - 2 * σ₂) := by
        have hinv : (N : ℝ) / (M : ℝ) ≤ 2 * (N : ℝ) ^ (1 - θ₀) := by
          rw [div_le_iff₀ hMpos]
          have h1 : (N : ℝ) = 2 * (N : ℝ) ^ (1 - θ₀) * ((N : ℝ) ^ θ₀ / 2) := by
            rw [show 2 * (N : ℝ) ^ (1 - θ₀) * ((N : ℝ) ^ θ₀ / 2) = (N : ℝ) ^ (1 - θ₀) * (N : ℝ) ^ θ₀ by ring,
              ← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
          conv_lhs => rw [h1]
          exact mul_le_mul_of_nonneg_left hM_lb (by positivity)
        calc 4 * (T : ℝ) * ((N : ℝ) / (M : ℝ))
            ≤ 4 * (N : ℝ) ^ (2 * σ₂) * (2 * (N : ℝ) ^ (1 - θ₀)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hT_le (by norm_num)) hinv (by positivity) (by positivity)
          _ = 8 * (N : ℝ) ^ (2 * σ₂ + (1 - θ₀)) := by
              rw [show 4 * (N : ℝ) ^ (2 * σ₂) * (2 * (N : ℝ) ^ (1 - θ₀)) =
                8 * ((N : ℝ) ^ (2 * σ₂) * (N : ℝ) ^ (1 - θ₀)) by ring, ← Real.rpow_add hNpos]
          _ ≤ 8 * (N : ℝ) ^ (1 - 2 * σ₂) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 ?_) (by norm_num)
              dsimp only [σ₂]; nlinarith
      have ht4 : (N : ℝ) * (M : ℝ) ^ (-β_rect) ≤ 2 * (N : ℝ) ^ (1 - 2 * σ₂) := by
        have hbase_pos : 0 < (N : ℝ) ^ θ₀ / 2 := by positivity
        have h1 : (M : ℝ) ^ (-β_rect) ≤ ((N : ℝ) ^ θ₀ / 2) ^ (-β_rect) := by
          rw [Real.rpow_neg (Nat.cast_nonneg M), Real.rpow_neg (le_of_lt hbase_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos β_rect)
            (Real.rpow_le_rpow (le_of_lt hbase_pos) hM_lb (le_of_lt hβ_pos))
        have h2 : ((N : ℝ) ^ θ₀ / 2) ^ (-β_rect) = (2 : ℝ) ^ β_rect * (N : ℝ) ^ (-(β_rect * θ₀)) := by
          rw [Real.rpow_neg (le_of_lt hbase_pos), Real.div_rpow (by positivity) (by norm_num),
            inv_div, div_eq_mul_inv, ← Real.rpow_mul hNnn, ← Real.rpow_neg hNnn]; ring_nf
        have h2le : (2 : ℝ) ^ β_rect ≤ 2 := by
          calc (2 : ℝ) ^ β_rect ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        calc (N : ℝ) * (M : ℝ) ^ (-β_rect)
            ≤ (N : ℝ) * ((2 : ℝ) ^ β_rect * (N : ℝ) ^ (-(β_rect * θ₀))) :=
              mul_le_mul_of_nonneg_left (by linarith) hNnn
          _ ≤ (N : ℝ) * (2 * (N : ℝ) ^ (-(β_rect * θ₀))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le (by positivity)) hNnn
          _ = 2 * (N : ℝ) ^ (1 - β_rect * θ₀) := by
              rw [show (N : ℝ) * (2 * (N : ℝ) ^ (-(β_rect * θ₀))) =
                2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(β_rect * θ₀))) by rw [Real.rpow_one]; ring,
                ← Real.rpow_add hNpos, sub_eq_add_neg]
          _ ≤ 2 * (N : ℝ) ^ (1 - 2 * σ₂) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 ?_) (by norm_num)
              dsimp only [σ₂]; nlinarith only [hβ_pos, hθ₀_pos]
      have hnn : 0 ≤ (N : ℝ) ^ (1 - 2 * σ₂) := by positivity
      linarith
    by_cases hLK : L₁ ≤ K₁
    · rcases hM_good L₁ hL1_lb with ⟨hν, hTs⟩
      exact le_trans (type2_dyadic_box_ordered hq α a b ha hb hβ_pos (hrect a b ha hb)
        hN1 (by omega) hLK hK2_le hL2_le hT1 hν hTs) (hcomb_M L₁ hL1_lb)
    · push Not at hLK
      have hswap :
          ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
            a k * b l * fDigit q α (k * l) =
          ∑ l ∈ Finset.Ico L₁ L₂, ∑ k ∈ (Finset.Ico K₁ K₂).filter (fun k => l * k ≤ N),
            b l * a k * fDigit q α (l * k) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm k l]; split_ifs <;> ring
      rw [hswap]
      rcases hM_good K₁ hK1_lb with ⟨hν, hTs⟩
      exact le_trans (type2_dyadic_box_ordered hq α b a hb ha hβ_pos (hrect b a hb ha)
        hN1 (by omega) (le_of_lt hLK) hL2_le hK2_le hT1 hν hTs) (hcomb_M K₁ hK1_lb)
  -- Step 4: Sum over (J + 1)^2 dyadic boxes and absorb polylog factor into N^(-σ₂)
  calc ‖∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1),
          ∑ k ∈ Finset.Ico (max (U + 1) (2 ^ i)) (min (N / V + 1) (2 ^ (i + 1))),
            ∑ l ∈ (Finset.Ico (max (V + 1) (2 ^ j)) (min (N / U + 1) (2 ^ (j + 1)))).filter (fun l => k * l ≤ N),
              a k * b l * fDigit q α (k * l)‖
      ≤ ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1),
          ‖∑ k ∈ Finset.Ico (max (U + 1) (2 ^ i)) (min (N / V + 1) (2 ^ (i + 1))),
            ∑ l ∈ (Finset.Ico (max (V + 1) (2 ^ j)) (min (N / U + 1) (2 ^ (j + 1)))).filter (fun l => k * l ≤ N),
              a k * b l * fDigit q α (k * l)‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _i ∈ range (J + 1), ∑ _j ∈ range (J + 1), (30 * (N : ℝ) ^ (1 - 2 * σ₂)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hbox_bd i hi j hj
    _ = (30 * ((J + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-σ₂)) * (N : ℝ) ^ (1 - σ₂) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsplit : (N : ℝ) ^ (1 - 2 * σ₂) = (N : ℝ) ^ (-σ₂) * (N : ℝ) ^ (1 - σ₂) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        rw [hsplit]; ring
    _ ≤ 1 * (N : ℝ) ^ (1 - σ₂) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hNneg : (N : ℝ) ^ (-σ₂) ≤ (2 : ℝ) ^ (-σ₂ * (J : ℝ)) := by
          rw [Real.rpow_neg hNnn, neg_mul, Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (by positivity) (hN_rpow_ge σ₂ (le_of_lt hσ₂_pos))
        have hpoly := hm₄ J (le_trans (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hJ_ge_m0)
        calc 30 * ((J + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-σ₂)
            ≤ 30 * ((J + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-σ₂ * (J : ℝ)) :=
              mul_le_mul_of_nonneg_left hNneg (by positivity)
          _ ≤ 1 / 6 := hpoly
          _ ≤ 1 := by norm_num
    _ = (N : ℝ) ^ (1 - σ₂) := one_mul _

end

end BealDigitMR
