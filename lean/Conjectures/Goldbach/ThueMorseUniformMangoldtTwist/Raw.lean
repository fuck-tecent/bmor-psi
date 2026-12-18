import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Shift

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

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
    (hBoost : CosetBound q α lam η₂)
    (hL2 : ∀ (w h₀ : ℕ), w ∣ q ^ lam → 1 ≤ w →
      ∑ x ∈ (range (q ^ lam)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α lam (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂)) :
    let Q := q ^ lam
    let K_Q := M / Q + 1
    let L_bd :=
      (K_Q : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) +
      (K_Q : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
      (K_Q : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
        (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q : ℝ) / (R : ℝ)) ^ (-η₂))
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
      hN hNQ hr_mem.1 hC₂ hη₂ hD hL1 hBoost hL2
    have hQpos : 0 < Q := pow_pos (by omega) lam
    have hrpow_rR : ((Q : ℝ) / (r : ℝ)) ^ (-η₂) ≤ ((Q : ℝ) / (R : ℝ)) ^ (-η₂) := by
      have hposR : 0 < (Q : ℝ) / (R : ℝ) := by positivity
      have hle : (Q : ℝ) / (R : ℝ) ≤ (Q : ℝ) / (r : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg Q) (by exact_mod_cast hr_mem.1) (by exact_mod_cast le_of_lt hr_mem.2)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hposR)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hposR η₂)
        (Real.rpow_le_rpow (le_of_lt hposR) hle (le_of_lt hη₂))
    have hlin_R :
        ∑ m ∈ I_M, ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ≤ L_bd := by
      have hterm3 :
          (K_Q : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
            (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q : ℝ) / (r : ℝ)) ^ (-η₂)) ≤
          (K_Q : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
            (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q : ℝ) / (R : ℝ)) ^ (-η₂)) := by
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
        have h2 : 0 ≤ ((Q : ℝ) / (R : ℝ)) ^ (-η₂) := Real.rpow_nonneg (by positivity) _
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

end
end UniformTM
