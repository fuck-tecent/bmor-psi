import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianGrossenSiegelWalfiszFI

/-!
# Corollaries of Gaussian Hecke Grössencharacter Siegel–Walfisz (FI 1998 Stack B)

This module exports the main arithmetic corollaries of `GaussianGrossenSiegelWalfiszFI` needed for
Friedlander–Iwaniec 1998 Type II small-modulus and angular-harmonic cancellation:

1. **Prime sums** (log-weighted and unweighted) over primary Gaussian primes twisted by
   compatible Hecke Grössencharacters `χ(z) (z/|z|)^m` and `χ(z) (z/|z|)^{4k}`.
2. **Squarefree-norm Möbius `μ(N(z))`** Siegel–Walfisz over primary Gaussian integers via the
   exact divisor identity `μ(N(z)) = (∑_{k ∣ gcd(z.re, z.im)} μ(k)) · μ_G(z)`.
3. **Residue-class (`z ≡ a (mod d)`) harmonic sums** on `gBallPos X` for `Λ_G`, `μ_G`, and
   `μ(N(z))`.
4. **Angular-sector + residue-class** (`z ≡ a (mod d) ∧ arg(z) ∈ [θ₁, θ₂]`) Siegel–Walfisz
   theorems on `gBallPos X` and on the primary quadrant `gPrimaryBall X` via a self-contained
   Fejér trigonometric polynomial sandwich on `ℝ / 2πℤ`.
-/

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open GaussianChen

/-! ### Part 1: Weighted and Unweighted Prime Sum Corollaries -/

private lemma card_gPrimaryBall_le (X : ℕ) (hX : 1 ≤ X) :
    ((gPrimaryBall X).card : ℝ) ≤ 15 * (X : ℝ) := by
  have h1 := (abs_le.1 (gPrimaryBall_card_approx X)).2
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hX1], by nlinarith only [hX1]⟩
  have hpi : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
  nlinarith only [h1, hX1, hsq, hpi, Real.pi_nonneg]

private lemma sqrt_mul_log_pow_le_div_log_pow (k B : ℝ) (hk : 0 ≤ k) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ k ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  have hev : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (B + k) ≤ x ^ (1 / 2 : ℝ) := by
    have h0 := isLittleO_log_rpow_rpow_atTop (B + k) (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h0.bound (by norm_num : (0 : ℝ) < 1), eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 < Real.log x := Real.log_pos hx1
    have hx0 : 0 < x := by linarith only [hx1]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at hx
    exact hx
  obtain ⟨X0, hX0⟩ := hev.exists_forall_of_atTop
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let C : ℝ := max 1 ((Real.log (N0 : ℝ)) ^ (B + k))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos B)]
  have hcomb : (Real.log (X : ℝ)) ^ k * (Real.log (X : ℝ)) ^ B = (Real.log (X : ℝ)) ^ (B + k) := by
    rw [mul_comm, ← Real.rpow_add hlog_pos]
  rw [mul_assoc, hcomb]
  by_cases hsmall : X ≤ N0
  · have hlog_le : (Real.log (X : ℝ)) ^ (B + k) ≤ (Real.log (N0 : ℝ)) ^ (B + k) :=
      Real.rpow_le_rpow hlog_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) (by linarith only [hB, hk])
    have hsqX : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨hXpos.le, by nlinarith only [hX1]⟩
    calc Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (B + k)
        ≤ (X : ℝ) * (Real.log (N0 : ℝ)) ^ (B + k) :=
          mul_le_mul hsqX hlog_le (by positivity) hXpos.le
      _ = (Real.log (N0 : ℝ)) ^ (B + k) * (X : ℝ) := by ring
      _ ≤ C * (X : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le
  · push Not at hsmall
    have hX_ge : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    have hpow := hX0 (X : ℝ) hX_ge
    have hsq_eq : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hXpos.le]
    calc Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (B + k)
        ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
      _ = 1 * (X : ℝ) := by rw [hsq_eq, one_mul]
      _ ≤ C * (X : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le

/-- **Log-weighted Prime Sum Siegel–Walfisz for general compatible Gaussian Grössencharacters**
`(χ, m)` with `χ ≠ 1 ∨ m ≠ 0`. -/
theorem gaussian_grossenM_siegel_walfisz_primes_log (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : GaussianChar d) (m : ℤ), IsCompatibleGrossenChar χ m → (χ ≠ 1 ∨ m ≠ 0) →
          (|(m : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ p ∈ gPrimaryPrimes X, (Real.log (gnorm p : ℝ) : ℂ) * gGrossenCharM χ m p‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hsw⟩ := gaussian_grossenM_siegel_walfisz_gLambda A B hA hB
  obtain ⟨C2, hC2, hsq⟩ := sqrt_mul_log_pow_le_div_log_pow 2 B (by norm_num) hB
  refine ⟨C1 + 40 * C2, by positivity, fun X hX d hd hd_le χ m hc_comp hnt hm_le => ?_⟩
  have hsub : gPrimaryPrimes X ⊆ gPrimaryBall X := Finset.filter_subset _ _
  have hprime_eq : ∑ p ∈ gPrimaryPrimes X, (Real.log (gnorm p : ℝ) : ℂ) * gGrossenCharM χ m p =
      ∑ p ∈ gPrimaryPrimes X, (gLambda p : ℂ) * gGrossenCharM χ m p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : IsPrimaryPrime p := ⟨(mem_gPrimaryBall.1 (hsub hp)).1, (Finset.mem_filter.1 hp).2⟩
    rw [gLambda_prime hpp]
  have hdiff_eq : (∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z) -
      (∑ p ∈ gPrimaryPrimes X, (gLambda p : ℂ) * gGrossenCharM χ m p) =
      ∑ z ∈ gPrimaryBall X \ gPrimaryPrimes X, (gLambda z : ℂ) * gGrossenCharM χ m z :=
    (Finset.sum_sdiff_eq_sub hsub).symm
  have hdiff_norm : ‖∑ z ∈ gPrimaryBall X \ gPrimaryPrimes X, (gLambda z : ℂ) * gGrossenCharM χ m z‖ ≤
      gPsi X - gTheta X := by
    calc ‖∑ z ∈ gPrimaryBall X \ gPrimaryPrimes X, (gLambda z : ℂ) * gGrossenCharM χ m z‖
        ≤ ∑ z ∈ gPrimaryBall X \ gPrimaryPrimes X, ‖(gLambda z : ℂ) * gGrossenCharM χ m z‖ :=
          norm_sum_le _ _
      _ ≤ ∑ z ∈ gPrimaryBall X \ gPrimaryPrimes X, gLambda z := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
          exact mul_le_of_le_one_right (gLambda_nonneg z) (norm_gGrossenCharM_le_one hd χ m z)
      _ = gPsi X - gTheta X := by
          rw [Finset.sum_sdiff_eq_sub hsub]
          unfold gPsi gTheta
          congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          exact gLambda_prime ⟨(mem_gPrimaryBall.1 (hsub hp)).1, (Finset.mem_filter.1 hp).2⟩
  have hpsi_theta : gPsi X - gTheta X ≤ 40 * C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
    have h1 := (gPsi_sub_gTheta_le X hX).2
    have h2 := hsq X hX
    have h3 : (Real.log (X : ℝ)) ^ (2 : ℝ) = (Real.log (X : ℝ)) ^ (2 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log (X : ℝ)) 2
    rw [h3] at h2
    calc gPsi X - gTheta X
        ≤ 40 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := h1
      _ = 40 * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by ring
      _ ≤ 40 * (C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 40 * C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
  rw [hprime_eq]
  have htri := norm_sub_le (∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z)
    (∑ z ∈ gPrimaryBall X \ gPrimaryPrimes X, (gLambda z : ℂ) * gGrossenCharM χ m z)
  have hsub_id : (∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z) -
      (∑ z ∈ gPrimaryBall X \ gPrimaryPrimes X, (gLambda z : ℂ) * gGrossenCharM χ m z) =
      ∑ p ∈ gPrimaryPrimes X, (gLambda p : ℂ) * gGrossenCharM χ m p := by
    rw [← hdiff_eq]; ring
  rw [hsub_id] at htri
  have hmain := hsw X hX d hd hd_le χ m hc_comp hnt hm_le
  calc ‖∑ p ∈ gPrimaryPrimes X, (gLambda p : ℂ) * gGrossenCharM χ m p‖
      ≤ ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z‖ +
        ‖∑ z ∈ gPrimaryBall X \ gPrimaryPrimes X, (gLambda z : ℂ) * gGrossenCharM χ m z‖ := htri
    _ ≤ C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B + 40 * C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
        (add_le_add hmain (hdiff_norm.trans hpsi_theta))
    _ = (C1 + 40 * C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring

/-- **Log-weighted Prime Sum Siegel–Walfisz for primary Gaussian Grössencharacters**
`χ(z) (z/|z|)^{4k}` (`IsEvenChar χ`, `χ ≠ 1 ∨ k ≠ 0`). -/
theorem gaussian_grossen_siegel_walfisz_primes_log (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : GaussianChar d) (k : ℤ), IsEvenChar χ → (χ ≠ 1 ∨ k ≠ 0) →
          (|(k : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ p ∈ gPrimaryPrimes X, (Real.log (gnorm p : ℝ) : ℂ) * gGrossenChar χ k p‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C0, hC0, hsw⟩ := gaussian_grossenM_siegel_walfisz_primes_log (A + 1) B (by linarith only [hA]) hB
  let N0 : ℕ := max 3 ⌈Real.exp 4⌉₊
  let Csmall : ℝ := 15 * Real.log (N0 : ℝ) * (Real.log (N0 : ℝ)) ^ B
  refine ⟨max C0 Csmall, lt_of_lt_of_le hC0 (le_max_left _ _), fun X hX d hd hd_le χ k he hnt hk_le => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ p ∈ gPrimaryPrimes X, (Real.log (gnorm p : ℝ) : ℂ) * gGrossenChar χ k p‖ ≤
        Real.log (X : ℝ) * ((gPrimaryBall X).card : ℝ) := by
      calc ‖∑ p ∈ gPrimaryPrimes X, (Real.log (gnorm p : ℝ) : ℂ) * gGrossenChar χ k p‖
          ≤ ∑ p ∈ gPrimaryPrimes X, ‖(Real.log (gnorm p : ℝ) : ℂ) * gGrossenChar χ k p‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ gPrimaryPrimes X, Real.log (X : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hgn : 1 ≤ gnorm p := Nat.one_le_iff_ne_zero.2 ((gnorm_eq_zero_iff p).not.2 (Finset.mem_filter.1 hp).2.ne_zero)
            have hleX : gnorm p ≤ X := (mem_gPrimaryBall.1 (Finset.filter_subset _ _ hp)).2
            have hlog_nn : 0 ≤ Real.log (gnorm p : ℝ) := Real.log_nonneg (by exact_mod_cast hgn)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn]
            exact (mul_le_of_le_one_right hlog_nn (norm_gGrossenChar_le_one hd χ k p)).trans
              (Real.log_le_log (by exact_mod_cast hgn) (by exact_mod_cast hleX))
        _ = ((gPrimaryPrimes X).card : ℝ) * Real.log (X : ℝ) := by simp
        _ ≤ ((gPrimaryBall X).card : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hlog_pos.le
        _ = Real.log (X : ℝ) * ((gPrimaryBall X).card : ℝ) := by ring
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log hXpos (by exact_mod_cast hsmall)
    have hpow_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlog_pos.le hlog_le hB.le
    have hcard := card_gPrimaryBall_le X (by omega)
    calc ‖∑ p ∈ gPrimaryPrimes X, (Real.log (gnorm p : ℝ) : ℂ) * gGrossenChar χ k p‖
        ≤ Real.log (X : ℝ) * (15 * (X : ℝ)) :=
          htriv.trans (mul_le_mul_of_nonneg_left hcard hlog_pos.le)
      _ = (15 * Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlog_pos B).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) (by positivity)
          dsimp only [Csmall]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) hpow_le
            (by positivity) (by positivity)
      _ ≤ max C0 Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hL4 : (4 : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp 4 ≤ (N0 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 ⌈Real.exp 4⌉₊)
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 4) (h1.trans h2.le)
    have hpow_step : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [Real.rpow_add hlog_pos, Real.rpow_one]
      have : 1 ≤ Real.log (X : ℝ) := by linarith only [hL4]
      nlinarith only [this, Real.rpow_pos_of_pos hlog_pos A]
    have h4k_le : (|((4 * k : ℤ) : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        Real.rpow_add hlog_pos, Real.rpow_one]
      calc 4 * |(k : ℝ)| ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A :=
            mul_le_mul hL4 hk_le (abs_nonneg _) (by linarith only [hL4])
        _ = (Real.log (X : ℝ)) ^ A * Real.log (X : ℝ) := mul_comm _ _
    have hnt' : χ ≠ 1 ∨ (4 * k : ℤ) ≠ 0 := by
      rcases hnt with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega)
    have hmain := hsw X hX d hd (hd_le.trans hpow_step) χ (4 * k)
      ((isCompatibleGrossenChar_mul_four_iff χ k).2 he) hnt' h4k_le
    exact hmain.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity))

private lemma abel_summation_Icc {M X : ℕ} (hMX : M < X) (c S : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc (M + 1) X, c n * (S n - S (n - 1)) =
      c X * S X - c (M + 1) * S M +
        ∑ n ∈ Finset.Icc (M + 1) (X - 1), (c n - c (n + 1)) * S n := by
  induction X with
  | zero => omega
  | succ k ih =>
    by_cases hMk : M = k
    · subst hMk
      simp only [Nat.add_sub_cancel]
      have hemp : Finset.Icc (M + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [Finset.Icc_self, Finset.sum_singleton, hemp, Finset.sum_empty, add_zero, Nat.add_sub_cancel]
      ring
    · have hlt : M < k := by omega
      have hIcc1 : Finset.Icc (M + 1) (k + 1) = insert (k + 1) (Finset.Icc (M + 1) k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem1 : k + 1 ∉ Finset.Icc (M + 1) k := by simp
      have hIcc2 : Finset.Icc (M + 1) k = insert k (Finset.Icc (M + 1) (k - 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem2 : k ∉ Finset.Icc (M + 1) (k - 1) := by simp; omega
      rw [hIcc1, Finset.sum_insert hnotmem1, ih hlt]
      simp only [Nat.add_sub_cancel]
      rw [hIcc2, Finset.sum_insert hnotmem2]
      ring

/-- **Unweighted Prime Sum Siegel–Walfisz for general compatible Gaussian Grössencharacters**
`(χ, m)` with `χ ≠ 1 ∨ m ≠ 0`. -/
theorem gaussian_grossenM_siegel_walfisz_primes (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : GaussianChar d) (m : ℤ), IsCompatibleGrossenChar χ m → (χ ≠ 1 ∨ m ≠ 0) →
          (|(m : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ p ∈ gPrimaryPrimes X, gGrossenCharM χ m p‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hsw⟩ := gaussian_grossenM_siegel_walfisz_primes_log (A + 1) B (by linarith only [hA]) hB
  obtain ⟨C2, hC2, hsq⟩ := sqrt_mul_log_pow_le_div_log_pow 0 B le_rfl hB
  let N0 : ℕ := max 16 ⌈Real.exp (4 * (4 : ℝ) ^ A + 4)⌉₊
  let Csmall : ℝ := 15 * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := 15 * C2 + C1 * (1 + (4 : ℝ) ^ (B + 1) + (4 : ℝ) ^ (B + 2))
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _),
    fun X hX d hd hd_le χ m hc_comp hnt hm_le => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ p ∈ gPrimaryPrimes X, gGrossenCharM χ m p‖ ≤ 15 * (X : ℝ) := by
      calc ‖∑ p ∈ gPrimaryPrimes X, gGrossenCharM χ m p‖
          ≤ ∑ p ∈ gPrimaryPrimes X, ‖gGrossenCharM χ m p‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ gPrimaryPrimes X, (1 : ℝ) := Finset.sum_le_sum fun p _ => norm_gGrossenCharM_le_one hd χ m p
        _ = ((gPrimaryPrimes X).card : ℝ) := by simp
        _ ≤ ((gPrimaryBall X).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ 15 * (X : ℝ) := card_gPrimaryBall_le X (by omega)
    have hpow_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlog_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc ‖∑ p ∈ gPrimaryPrimes X, gGrossenCharM χ m p‖
        ≤ (15 * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          have hne := (Real.rpow_pos_of_pos hlog_pos B).ne'
          calc ‖∑ p ∈ gPrimaryPrimes X, gGrossenCharM χ m p‖
              ≤ 15 * (X : ℝ) := htriv
            _ = (15 * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by field_simp [hne]
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hXpos.le) (by positivity)
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hX16 : 16 < X := lt_of_le_of_lt (le_max_left _ _) hsmall
    have hL_ge : 4 * (4 : ℝ) ^ A + 4 ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp (4 * (4 : ℝ) ^ A + 4) ≤ (N0 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 16 _)
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      calc 4 * (4 : ℝ) ^ A + 4 = Real.log (Real.exp (4 * (4 : ℝ) ^ A + 4)) := (Real.log_exp _).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos _) (h1.trans h2.le)
    have hL_ge4 : (4 : ℝ) ≤ Real.log (X : ℝ) := by
      have : (0 : ℝ) ≤ (4 : ℝ) ^ A := by positivity
      linarith only [hL_ge, this]
    let M : ℕ := Nat.sqrt X
    have hM_ge4 : 4 ≤ M := by dsimp only [M]; rw [Nat.le_sqrt]; omega
    have hM_lt_X : M < X := by
      dsimp only [M]
      have hsq_le : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
      nlinarith only [hsq_le, hM_ge4]
    have hM_real_ge : Real.sqrt (X : ℝ) / 2 ≤ (M : ℝ) := by
      have h1 : Real.sqrt (X : ℝ) < (M : ℝ) + 1 := by
        have hlt : X < (M + 1) * (M + 1) := Nat.lt_succ_sqrt X
        have hltR : (X : ℝ) < ((M : ℝ) + 1) ^ 2 := by
          have : (X : ℝ) < ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
          push_cast at this; nlinarith only [this]
        rw [Real.sqrt_lt' (by positivity)]; exact hltR
      have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
      linarith only [h1, hM4]
    have hsplit : ∑ p ∈ gPrimaryPrimes X, gGrossenCharM χ m p =
        (∑ p ∈ (gPrimaryPrimes X).filter (fun p => gnorm p ≤ M), gGrossenCharM χ m p) +
        (∑ p ∈ (gPrimaryPrimes X).filter (fun p => M < gnorm p), gGrossenCharM χ m p) := by
      have h := (Finset.sum_filter_add_sum_filter_not (gPrimaryPrimes X) (fun p => gnorm p ≤ M)
        (fun p => gGrossenCharM χ m p)).symm
      rw [h]; congr 2; ext p; simp only [Finset.mem_filter, not_le]
    have hlow_norm : ‖∑ p ∈ (gPrimaryPrimes X).filter (fun p => gnorm p ≤ M), gGrossenCharM χ m p‖ ≤
        15 * C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
      have hsubM : (gPrimaryPrimes X).filter (fun p => gnorm p ≤ M) ⊆ gPrimaryBall M := by
        intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpP, hleM⟩
        exact mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 (Finset.filter_subset _ _ hpP)).1, hleM⟩
      have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg M) hXpos.le]
        have h1 : M * M ≤ X := Nat.sqrt_le X
        have h2 : (M : ℝ) * (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
        nlinarith only [h2]
      have hsq0 := hsq X hX
      rw [Real.rpow_zero, mul_one] at hsq0
      calc ‖∑ p ∈ (gPrimaryPrimes X).filter (fun p => gnorm p ≤ M), gGrossenCharM χ m p‖
          ≤ ∑ p ∈ (gPrimaryPrimes X).filter (fun p => gnorm p ≤ M), ‖gGrossenCharM χ m p‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ (gPrimaryPrimes X).filter (fun p => gnorm p ≤ M), (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => norm_gGrossenCharM_le_one hd χ m p
        _ = (((gPrimaryPrimes X).filter (fun p => gnorm p ≤ M)).card : ℝ) := by simp
        _ ≤ ((gPrimaryBall M).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubM
        _ ≤ 15 * (M : ℝ) := card_gPrimaryBall_le M (by omega)
        _ ≤ 15 * Real.sqrt (X : ℝ) := mul_le_mul_of_nonneg_left hM_le_sqrt (by norm_num)
        _ ≤ 15 * (C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := mul_le_mul_of_nonneg_left hsq0 (by norm_num)
        _ = 15 * C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
    let S : ℕ → ℂ := fun n => ∑ p ∈ gPrimaryPrimes n, (Real.log (gnorm p : ℝ) : ℂ) * gGrossenCharM χ m p
    let c : ℕ → ℂ := fun n => (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)
    have hlogn_ge : ∀ n : ℕ, M ≤ n → Real.log (X : ℝ) / 4 ≤ Real.log (n : ℝ) := by
      intro n hnM
      have h1 : Real.sqrt (X : ℝ) / 2 ≤ (n : ℝ) := hM_real_ge.trans (by exact_mod_cast hnM)
      have hlogn_sub : Real.log (X : ℝ) / 2 - Real.log 2 ≤ Real.log (n : ℝ) := by
        calc Real.log (X : ℝ) / 2 - Real.log 2
            = Real.log (Real.sqrt (X : ℝ)) - Real.log 2 := by rw [Real.log_sqrt hXpos.le]
          _ = Real.log (Real.sqrt (X : ℝ) / 2) := (Real.log_div (Real.sqrt_pos.2 hXpos).ne' (by norm_num)).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h1
      have hlog2_lt1 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith only [this]
      linarith only [hlogn_sub, hlog2_lt1, hL_ge4]
    have hSn_bound : ∀ n : ℕ, M ≤ n → n ≤ X →
        ‖S n‖ ≤ C1 * (n : ℝ) / (Real.log (n : ℝ)) ^ B := by
      intro n hnM _hnX
      have hln := hlogn_ge n hnM
      have hln_pos : 0 < Real.log (n : ℝ) := by linarith only [hln, hlog_pos]
      have hpow_up : (Real.log (X : ℝ)) ^ A ≤ (Real.log (n : ℝ)) ^ (A + 1) := by
        have hstep1 : Real.log (X : ℝ) ≤ 4 * Real.log (n : ℝ) := by linarith only [hln]
        have hstep2 : (4 : ℝ) ^ A ≤ Real.log (n : ℝ) := by linarith only [hL_ge, hln]
        calc (Real.log (X : ℝ)) ^ A
            ≤ (4 * Real.log (n : ℝ)) ^ A := Real.rpow_le_rpow hlog_pos.le hstep1 hA.le
          _ = (4 : ℝ) ^ A * (Real.log (n : ℝ)) ^ A := Real.mul_rpow (by norm_num) hln_pos.le
          _ ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ A :=
              mul_le_mul_of_nonneg_right hstep2 (Real.rpow_nonneg hln_pos.le A)
          _ = (Real.log (n : ℝ)) ^ (A + 1) := by rw [Real.rpow_add hln_pos, Real.rpow_one, mul_comm]
      exact hsw n (by omega) d hd (hd_le.trans hpow_up) χ m hc_comp hnt (hm_le.trans hpow_up)
    have hhi_eq : ∑ p ∈ (gPrimaryPrimes X).filter (fun p => M < gnorm p), gGrossenCharM χ m p =
        ∑ n ∈ Finset.Icc (M + 1) X, c n * (S n - S (n - 1)) := by
      have hfiber : ∑ p ∈ (gPrimaryPrimes X).filter (fun p => M < gnorm p), gGrossenCharM χ m p =
          ∑ n ∈ Finset.Icc (M + 1) X,
            ∑ p ∈ ((gPrimaryPrimes X).filter (fun p => M < gnorm p)).filter (fun p => gnorm p = n),
              gGrossenCharM χ m p := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := gnorm)]
        intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpP, hgtM⟩
        exact Finset.mem_Icc.2 ⟨by omega, (mem_gPrimaryBall.1 (Finset.filter_subset _ _ hpP)).2⟩
      rw [hfiber]
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_Icc.1 hn with ⟨hn1, hnX⟩
      have hlogn_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hsub_pr : gPrimaryPrimes (n - 1) ⊆ gPrimaryPrimes n := by
        intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpB, hpr⟩
        exact Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hpB).1, by
          have := (mem_gPrimaryBall.1 hpB).2; omega⟩, hpr⟩
      have hsdiff_eq : gPrimaryPrimes n \ gPrimaryPrimes (n - 1) =
          ((gPrimaryPrimes X).filter (fun p => M < gnorm p)).filter (fun p => gnorm p = n) := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_filter, gPrimaryPrimes, mem_gPrimaryBall]
        constructor
        · rintro ⟨⟨⟨hp1, hle⟩, hpr⟩, hnot⟩
          have hge : gnorm p = n := by
            by_contra hne
            exact hnot ⟨⟨hp1, by omega⟩, hpr⟩
          exact ⟨⟨⟨⟨hp1, by omega⟩, hpr⟩, by omega⟩, hge⟩
        · rintro ⟨⟨⟨⟨hp1, _⟩, hpr⟩, _⟩, rfl⟩
          exact ⟨⟨⟨hp1, le_rfl⟩, hpr⟩, fun h => by have := h.1.2; omega⟩
      have hSdiff : S n - S (n - 1) =
          ∑ p ∈ ((gPrimaryPrimes X).filter (fun p => M < gnorm p)).filter (fun p => gnorm p = n),
            (Real.log (n : ℝ) : ℂ) * gGrossenCharM χ m p := by
        dsimp only [S]
        rw [← Finset.sum_sdiff_eq_sub hsub_pr, hsdiff_eq]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]
      rw [hSdiff, ← Finset.mul_sum, ← mul_assoc]
      dsimp only [c]
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hlogn_ne, one_mul]
    rw [hsplit, hhi_eq, abel_summation_Icc hM_lt_X c S]
    have hlogX1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hL_ge4]
    have hterm1 : ‖c X * S X‖ ≤ C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
      have h1 := hSn_bound X hM_lt_X.le le_rfl
      rw [norm_mul]
      dsimp only [c]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hlog_pos)]
      have hinv1 : (Real.log (X : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlogX1
      calc (Real.log (X : ℝ))⁻¹ * ‖S X‖
          ≤ 1 * (C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) :=
            mul_le_mul hinv1 h1 (norm_nonneg _) zero_le_one
        _ = C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := one_mul _
    have hterm2 : ‖c (M + 1) * S M‖ ≤ C1 * (4 : ℝ) ^ (B + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
      have h1 := hSn_bound M le_rfl hM_lt_X.le
      have hlogM := hlogn_ge M le_rfl
      have hlogM1 := hlogn_ge (M + 1) (Nat.le_succ M)
      have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM, hlog_pos]
      have hlogM1_pos : 0 < Real.log ((M + 1 : ℕ) : ℝ) := by linarith only [hlogM1, hlog_pos]
      have hinv_le : (Real.log ((M + 1 : ℕ) : ℝ))⁻¹ ≤ 4 / Real.log (X : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hlogM1_pos hlog_pos]; linarith only [hlogM1]
      have hpow_le : (Real.log (X : ℝ)) ^ B / (4 : ℝ) ^ B ≤ (Real.log (M : ℝ)) ^ B := by
        rw [← Real.div_rpow hlog_pos.le (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.rpow_le_rpow (by positivity) hlogM hB.le
      have hSn_X : ‖S M‖ ≤ C1 * (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
        have hMleX : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast hM_lt_X.le
        have hdiv : (M : ℝ) / (Real.log (M : ℝ)) ^ B ≤ (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogM_pos B) (Real.rpow_pos_of_pos hlog_pos B)]
          have hmul : (Real.log (X : ℝ)) ^ B ≤ (4 : ℝ) ^ B * (Real.log (M : ℝ)) ^ B := by
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ B)).1 hpow_le
            linarith only [this]
          calc (M : ℝ) * (Real.log (X : ℝ)) ^ B
              ≤ (X : ℝ) * ((4 : ℝ) ^ B * (Real.log (M : ℝ)) ^ B) :=
                mul_le_mul hMleX hmul (by positivity) hXpos.le
            _ = (4 : ℝ) ^ B * (X : ℝ) * (Real.log (M : ℝ)) ^ B := by ring
        calc ‖S M‖ ≤ C1 * ((M : ℝ) / (Real.log (M : ℝ)) ^ B) := by
              rw [← mul_div_assoc]; exact h1
          _ ≤ C1 * ((4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B) :=
              mul_le_mul_of_nonneg_left hdiv hC1.le
          _ = C1 * (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
      rw [norm_mul]
      dsimp only [c]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hlogM1_pos)]
      have h4inv : 4 / Real.log (X : ℝ) ≤ 4 := by
        rw [div_le_iff₀ hlog_pos]; linarith only [hlogX1]
      calc (Real.log ((M + 1 : ℕ) : ℝ))⁻¹ * ‖S M‖
          ≤ 4 * (C1 * (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B) :=
            mul_le_mul (hinv_le.trans h4inv) hSn_X (norm_nonneg _) (by norm_num)
        _ = C1 * ((4 : ℝ) ^ B * 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
        _ = C1 * (4 : ℝ) ^ (B + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
    have hterm3 : ‖∑ n ∈ Finset.Icc (M + 1) (X - 1), (c n - c (n + 1)) * S n‖ ≤
        C1 * (4 : ℝ) ^ (B + 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
      calc ‖∑ n ∈ Finset.Icc (M + 1) (X - 1), (c n - c (n + 1)) * S n‖
          ≤ ∑ n ∈ Finset.Icc (M + 1) (X - 1), ‖(c n - c (n + 1)) * S n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc (M + 1) (X - 1), (C1 * (4 : ℝ) ^ (B + 2) / (Real.log (X : ℝ)) ^ B) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rcases Finset.mem_Icc.1 hn with ⟨hn1, hnX1⟩
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hln := hlogn_ge n (by omega)
            have hln_pos : 0 < Real.log (n : ℝ) := by linarith only [hln, hlog_pos]
            have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
            have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
              Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
            have hdiff_nn : 0 ≤ (Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ :=
              sub_nonneg.2 (inv_anti₀ hln_pos hln_le)
            have hlog_step : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
              rw [← Real.log_div (by positivity) hn_pos.ne']
              have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
              have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
                push_cast; field_simp [hn_pos.ne']; ring
              linarith only [h1, h2]
            have hcdiff : ‖c n - c (n + 1)‖ ≤ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
              dsimp only [c]
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
              have heq : (Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ =
                  (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                    (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
                field_simp [hln_pos.ne', hln1_pos.ne']
              rw [heq]
              calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                      (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
                  ≤ (1 / (n : ℝ)) / (Real.log (n : ℝ) * Real.log (n : ℝ)) := by
                    refine div_le_div₀ (by positivity) hlog_step (mul_pos hln_pos hln_pos)
                      (mul_le_mul_of_nonneg_left hln_le hln_pos.le)
                _ = 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by rw [sq, div_div]
            have hSn := hSn_bound n (by omega) (by omega)
            have hprod_le : ‖(c n - c (n + 1)) * S n‖ ≤ C1 / (Real.log (n : ℝ)) ^ (B + 2) := by
              rw [norm_mul]
              calc ‖c n - c (n + 1)‖ * ‖S n‖
                  ≤ (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) * (C1 * (n : ℝ) / (Real.log (n : ℝ)) ^ B) :=
                    mul_le_mul hcdiff hSn (norm_nonneg _) (by positivity)
                _ = C1 / ((Real.log (n : ℝ)) ^ B * (Real.log (n : ℝ)) ^ 2) := by
                    field_simp [hn_pos.ne', hln_pos.ne', (Real.rpow_pos_of_pos hln_pos B).ne']
                _ = C1 / (Real.log (n : ℝ)) ^ (B + 2) := by
                    congr 1; rw [Real.rpow_add hln_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hpow_cmp : (Real.log (X : ℝ)) ^ (B + 2) / (4 : ℝ) ^ (B + 2) ≤ (Real.log (n : ℝ)) ^ (B + 2) := by
              rw [← Real.div_rpow hlog_pos.le (by norm_num : (0 : ℝ) ≤ 4)]
              exact Real.rpow_le_rpow (by positivity) hln (by linarith only [hB])
            have hdiv_le : C1 / (Real.log (n : ℝ)) ^ (B + 2) ≤
                C1 * (4 : ℝ) ^ (B + 2) / (Real.log (X : ℝ)) ^ (B + 2) := by
              rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hln_pos _) (Real.rpow_pos_of_pos hlog_pos _)]
              have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (B + 2))).1 hpow_cmp
              nlinarith only [hC1, hmul]
            have hdrop2 : (Real.log (X : ℝ)) ^ B ≤ (Real.log (X : ℝ)) ^ (B + 2) := by
              exact Real.rpow_le_rpow_of_exponent_le hlogX1 (by linarith)
            calc ‖(c n - c (n + 1)) * S n‖
                ≤ C1 * (4 : ℝ) ^ (B + 2) / (Real.log (X : ℝ)) ^ (B + 2) := hprod_le.trans hdiv_le
              _ ≤ C1 * (4 : ℝ) ^ (B + 2) / (Real.log (X : ℝ)) ^ B :=
                  div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog_pos B) hdrop2
        _ = ((Finset.Icc (M + 1) (X - 1)).card : ℝ) * (C1 * (4 : ℝ) ^ (B + 2) / (Real.log (X : ℝ)) ^ B) := by
            simp
        _ ≤ (X : ℝ) * (C1 * (4 : ℝ) ^ (B + 2) / (Real.log (X : ℝ)) ^ B) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard_le : (Finset.Icc (M + 1) (X - 1)).card ≤ X := by
              rw [Nat.card_Icc]; omega
            exact_mod_cast hcard_le
        _ = C1 * (4 : ℝ) ^ (B + 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
    have htri1 := norm_add_le
      (∑ p ∈ (gPrimaryPrimes X).filter (fun p => gnorm p ≤ M), gGrossenCharM χ m p)
      (c X * S X - c (M + 1) * S M + ∑ n ∈ Finset.Icc (M + 1) (X - 1), (c n - c (n + 1)) * S n)
    have htri2 := norm_add_le (c X * S X - c (M + 1) * S M)
      (∑ n ∈ Finset.Icc (M + 1) (X - 1), (c n - c (n + 1)) * S n)
    have htri3 := norm_sub_le (c X * S X) (c (M + 1) * S M)
    calc ‖(∑ p ∈ (gPrimaryPrimes X).filter (fun p => gnorm p ≤ M), gGrossenCharM χ m p) +
            (c X * S X - c (M + 1) * S M + ∑ n ∈ Finset.Icc (M + 1) (X - 1), (c n - c (n + 1)) * S n)‖
        ≤ 15 * C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B +
          (C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B +
            C1 * (4 : ℝ) ^ (B + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ B +
            C1 * (4 : ℝ) ^ (B + 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by
          linarith only [htri1, htri2, htri3, hlow_norm, hterm1, hterm2, hterm3]
      _ = Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by dsimp only [Cbig]; ring
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)

/-- **Unweighted Prime Sum Siegel–Walfisz for primary Gaussian Grössencharacters**
`χ(z) (z/|z|)^{4k}` (`IsEvenChar χ`, `χ ≠ 1 ∨ k ≠ 0`). -/
theorem gaussian_grossen_siegel_walfisz_primes (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : GaussianChar d) (k : ℤ), IsEvenChar χ → (χ ≠ 1 ∨ k ≠ 0) →
          (|(k : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ p ∈ gPrimaryPrimes X, gGrossenChar χ k p‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C0, hC0, hsw⟩ := gaussian_grossenM_siegel_walfisz_primes (A + 1) B (by linarith only [hA]) hB
  let N0 : ℕ := max 3 ⌈Real.exp 4⌉₊
  let Csmall : ℝ := 15 * (Real.log (N0 : ℝ)) ^ B
  refine ⟨max C0 Csmall, lt_of_lt_of_le hC0 (le_max_left _ _), fun X hX d hd hd_le χ k he hnt hk_le => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ p ∈ gPrimaryPrimes X, gGrossenChar χ k p‖ ≤ 15 * (X : ℝ) := by
      calc ‖∑ p ∈ gPrimaryPrimes X, gGrossenChar χ k p‖
          ≤ ∑ p ∈ gPrimaryPrimes X, ‖gGrossenChar χ k p‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ gPrimaryPrimes X, (1 : ℝ) := Finset.sum_le_sum fun p _ => norm_gGrossenChar_le_one hd χ k p
        _ = ((gPrimaryPrimes X).card : ℝ) := by simp
        _ ≤ ((gPrimaryBall X).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ 15 * (X : ℝ) := card_gPrimaryBall_le X (by omega)
    have hpow_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlog_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc ‖∑ p ∈ gPrimaryPrimes X, gGrossenChar χ k p‖
        ≤ (15 * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          have hne := (Real.rpow_pos_of_pos hlog_pos B).ne'
          calc ‖∑ p ∈ gPrimaryPrimes X, gGrossenChar χ k p‖ ≤ 15 * (X : ℝ) := htriv
            _ = (15 * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by field_simp [hne]
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hXpos.le) (by positivity)
      _ ≤ max C0 Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hL4 : (4 : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp 4 ≤ (N0 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 ⌈Real.exp 4⌉₊)
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 4) (h1.trans h2.le)
    have hpow_step : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [Real.rpow_add hlog_pos, Real.rpow_one]
      have : 1 ≤ Real.log (X : ℝ) := by linarith only [hL4]
      nlinarith only [this, Real.rpow_pos_of_pos hlog_pos A]
    have h4k_le : (|((4 * k : ℤ) : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        Real.rpow_add hlog_pos, Real.rpow_one]
      calc 4 * |(k : ℝ)| ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A :=
            mul_le_mul hL4 hk_le (abs_nonneg _) (by linarith only [hL4])
        _ = (Real.log (X : ℝ)) ^ A * Real.log (X : ℝ) := mul_comm _ _
    have hnt' : χ ≠ 1 ∨ (4 * k : ℤ) ≠ 0 := by
      rcases hnt with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega)
    have hmain := hsw X hX d hd (hd_le.trans hpow_step) χ (4 * k)
      ((isCompatibleGrossenChar_mul_four_iff χ k).2 he) hnt' h4k_le
    exact hmain.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity))

/-! ### Part 2: Squarefree-Norm Möbius `μ(N(z))` Siegel–Walfisz -/

private lemma gmul_star_eq_gnorm (z : GaussianInt) :
    z * star z = (gnorm z : GaussianInt) := by
  have hst : star z = ⟨z.re, -z.im⟩ := rfl
  have hnat : (gnorm z : GaussianInt) = ⟨(gnorm z : ℤ), 0⟩ := rfl
  rw [hst, hnat]
  apply Zsqrtd.ext
  · simp only [Zsqrtd.re_mul, gnorm_eq_int]; ring
  · simp only [Zsqrtd.im_mul]; ring

private lemma natCast_dvd_iff_dvd_re_im (k : ℕ) (z : GaussianInt) :
    (k : GaussianInt) ∣ z ↔ (k : ℤ) ∣ z.re ∧ (k : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨w.re, ?_⟩, ⟨w.im, ?_⟩⟩
    · have := congrArg Zsqrtd.re hw; simpa using this
    · have := congrArg Zsqrtd.im hw; simpa using this
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [ha, hb]

private lemma natCast_dvd_iff_dvd_gcd (k : ℕ) (z : GaussianInt) :
    (k : GaussianInt) ∣ z ↔ k ∣ Int.gcd z.re z.im := by
  rw [natCast_dvd_iff_dvd_re_im, Int.natCast_dvd, Int.natCast_dvd, Int.gcd, Nat.dvd_gcd_iff]

private lemma prime_dvd_nat_cast_exists_prime {p : GaussianInt} (hp : Prime p) :
    ∀ {n : ℕ}, 0 < n → p ∣ (n : GaussianInt) → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ p ∣ (q : GaussianInt) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hdvd
    by_cases hn1 : n = 1
    · subst hn1
      simp only [Nat.cast_one] at hdvd
      exact absurd (isUnit_of_dvd_one hdvd) hp.not_isUnit
    · have hge2 : 2 ≤ n := by omega
      let q := n.minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm⟩ := hq_dvd
      have hm_pos : 0 < m := by
        by_contra h0
        have : m = 0 := by omega
        rw [this, mul_zero] at hm; omega
      have hm_lt : m < n := by
        have hq2 : 2 ≤ q := hq_pr.two_le
        nlinarith only [hm, hq2, hm_pos]
      have hdvd' : p ∣ (q : GaussianInt) * (m : GaussianInt) := by
        rw [← Nat.cast_mul, ← hm]; exact hdvd
      rcases hp.dvd_or_dvd hdvd' with h1 | h2
      · exact ⟨q, hq_pr, ⟨m, hm⟩, h1⟩
      · obtain ⟨r, hr_pr, hr_m, hr_p⟩ := ih m hm_lt hm_pos h2
        exact ⟨r, hr_pr, dvd_trans hr_m ⟨q, by linarith only [hm]⟩, hr_p⟩

private lemma gPrime_gnorm_prime_of_not_nat_prime_dvd {p : GaussianInt} (hp : Prime p)
    (hno : ∀ q : ℕ, q.Prime → ¬ (q : GaussianInt) ∣ p) :
    (gnorm p).Prime := by
  have hgn_pos : 0 < gnorm p := (gnorm_pos_iff p).2 hp.ne_zero
  have hp_dvd_gn : p ∣ (gnorm p : GaussianInt) := ⟨star p, (gmul_star_eq_gnorm p).symm⟩
  obtain ⟨q, hq_pr, hq_dvd, hp_dvd_q⟩ := prime_dvd_nat_cast_exists_prime hp hgn_pos hp_dvd_gn
  have hgn_dvd_q2 : gnorm p ∣ q ^ 2 := by
    have h := gnorm_dvd_of_dvd hp_dvd_q
    rwa [gnorm_natCast] at h
  rcases (Nat.dvd_prime_pow hq_pr).1 hgn_dvd_q2 with ⟨e, he_le, hgn_eq⟩
  have he_ne0 : e ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hgn_eq
    exact hp.not_isUnit ((isUnit_iff_gnorm_eq_one p).2 hgn_eq)
  have he_ne2 : e ≠ 2 := by
    intro h2; rw [h2] at hgn_eq
    obtain ⟨u, hu⟩ := hp_dvd_q
    have hgn_u : gnorm u = 1 := by
      have h := congrArg gnorm hu
      rw [gnorm_natCast, gnorm_mul, hgn_eq] at h
      have hq2_pos : 0 < q ^ 2 := pow_pos hq_pr.pos 2
      nlinarith only [h, hq2_pos]
    have hu_unit : IsUnit u := (isUnit_iff_gnorm_eq_one u).2 hgn_u
    rcases hu_unit with ⟨v, rfl⟩
    exact hno q hq_pr ⟨(v⁻¹ : GaussianIntˣ), by rw [hu, mul_assoc]; simp⟩
  have he1 : e = 1 := by omega
  rw [hgn_eq, he1, pow_one]
  exact hq_pr

private lemma gnorm_injOn_gPrimeFactors_of_gcd_eq_one {z : GaussianInt} (_hz : IsPrimary z)
    (hgcd : Int.gcd z.re z.im = 1) :
    Set.InjOn gnorm (gPrimeFactors z : Set GaussianInt) := by
  intro p1 hp1 p2 hp2 heq
  by_contra hne
  have hp1_mem := mem_gPrimeFactors.1 hp1
  have hp2_mem := mem_gPrimeFactors.1 hp2
  have hno : ∀ p ∈ gPrimeFactors z, ∀ q : ℕ, q.Prime → ¬ (q : GaussianInt) ∣ p := by
    intro p hp q hq hd
    have hqz : (q : GaussianInt) ∣ z := dvd_trans hd (mem_gPrimeFactors.1 hp).2.2
    have hqdvd : q ∣ Int.gcd z.re z.im := (natCast_dvd_iff_dvd_gcd q z).1 hqz
    rw [hgcd] at hqdvd
    exact hq.ne_one (Nat.dvd_one.1 hqdvd)
  have hq_pr : (gnorm p1).Prime := gPrime_gnorm_prime_of_not_nat_prime_dvd hp1_mem.2.1.2 (hno p1 hp1)
  have hp2_dvd_q : p2 ∣ (gnorm p1 : GaussianInt) := by
    rw [heq]; exact ⟨star p2, (gmul_star_eq_gnorm p2).symm⟩
  rw [← gmul_star_eq_gnorm p1] at hp2_dvd_q
  rcases hp2_mem.2.1.2.dvd_or_dvd hp2_dvd_q with hd1 | hd2
  · exact primaryPrime_not_dvd_of_ne hp2_mem.2.1 hp1_mem.2.1 (Ne.symm hne) hd1
  · obtain ⟨u, hu⟩ := hd2
    have hgn_star : gnorm (star p1) = gnorm p1 := by
      have h : (gnorm (star p1) : ℤ) = (gnorm p1 : ℤ) := by
        cases p1 with
        | mk a b =>
          rw [gnorm_eq_int, gnorm_eq_int]
          change a ^ 2 + (-b) ^ 2 = a ^ 2 + b ^ 2
          ring
      exact_mod_cast h
    have hgn_u : gnorm u = 1 := by
      have h := congrArg gnorm hu
      rw [hgn_star, gnorm_mul, ← heq] at h
      have hp1_pos : 0 < gnorm p1 := hq_pr.pos
      nlinarith only [h, hp1_pos]
    have hp12_dvd : p1 * p2 ∣ z := by
      have hcop : IsCoprime p1 p2 := by
        rw [← gCoprime_iff_isCoprime hp1_mem.2.1.2.ne_zero hp2_mem.2.1.2.ne_zero]
        refine ⟨hp1_mem.2.1.2.ne_zero, hp2_mem.2.1.2.ne_zero, Finset.disjoint_left.2 fun r hr1 hr2 => ?_⟩
        have hr_pp := (mem_gPrimeFactors.1 hr1).2.1
        have hr_eq1 : r = p1 := by
          obtain ⟨w, hw⟩ := (mem_gPrimeFactors.1 hr1).2.2
          rcases hp1_mem.2.1.2.irreducible.isUnit_or_isUnit hw with h1 | h2
          · exact absurd h1 hr_pp.2.not_isUnit
          · rcases h2 with ⟨v, rfl⟩
            exact primary_unique hr_pp.1 hp1_mem.2.1.1 ⟨v, hw.symm⟩
        have hr_eq2 : r = p2 := by
          obtain ⟨w, hw⟩ := (mem_gPrimeFactors.1 hr2).2.2
          rcases hp2_mem.2.1.2.irreducible.isUnit_or_isUnit hw with h1 | h2
          · exact absurd h1 hr_pp.2.not_isUnit
          · rcases h2 with ⟨v, rfl⟩
            exact primary_unique hr_pp.1 hp2_mem.2.1.1 ⟨v, hw.symm⟩
        exact hne (hr_eq1.symm.trans hr_eq2)
      exact hcop.mul_dvd hp1_mem.2.2 hp2_mem.2.2
    have hqz : (gnorm p1 : GaussianInt) ∣ z := by
      rw [← gmul_star_eq_gnorm p1, hu, ← mul_assoc]
      rcases (isUnit_iff_gnorm_eq_one u).2 hgn_u with ⟨v, rfl⟩
      exact dvd_trans ⟨(v⁻¹ : GaussianIntˣ), by rw [mul_assoc]; simp⟩ hp12_dvd
    have hqdvd : gnorm p1 ∣ Int.gcd z.re z.im := (natCast_dvd_iff_dvd_gcd _ z).1 hqz
    rw [hgcd] at hqdvd
    exact hq_pr.ne_one (Nat.dvd_one.1 hqdvd)

private lemma sum_moebius_divisors_eq (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℂ) = if n = 1 then 1 else 0 := by
  have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
      (1 : ArithmeticFunction ℤ) n := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
  have hsum : ∑ x ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ k ∈ n.divisors, ArithmeticFunction.moebius k := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hdiv_ne : n / k ≠ 0 := by
      have hk_le : k ≤ n := Nat.le_of_dvd hn (Nat.mem_divisors.1 hk).1
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 hk).1 hn
      exact (Nat.div_pos hk_le hk_pos).ne'
    simp [ArithmeticFunction.zeta_apply, hdiv_ne]
  rw [hsum] at h1
  have hcast := congrArg (Int.cast (R := ℂ)) h1
  simpa using hcast

private lemma nat_prime_dvd_finset_prod {r : ℕ} (hr : r.Prime) {s : Finset ℕ}
    (hd : r ∣ ∏ q ∈ s, q) : ∃ q ∈ s, r ∣ q := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact absurd (Nat.dvd_one.1 hd) hr.ne_one
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat] at hd
    rcases hr.dvd_mul.1 hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨q, hq, hrq⟩ := ih h2
      exact ⟨q, Finset.mem_insert_of_mem hq, hrq⟩

/-- **Exact divisor identity relating `μ(N(z))` and `μ_G(z)`** for primary Gaussian integers:
`μ(N(z)) = (∑_{k ∣ gcd(z.re, z.im)} μ(k)) · μ_G(z)`. -/
lemma natMu_gnorm_eq_sum_gMu {z : GaussianInt} (hz : IsPrimary z) :
    (ArithmeticFunction.moebius (gnorm z) : ℂ) =
      (∑ k ∈ (Int.gcd z.re z.im).divisors, (ArithmeticFunction.moebius k : ℂ)) * (gMu z : ℂ) := by
  have hz_ne : z ≠ 0 := isPrimary_ne_zero hz
  have hgcd_pos : 0 < Int.gcd z.re z.im := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hre0 : z.re = 0 := by
      have := Int.gcd_eq_zero_iff.1 h0; exact this.1
    linarith only [hz.1, hre0]
  rw [sum_moebius_divisors_eq _ hgcd_pos]
  by_cases hgcd : Int.gcd z.re z.im = 1
  · rw [ite_eq_left hgcd, one_mul]
    by_cases hsf : gSquarefree z
    · have hmu_g : (gMu z : ℂ) = ((-1 : ℤ) ^ (gPrimeFactors z).card : ℂ) := by
        unfold gMu; rw [ite_eq_left ⟨hz, hsf⟩]; norm_cast
      have hno : ∀ p ∈ gPrimeFactors z, ∀ q : ℕ, q.Prime → ¬ (q : GaussianInt) ∣ p := by
        intro p hp q hq hd
        have hqz : (q : GaussianInt) ∣ z := dvd_trans hd (mem_gPrimeFactors.1 hp).2.2
        have hqdvd : q ∣ Int.gcd z.re z.im := (natCast_dvd_iff_dvd_gcd q z).1 hqz
        rw [hgcd] at hqdvd
        exact hq.ne_one (Nat.dvd_one.1 hqdvd)
      have hgn_prod : gnorm z = ∏ q ∈ (gPrimeFactors z).image gnorm, q := by
        rw [Finset.prod_image (fun p1 hp1 p2 hp2 => gnorm_injOn_gPrimeFactors_of_gcd_eq_one hz hgcd hp1 hp2),
          gnorm_eq_prod_gPrimeFactors hz_ne]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hle1 : gVal z p ≤ 1 := hsf.2 p hp
        have hge1 : 1 ≤ gVal z p := by
          have hp_mem := mem_gPrimeFactors.1 hp
          have h1 := (pow_dvd_iff_le_gVal hz_ne hp_mem.2.1.2 1).1 (by simpa using hp_mem.2.2)
          exact h1
        have hval1 : gVal z p = 1 := by omega
        rw [hval1, pow_one]
      have himg_pr : ∀ q ∈ (gPrimeFactors z).image gnorm, q.Prime := by
        intro q hq
        rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
        exact gPrime_gnorm_prime_of_not_nat_prime_dvd (mem_gPrimeFactors.1 hp).2.1.2 (hno p hp)
      have hsf_nat : Squarefree (gnorm z) := by
        rw [hgn_prod]
        rw [Nat.squarefree_iff_prime_squarefree]
        intro r hr hsq_dvd
        have hr_in : r ∈ (gPrimeFactors z).image gnorm := by
          have hdvd1 : r ∣ ∏ q ∈ (gPrimeFactors z).image gnorm, q :=
            dvd_trans (dvd_mul_left r r) hsq_dvd
          rcases nat_prime_dvd_finset_prod hr hdvd1 with ⟨q, hq, hrq⟩
          have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr (himg_pr q hq)).1 hrq
          rwa [heq]
        rw [← Finset.mul_prod_erase _ _ hr_in] at hsq_dvd
        have hr_dvd_rest : r ∣ ∏ q ∈ ((gPrimeFactors z).image gnorm).erase r, q := by
          obtain ⟨t, ht⟩ := hsq_dvd
          refine ⟨t, ?_⟩
          have hr_pos : 0 < r := hr.pos
          nlinarith only [ht, hr_pos]
        rcases nat_prime_dvd_finset_prod hr hr_dvd_rest with ⟨q, hq, hrq⟩
        have hne_qr : q ≠ r := (Finset.mem_erase.1 hq).1
        have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr (himg_pr q (Finset.mem_erase.1 hq).2)).1 hrq
        exact hne_qr heq.symm
      have hcard_eq : ArithmeticFunction.cardFactors (gnorm z) = (gPrimeFactors z).card := by
        have hcard_img : ((gPrimeFactors z).image gnorm).card = (gPrimeFactors z).card :=
          Finset.card_image_of_injOn (gnorm_injOn_gPrimeFactors_of_gcd_eq_one hz hgcd)
        have hcard_prod : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
            ArithmeticFunction.cardFactors (∏ q ∈ s, q) = s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp [ArithmeticFunction.cardFactors]
          | @insert q s hqs ih =>
            intro hpr
            have hq_pr : q.Prime := hpr q (Finset.mem_insert_self q s)
            have hs_pr : ∀ r ∈ s, r.Prime := fun r hr => hpr r (Finset.mem_insert_of_mem hr)
            have hs_ne0 : ∏ r ∈ s, r ≠ 0 := Finset.prod_ne_zero_iff.2 fun r hr => (hs_pr r hr).ne_zero
            rw [Finset.prod_insert hqs, Finset.card_insert_of_notMem hqs,
              ArithmeticFunction.cardFactors_mul hq_pr.ne_zero hs_ne0,
              ArithmeticFunction.cardFactors_apply_prime hq_pr, ih hs_pr, add_comm]
        rw [← hcard_img, hgn_prod]
        exact hcard_prod _ himg_pr
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsf_nat, hcard_eq, hmu_g]
      push_cast; rfl
    · have hmu_g0 : gMu z = 0 := by unfold gMu; rw [ite_eq_right (fun h => hsf h.2)]
      have hnot_sf : ¬ Squarefree (gnorm z) := by
        intro hsf_nat
        apply hsf
        rw [gSquarefree_iff_forall_prime]
        refine ⟨hz_ne, fun p hp hp2 => ?_⟩
        have hgn_dvd : gnorm p * gnorm p ∣ gnorm z := by
          have h := gnorm_dvd_of_dvd hp2
          rwa [sq, gnorm_mul] at h
        have hunit : IsUnit (gnorm p) := hsf_nat (gnorm p) hgn_dvd
        have h1 : gnorm p = 1 := Nat.isUnit_iff.1 hunit
        exact hp.not_isUnit ((isUnit_iff_gnorm_eq_one p).2 h1)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf, hmu_g0]
  · rw [ite_eq_right hgcd, zero_mul]
    have hnot_sf : ¬ Squarefree (gnorm z) := by
      intro hsf_nat
      have hge2 : 2 ≤ Int.gcd z.re z.im := by omega
      let q := (Int.gcd z.re z.im).minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by omega)
      have hqz : (q : GaussianInt) ∣ z := (natCast_dvd_iff_dvd_gcd q z).2 (Nat.minFac_dvd _)
      have hq2_dvd : q * q ∣ gnorm z := by
        have h := gnorm_dvd_of_dvd hqz
        rwa [gnorm_natCast, sq] at h
      exact hq_pr.ne_one (Nat.isUnit_iff.1 (hsf_nat q hq2_dvd))
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf]
    simp

private lemma isPrimary_natCast_mul_iff {k : ℕ} (hk : 0 < k) (w : GaussianInt) :
    IsPrimary ((k : GaussianInt) * w) ↔ IsPrimary w := by
  unfold IsPrimary
  have hk0 : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hk_mk : (k : GaussianInt) = ⟨(k : ℤ), 0⟩ := rfl
  have hre : (((k : GaussianInt) * w).re) = (k : ℤ) * w.re := by
    rw [hk_mk]; simp only [Zsqrtd.re_mul]; ring
  have him : (((k : GaussianInt) * w).im) = (k : ℤ) * w.im := by
    rw [hk_mk]; simp only [Zsqrtd.im_mul]; ring
  rw [hre, him]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨pos_of_mul_pos_right h1 hk0.le, nonneg_of_mul_nonneg_right h2 hk0⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_pos hk0 h1, mul_nonneg hk0.le h2⟩

private lemma gMu_natCast_mul_gGrossenCharM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ)
    {k : ℕ} (hk : 0 < k) {w : GaussianInt} (hw : IsPrimary w) :
    (gMu ((k : GaussianInt) * w) : ℂ) * gGrossenCharM χ m ((k : GaussianInt) * w) =
      (gMu (k : GaussianInt) : ℂ) * gGrossenCharM χ m (k : GaussianInt) *
        ((gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w) := by
  have hk_ne : (k : GaussianInt) ≠ 0 := by exact_mod_cast hk.ne'
  have hw_ne : w ≠ 0 := isPrimary_ne_zero hw
  have hk_prim : IsPrimary (k : GaussianInt) := by
    unfold IsPrimary
    have hk0 : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    exact ⟨by simpa using hk0, by simp⟩
  have hkw_prim : IsPrimary ((k : GaussianInt) * w) := (isPrimary_natCast_mul_iff hk w).2 hw
  by_cases hcop : IsCoprime w (k : GaussianInt)
  · have hgc : gCoprime (k : GaussianInt) w :=
      (gCoprime_iff_isCoprime hk_ne hw_ne).2 hcop.symm
    have hmu_mul : gMu ((k : GaussianInt) * w) = gMu (k : GaussianInt) * gMu w := by
      have h := gMu_mul_of_gCoprime hgc
      rwa [primary_eq_self hkw_prim, primary_eq_self hk_prim, primary_eq_self hw] at h
    rw [hmu_mul, Int.cast_mul, gGrossenCharM_mul]
    by_cases hcopd : IsCoprime w d
    · have hcop_dk : IsCoprime w (d * (k : GaussianInt)) := hcopd.mul_right hcop
      have hchar_eq : gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w =
          gGrossenCharM χ m w := by
        unfold gGrossenCharM
        rw [gChangeLevel_eval_of_isCoprime _ χ hcop_dk]
      rw [hchar_eq]; ring
    · have hnot_dk : ¬ IsCoprime w (d * (k : GaussianInt)) := fun h => hcopd h.of_mul_right_left
      have h0a : gGrossenCharM χ m w = 0 := by
        unfold gGrossenCharM; rw [gCharEval_eq_zero_of_not_isCoprime χ hcopd, zero_mul]
      have h0b : gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w = 0 := by
        unfold gGrossenCharM; rw [gCharEval_eq_zero_of_not_isCoprime _ hnot_dk, zero_mul]
      rw [h0a, h0b]; ring
  · have hnot_dk : ¬ IsCoprime w (d * (k : GaussianInt)) := fun h => hcop h.of_mul_right_right
    have h0b : gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w = 0 := by
      unfold gGrossenCharM; rw [gCharEval_eq_zero_of_not_isCoprime _ hnot_dk, zero_mul]
    have hnot_sf : ¬ gSquarefree ((k : GaussianInt) * w) := by
      intro hsf
      apply hcop
      rw [← gCoprime_iff_isCoprime hw_ne hk_ne]
      refine ⟨hw_ne, hk_ne, Finset.disjoint_left.2 fun p hpw hpk => ?_⟩
      have hpp := (mem_gPrimeFactors.1 hpw).2.1
      have hp2 : p ^ 2 ∣ (k : GaussianInt) * w := by
        rw [sq]; exact mul_dvd_mul (mem_gPrimeFactors.1 hpk).2.2 (mem_gPrimeFactors.1 hpw).2.2
      exact (gSquarefree_iff_forall_prime.1 hsf).2 p hpp.2 hp2
    have hmu0 : gMu ((k : GaussianInt) * w) = 0 := by
      unfold gMu; rw [ite_eq_right (fun h => hnot_sf h.2)]
    rw [hmu0, h0b]; simp

private lemma sum_gPrimaryBall_natMu_gnorm_eq (X : ℕ) {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    ∑ z ∈ gPrimaryBall X, (ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenCharM χ m z =
      ∑ k ∈ Finset.Icc 1 (Nat.sqrt X),
        (ArithmeticFunction.moebius k : ℂ) * (gMu (k : GaussianInt) : ℂ) * gGrossenCharM χ m (k : GaussianInt) *
          ∑ w ∈ gPrimaryBall (X / k ^ 2),
            (gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w := by
  have hstep1 : ∑ z ∈ gPrimaryBall X, (ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenCharM χ m z =
      ∑ z ∈ gPrimaryBall X, ∑ k ∈ Finset.Icc 1 (Nat.sqrt X),
        if (k : GaussianInt) ∣ z then
          (ArithmeticFunction.moebius k : ℂ) * (gMu z : ℂ) * gGrossenCharM χ m z
        else 0 := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzP : IsPrimary z := (mem_gPrimaryBall.1 hz).1
    have hgn_le : gnorm z ≤ X := (mem_gPrimaryBall.1 hz).2
    rw [natMu_gnorm_eq_sum_gMu hzP, Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => by ring
    ext k
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, natCast_dvd_iff_dvd_gcd]
    have hgcd_ne : Int.gcd z.re z.im ≠ 0 := by
      intro h0
      have hre0 := (Int.gcd_eq_zero_iff.1 h0).1
      linarith only [hzP.1, hre0]
    constructor
    · rintro ⟨hkd, _⟩
      have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hkd (Nat.pos_of_ne_zero hgcd_ne)
      have hk2_le : k * k ≤ X := by
        have hkz : (k : GaussianInt) ∣ z := (natCast_dvd_iff_dvd_gcd k z).2 hkd
        have h1 : k ^ 2 ∣ gnorm z := by simpa [gnorm_natCast] using gnorm_dvd_of_dvd hkz
        have h2 : k ^ 2 ≤ gnorm z := Nat.le_of_dvd ((gnorm_pos_iff z).2 (isPrimary_ne_zero hzP)) h1
        rw [sq] at h2; omega
      exact ⟨⟨hk_pos, Nat.le_sqrt.2 hk2_le⟩, hkd⟩
    · rintro ⟨_, hkd⟩
      exact ⟨hkd, hgcd_ne⟩
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : 0 < k := by have := (Finset.mem_Icc.1 hk).1; omega
  have hk_ne : (k : GaussianInt) ≠ 0 := by exact_mod_cast hk_pos.ne'
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun w _ => (k : GaussianInt) * w) ?_ ?_ ?_ ?_
  · intro w hw
    rcases mem_gPrimaryBall.1 hw with ⟨hwP, hw_le⟩
    refine Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨(isPrimary_natCast_mul_iff hk_pos w).2 hwP, ?_⟩,
      dvd_mul_right _ _⟩
    rw [gnorm_mul, gnorm_natCast]
    have hk2_pos : 0 < k ^ 2 := by positivity
    exact (Nat.le_div_iff_mul_le hk2_pos).1 hw_le |> fun h => by rwa [mul_comm]
  · intro w1 _ w2 _ heq
    exact mul_left_cancel₀ hk_ne heq
  · intro z hz
    rcases Finset.mem_filter.1 hz with ⟨hzB, ⟨w, rfl⟩⟩
    rcases mem_gPrimaryBall.1 hzB with ⟨hkwP, hkw_le⟩
    refine ⟨w, mem_gPrimaryBall.2 ⟨(isPrimary_natCast_mul_iff hk_pos w).1 hkwP, ?_⟩, rfl⟩
    rw [gnorm_mul, gnorm_natCast] at hkw_le
    exact (Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [mul_comm])
  · intro w hw
    have h := gMu_natCast_mul_gGrossenCharM χ m hk_pos (mem_gPrimaryBall.1 hw).1
    calc (ArithmeticFunction.moebius k : ℂ) * (gMu (k : GaussianInt) : ℂ) *
            gGrossenCharM χ m (k : GaussianInt) *
            ((gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w)
        = (ArithmeticFunction.moebius k : ℂ) *
            ((gMu (k : GaussianInt) : ℂ) * gGrossenCharM χ m (k : GaussianInt) *
              ((gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w)) := by ring
      _ = (ArithmeticFunction.moebius k : ℂ) *
            ((gMu ((k : GaussianInt) * w) : ℂ) * gGrossenCharM χ m ((k : GaussianInt) * w)) := by rw [← h]
      _ = (ArithmeticFunction.moebius k : ℂ) * (gMu ((k : GaussianInt) * w) : ℂ) *
            gGrossenCharM χ m ((k : GaussianInt) * w) := by ring

private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ if a = 1 then 2 else 1 / ((a : ℝ) - 1) := by
  by_cases h1 : a = 1
  · subst h1
    rw [ite_eq_left rfl]
    by_cases hb : b = 0
    · subst hb; simp
    · have hIcc : Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1term : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
      rw [h1term]
      have htel : ∑ k ∈ Finset.Icc 2 b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤
          ∑ k ∈ Finset.Icc 2 b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).1
        have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hk2]
        have hk0 : (0 : ℝ) < (k : ℝ) := by linarith only [hk2]
        have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp [hkm1.ne', hk0.ne']; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (mul_pos hkm1 hk0) (by nlinarith only [hk0])
      have hsum_tel : ∀ n : ℕ, ∑ k ∈ Finset.Icc 2 n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          by_cases hm : m = 0
          · subst hm; simp
          · by_cases hm1 : m = 1
            · subst hm1; norm_num
            · have hI : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have htel_eq : ∀ r : ℕ, 2 ≤ r →
                  ∑ k ∈ Finset.Icc 2 r, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (r : ℝ) := by
                intro r hr
                induction r with
                | zero => omega
                | succ s ihs =>
                  by_cases hs1 : s = 1
                  · subst hs1; norm_num
                  · have hIs : Finset.Icc 2 (s + 1) = insert (s + 1) (Finset.Icc 2 s) := by
                      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hIs, Finset.sum_insert (by simp), ihs (by omega)]
                    push_cast; ring
              rw [htel_eq (m + 1) (by omega)]
              have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
              linarith only [this]
      linarith only [htel, hsum_tel b]
  · rw [ite_eq_right h1]
    have ha2 : 2 ≤ a := by omega
    have htel : ∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤
        ∑ k ∈ Finset.Icc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans ha2 (Finset.mem_Icc.1 hk).1)
      have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hk2]
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith only [hk2]
      have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp [hkm1.ne', hk0.ne']; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (mul_pos hkm1 hk0) (by nlinarith only [hk0])
    have hsum_tel : ∑ k ∈ Finset.Icc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 / ((a : ℝ) - 1) := by
      by_cases hab : b < a
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
        have : (0 : ℝ) < (a : ℝ) - 1 := by linarith only [haR]
        positivity
      · push Not at hab
        have htel_eq : ∀ r : ℕ, a ≤ r →
            ∑ k ∈ Finset.Icc a r, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / ((a : ℝ) - 1) - 1 / (r : ℝ) := by
          intro r hr
          induction r with
          | zero => omega
          | succ s ihs =>
            by_cases hsa : s < a
            · have heq : s + 1 = a := by omega
              rw [heq, Finset.Icc_self, Finset.sum_singleton]
            · have hIs : Finset.Icc a (s + 1) = insert (s + 1) (Finset.Icc a s) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIs, Finset.sum_insert (by simp), ihs (by omega)]
              push_cast; ring
        rw [htel_eq b hab]
        have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
        linarith only [this]
    exact htel.trans hsum_tel

private lemma isCompatibleGrossenChar_gChangeLevel {d1 d2 : GaussianInt} (h : d1 ∣ d2)
    {χ : GaussianChar d1} {m : ℤ} (hc : IsCompatibleGrossenChar χ m) :
    IsCompatibleGrossenChar (gChangeLevel h χ) m := by
  unfold IsCompatibleGrossenChar at hc ⊢
  have hi : IsCoprime gi d2 :=
    ⟨-gi, 0, by rw [zero_mul, add_zero]; apply Zsqrtd.ext <;> simp [gi]⟩
  rwa [gChangeLevel_eval_of_isCoprime h χ hi]

/-- **Squarefree-norm Möbius `μ(N(z))` Siegel–Walfisz for all compatible Gaussian Grössencharacters**
`(χ, m)` (including `(1, 0)`). -/
theorem gaussian_grossenM_siegel_walfisz_natMu_gnorm (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : GaussianChar d) (m : ℤ), IsCompatibleGrossenChar χ m →
          (|(m : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ z ∈ gPrimaryBall X, (ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenCharM χ m z‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  let A' : ℝ := A + 2 * B + 5
  obtain ⟨C1, hC1, hsw⟩ := gaussian_grossenM_siegel_walfisz_gMu A' B (by dsimp only [A']; linarith only [hA, hB]) hB
  have hev : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (2 * B + 4) ≤ x ^ (1 / 2 : ℝ) ∧
      Real.exp (4 * (4 : ℝ) ^ A' + 4) ≤ x ∧
      (2 : ℝ) ≤ (Real.log x) ^ (B + 2) := by
    have h1 := isLittleO_log_rpow_rpow_atTop (2 * B + 4) (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : Tendsto (fun x : ℝ => (Real.log x) ^ (B + 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith only [hB] : (0 : ℝ) < B + 2)).comp Real.tendsto_log_atTop
    filter_upwards [h1.bound (by norm_num : (0 : ℝ) < 1), eventually_gt_atTop (1 : ℝ),
      eventually_ge_atTop (Real.exp (4 * (4 : ℝ) ^ A' + 4)),
      h2.eventually_ge_atTop 2] with x hx1 hx_gt1 hx_exp hx_log
    refine ⟨?_, hx_exp, hx_log⟩
    have hlog0 : 0 < Real.log x := Real.log_pos hx_gt1
    have hx0 : 0 < x := by linarith only [hx_gt1]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at hx1
    exact hx1
  obtain ⟨X0, hX0⟩ := hev.exists_forall_of_atTop
  let N0 : ℕ := max 16 ⌈X0⌉₊
  let Csmall : ℝ := 15 * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := 2 * C1 * (4 : ℝ) ^ B + 30
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _),
    fun X hX d hd hd_le χ m hc_comp hm_le => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ gPrimaryBall X, (ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenCharM χ m z‖ ≤
        15 * (X : ℝ) := by
      calc ‖∑ z ∈ gPrimaryBall X, (ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenCharM χ m z‖
          ≤ ∑ z ∈ gPrimaryBall X, ‖(ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenCharM χ m z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _z ∈ gPrimaryBall X, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul]
            have hmu_le : ‖(ArithmeticFunction.moebius (gnorm z) : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]
              by_cases hsf : Squarefree (gnorm z)
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
            exact (mul_le_mul hmu_le (norm_gGrossenCharM_le_one hd χ m z) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        _ = ((gPrimaryBall X).card : ℝ) := by simp
        _ ≤ 15 * (X : ℝ) := card_gPrimaryBall_le X (by omega)
    have hpow_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlog_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc ‖∑ z ∈ gPrimaryBall X, (ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenCharM χ m z‖
        ≤ (15 * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          have hne := (Real.rpow_pos_of_pos hlog_pos B).ne'
          calc _ ≤ 15 * (X : ℝ) := htriv
            _ = (15 * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by field_simp [hne]
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hXpos.le) (by positivity)
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hX_ge : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 16 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hlog_sqrt, hexp_le, hlog_B2⟩ := hX0 (X : ℝ) hX_ge
    have hX16 : 16 < X := lt_of_le_of_lt (le_max_left _ _) hsmall
    have hL_ge : 4 * (4 : ℝ) ^ A' + 4 ≤ Real.log (X : ℝ) := by
      calc 4 * (4 : ℝ) ^ A' + 4 = Real.log (Real.exp (4 * (4 : ℝ) ^ A' + 4)) := (Real.log_exp _).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
    have hL_ge4 : (4 : ℝ) ≤ Real.log (X : ℝ) := by
      have : (0 : ℝ) ≤ (4 : ℝ) ^ A' := by positivity
      linarith only [hL_ge, this]
    let K : ℕ := ⌊(Real.log (X : ℝ)) ^ (B + 2)⌋₊
    have hK_ge2 : 2 ≤ K := Nat.le_floor hlog_B2
    have hK_le : (K : ℝ) ≤ (Real.log (X : ℝ)) ^ (B + 2) := Nat.floor_le (by positivity)
    have hK_ge_half : (Real.log (X : ℝ)) ^ (B + 2) / 2 ≤ (K : ℝ) := by
      have h1 : (Real.log (X : ℝ)) ^ (B + 2) - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one ((Real.log (X : ℝ)) ^ (B + 2))]
      linarith only [h1, hlog_B2]
    rw [sum_gPrimaryBall_natMu_gnorm_eq X χ m]
    have hsplit : ∑ k ∈ Finset.Icc 1 (Nat.sqrt X),
          (ArithmeticFunction.moebius k : ℂ) * (gMu (k : GaussianInt) : ℂ) * gGrossenCharM χ m (k : GaussianInt) *
            ∑ w ∈ gPrimaryBall (X / k ^ 2),
              (gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w =
        (∑ k ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun k => k ≤ K),
          (ArithmeticFunction.moebius k : ℂ) * (gMu (k : GaussianInt) : ℂ) * gGrossenCharM χ m (k : GaussianInt) *
            ∑ w ∈ gPrimaryBall (X / k ^ 2),
              (gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w) +
        (∑ k ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun k => K < k),
          (ArithmeticFunction.moebius k : ℂ) * (gMu (k : GaussianInt) : ℂ) * gGrossenCharM χ m (k : GaussianInt) *
            ∑ w ∈ gPrimaryBall (X / k ^ 2),
              (gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w) := by
      have h := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (Nat.sqrt X)) (fun k => k ≤ K)
        (fun k => (ArithmeticFunction.moebius k : ℂ) * (gMu (k : GaussianInt) : ℂ) * gGrossenCharM χ m (k : GaussianInt) *
          ∑ w ∈ gPrimaryBall (X / k ^ 2),
            (gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w)).symm
      rw [h]; congr 2; ext k; simp only [Finset.mem_filter, not_le]
    rw [hsplit]
    have hcoeff_le : ∀ k : ℕ, ‖(ArithmeticFunction.moebius k : ℂ) * (gMu (k : GaussianInt) : ℂ) *
        gGrossenCharM χ m (k : GaussianInt)‖ ≤ 1 := by
      intro k
      rw [norm_mul, norm_mul]
      have h1 : ‖(ArithmeticFunction.moebius k : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        by_cases hsf : Squarefree k
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
      have h2 : ‖(gMu (k : GaussianInt) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        unfold gMu; split_ifs <;> simp
      have h3 := norm_gGrossenCharM_le_one hd χ m (k : GaussianInt)
      have h12 : ‖(ArithmeticFunction.moebius k : ℂ)‖ * ‖(gMu (k : GaussianInt) : ℂ)‖ ≤ 1 :=
        (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul h12 h3 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    -- Small k ≤ K
    have hsmall_k : ‖∑ k ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun k => k ≤ K),
          (ArithmeticFunction.moebius k : ℂ) * (gMu (k : GaussianInt) : ℂ) * gGrossenCharM χ m (k : GaussianInt) *
            ∑ w ∈ gPrimaryBall (X / k ^ 2),
              (gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w‖ ≤
        2 * C1 * (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
      calc _ ≤ ∑ k ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun k => k ≤ K),
            ‖(ArithmeticFunction.moebius k : ℂ) * (gMu (k : GaussianInt) : ℂ) * gGrossenCharM χ m (k : GaussianInt) *
              ∑ w ∈ gPrimaryBall (X / k ^ 2),
                (gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 K, (C1 * (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B) * (1 / ((k : ℝ) ^ 2)) := by
            have hsubK : (Finset.Icc 1 (Nat.sqrt X)).filter (fun k => k ≤ K) ⊆ Finset.Icc 1 K := by
              intro k hk
              exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1, (Finset.mem_filter.1 hk).2⟩
            refine (Finset.sum_le_sum fun k hk => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsubK fun k _ _ => by positivity)
            rw [norm_mul]
            have hk_ge1 : 1 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
            have hk_leK : k ≤ K := (Finset.mem_filter.1 hk).2
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
            have hk2_le_log : ((k : ℝ) ^ 2) ≤ (Real.log (X : ℝ)) ^ (2 * B + 4) := by
              have h1 : (k : ℝ) ≤ (Real.log (X : ℝ)) ^ (B + 2) := (by exact_mod_cast hk_leK : (k : ℝ) ≤ (K : ℝ)).trans hK_le
              calc (k : ℝ) ^ 2 ≤ ((Real.log (X : ℝ)) ^ (B + 2)) ^ 2 := pow_le_pow_left₀ hk_pos.le h1 2
                _ = (Real.log (X : ℝ)) ^ (2 * B + 4) := by
                    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_pos.le]; congr 1; push_cast; ring
            have hXk2_real : Real.sqrt (X : ℝ) / 2 ≤ ((X / k ^ 2 : ℕ) : ℝ) := by
              have hdiv_ge : Real.sqrt (X : ℝ) ≤ (X : ℝ) / (k : ℝ) ^ 2 := by
                rw [le_div_iff₀ (by positivity)]
                have hsq_eq : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
                  rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hXpos.le]
                calc Real.sqrt (X : ℝ) * (k : ℝ) ^ 2
                    ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (2 * B + 4) :=
                      mul_le_mul_of_nonneg_left hk2_le_log (Real.sqrt_nonneg _)
                  _ ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
                      mul_le_mul_of_nonneg_left hlog_sqrt (Real.sqrt_nonneg _)
                  _ = (X : ℝ) := hsq_eq
              have hfl : (X : ℝ) / (k : ℝ) ^ 2 - 1 < ((X / k ^ 2 : ℕ) : ℝ) := by
                have hnat : X < (X / k ^ 2 + 1) * k ^ 2 := by
                  have hlt := Nat.lt_div_mul_add (a := X) (b := k ^ 2) (by positivity)
                  linarith only [hlt]
                have hR : (X : ℝ) < (((X / k ^ 2 : ℕ) : ℝ) + 1) * (k : ℝ) ^ 2 := by
                  have := (Nat.cast_lt (α := ℝ)).2 hnat; push_cast at this; exact this
                have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)).2 hR
                linarith only [this]
              have hsq4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
                rw [Real.le_sqrt (by norm_num) hXpos.le]
                have : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16.le
                linarith only [this]
              linarith only [hdiv_ge, hfl, hsq4]
            have hXk2_ge2 : 2 ≤ X / k ^ 2 := by
              have hsq4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
                rw [Real.le_sqrt (by norm_num) hXpos.le]
                have : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16.le
                linarith only [this]
              have : (2 : ℝ) ≤ ((X / k ^ 2 : ℕ) : ℝ) := by linarith only [hXk2_real, hsq4]
              exact_mod_cast this
            have hlog_Xk2 : Real.log (X : ℝ) / 4 ≤ Real.log ((X / k ^ 2 : ℕ) : ℝ) := by
              have h1 : Real.log (X : ℝ) / 2 - Real.log 2 ≤ Real.log ((X / k ^ 2 : ℕ) : ℝ) := by
                calc Real.log (X : ℝ) / 2 - Real.log 2
                    = Real.log (Real.sqrt (X : ℝ)) - Real.log 2 := by rw [Real.log_sqrt hXpos.le]
                  _ = Real.log (Real.sqrt (X : ℝ) / 2) := (Real.log_div (Real.sqrt_pos.2 hXpos).ne' (by norm_num)).symm
                  _ ≤ Real.log ((X / k ^ 2 : ℕ) : ℝ) := Real.log_le_log (by positivity) hXk2_real
              have hlog2_lt1 : Real.log 2 < 1 := by
                rw [Real.log_lt_iff_lt_exp (by norm_num)]
                have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
                linarith only [this]
              linarith only [h1, hlog2_lt1, hL_ge4]
            have hlog_Xk2_pos : 0 < Real.log ((X / k ^ 2 : ℕ) : ℝ) := by linarith only [hlog_Xk2, hlog_pos]
            have hdk_ne : d * (k : GaussianInt) ≠ 0 := mul_ne_zero hd (by exact_mod_cast (by omega : k ≠ 0))
            have hlogX_step : (Real.log (X : ℝ)) ^ (A + 2 * B + 4) ≤ (Real.log ((X / k ^ 2 : ℕ) : ℝ)) ^ A' := by
              have hstep1 : Real.log (X : ℝ) ≤ 4 * Real.log ((X / k ^ 2 : ℕ) : ℝ) := by linarith only [hlog_Xk2]
              have hstep2 : (4 : ℝ) ^ (A + 2 * B + 4) ≤ Real.log ((X / k ^ 2 : ℕ) : ℝ) := by
                have h4_le : (4 : ℝ) ^ (A + 2 * B + 4) ≤ (4 : ℝ) ^ A' :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [A']; linarith)
                linarith only [hL_ge, hlog_Xk2, h4_le]
              calc (Real.log (X : ℝ)) ^ (A + 2 * B + 4)
                  ≤ (4 * Real.log ((X / k ^ 2 : ℕ) : ℝ)) ^ (A + 2 * B + 4) :=
                    Real.rpow_le_rpow hlog_pos.le hstep1 (by linarith only [hA, hB])
                _ = (4 : ℝ) ^ (A + 2 * B + 4) * (Real.log ((X / k ^ 2 : ℕ) : ℝ)) ^ (A + 2 * B + 4) :=
                    Real.mul_rpow (by norm_num) hlog_Xk2_pos.le
                _ ≤ Real.log ((X / k ^ 2 : ℕ) : ℝ) * (Real.log ((X / k ^ 2 : ℕ) : ℝ)) ^ (A + 2 * B + 4) :=
                    mul_le_mul_of_nonneg_right hstep2 (by positivity)
                _ = (Real.log ((X / k ^ 2 : ℕ) : ℝ)) ^ A' := by
                    have h1 := (Real.rpow_add hlog_Xk2_pos (1 : ℝ) (A + 2 * B + 4)).symm
                    rw [Real.rpow_one] at h1
                    rw [h1]; congr 1; dsimp only [A']; ring
            have hgn_dk_le : (gnorm (d * (k : GaussianInt)) : ℝ) ≤ (Real.log ((X / k ^ 2 : ℕ) : ℝ)) ^ A' := by
              rw [gnorm_mul, gnorm_natCast, Nat.cast_mul, Nat.cast_pow]
              calc (gnorm d : ℝ) * (k : ℝ) ^ 2
                  ≤ (Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ (2 * B + 4) :=
                    mul_le_mul hd_le hk2_le_log (by positivity) (by positivity)
                _ = (Real.log (X : ℝ)) ^ (A + 2 * B + 4) := by
                    rw [← Real.rpow_add hlog_pos]; congr 1; ring
                _ ≤ (Real.log ((X / k ^ 2 : ℕ) : ℝ)) ^ A' := hlogX_step
            have hm_le' : (|(m : ℝ)| : ℝ) ≤ (Real.log ((X / k ^ 2 : ℕ) : ℝ)) ^ A' := by
              have h1 : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 2 * B + 4) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge4]) (by linarith only [hB])
              exact hm_le.trans (h1.trans hlogX_step)
            have hinner := hsw (X / k ^ 2) hXk2_ge2 (d * (k : GaussianInt)) hdk_ne hgn_dk_le
              (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m
              (isCompatibleGrossenChar_gChangeLevel _ hc_comp) hm_le'
            have hXk2_le : ((X / k ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (k : ℝ) ^ 2 := by
              rw [le_div_iff₀ (by positivity)]
              have hnat : X / k ^ 2 * k ^ 2 ≤ X := Nat.div_mul_le_self X (k ^ 2)
              have hR := (Nat.cast_le (α := ℝ)).2 hnat; push_cast at hR; exact hR
            have hpow_cmp : (Real.log (X : ℝ)) ^ B / (4 : ℝ) ^ B ≤ (Real.log ((X / k ^ 2 : ℕ) : ℝ)) ^ B := by
              rw [← Real.div_rpow hlog_pos.le (by norm_num : (0 : ℝ) ≤ 4)]
              exact Real.rpow_le_rpow (by positivity) hlog_Xk2 hB.le
            have hinner_bd : C1 * ((X / k ^ 2 : ℕ) : ℝ) / (Real.log ((X / k ^ 2 : ℕ) : ℝ)) ^ B ≤
                (C1 * (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B) * (1 / ((k : ℝ) ^ 2)) := by
              have h1 : C1 * ((X / k ^ 2 : ℕ) : ℝ) / (Real.log ((X / k ^ 2 : ℕ) : ℝ)) ^ B ≤
                  C1 * ((X : ℝ) / (k : ℝ) ^ 2) / ((Real.log (X : ℝ)) ^ B / (4 : ℝ) ^ B) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hXk2_le hC1.le)
                  (by positivity) hpow_cmp
              calc _ ≤ C1 * ((X : ℝ) / (k : ℝ) ^ 2) / ((Real.log (X : ℝ)) ^ B / (4 : ℝ) ^ B) := h1
                _ = (C1 * (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B) * (1 / ((k : ℝ) ^ 2)) := by
                    field_simp [hk_pos.ne', (Real.rpow_pos_of_pos hlog_pos B).ne',
                      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) B).ne']
            exact (mul_le_mul (hcoeff_le k) (hinner.trans hinner_bd) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = (C1 * (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (C1 * (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B) * 2 := by
            have hs := sum_inv_sq_Icc_le 1 K le_rfl
            rw [ite_eq_left rfl] at hs
            exact mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 2 * C1 * (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
    -- Tail K < k ≤ Nat.sqrt X
    have htail_k : ‖∑ k ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun k => K < k),
          (ArithmeticFunction.moebius k : ℂ) * (gMu (k : GaussianInt) : ℂ) * gGrossenCharM χ m (k : GaussianInt) *
            ∑ w ∈ gPrimaryBall (X / k ^ 2),
              (gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w‖ ≤
        30 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
      have hsub_tail : (Finset.Icc 1 (Nat.sqrt X)).filter (fun k => K < k) ⊆ Finset.Icc (K + 1) (Nat.sqrt X) := by
        intro k hk
        exact Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hk).2, (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2⟩
      calc _ ≤ ∑ k ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun k => K < k),
            ‖(ArithmeticFunction.moebius k : ℂ) * (gMu (k : GaussianInt) : ℂ) * gGrossenCharM χ m (k : GaussianInt) *
              ∑ w ∈ gPrimaryBall (X / k ^ 2),
                (gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc (K + 1) (Nat.sqrt X), (15 * (X : ℝ)) * (1 / ((k : ℝ) ^ 2)) := by
            refine (Finset.sum_le_sum fun k hk => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_tail fun k _ _ => by positivity)
            rw [norm_mul]
            have hk_ge1 : 1 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
            have hk_le_sq : k ≤ Nat.sqrt X := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
            have hXk2_ge1 : 1 ≤ X / k ^ 2 := by
              have h1 : k * k ≤ X := (Nat.le_sqrt.1 hk_le_sq)
              rw [sq]; exact Nat.div_pos h1 (by positivity)
            have hdk_ne : d * (k : GaussianInt) ≠ 0 := mul_ne_zero hd (by exact_mod_cast (by omega : k ≠ 0))
            have hinner : ‖∑ w ∈ gPrimaryBall (X / k ^ 2),
                (gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w‖ ≤
                15 * (X : ℝ) * (1 / ((k : ℝ) ^ 2)) := by
              calc _ ≤ ∑ w ∈ gPrimaryBall (X / k ^ 2),
                    ‖(gMu w : ℂ) * gGrossenCharM (gChangeLevel (dvd_mul_right d (k : GaussianInt)) χ) m w‖ :=
                  norm_sum_le _ _
                _ ≤ ∑ _w ∈ gPrimaryBall (X / k ^ 2), (1 : ℝ) := by
                    refine Finset.sum_le_sum fun w _ => ?_
                    rw [norm_mul]
                    have hmu : ‖(gMu w : ℂ)‖ ≤ 1 := by rw [Complex.norm_intCast]; unfold gMu; split_ifs <;> simp
                    exact (mul_le_mul hmu (norm_gGrossenCharM_le_one hdk_ne _ m w) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
                _ = ((gPrimaryBall (X / k ^ 2)).card : ℝ) := by simp
                _ ≤ 15 * ((X / k ^ 2 : ℕ) : ℝ) := card_gPrimaryBall_le _ hXk2_ge1
                _ ≤ 15 * ((X : ℝ) / (k : ℝ) ^ 2) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                    rw [le_div_iff₀ (by positivity)]
                    have hnat : X / k ^ 2 * k ^ 2 ≤ X := Nat.div_mul_le_self X (k ^ 2)
                    have hR := (Nat.cast_le (α := ℝ)).2 hnat; push_cast at hR; exact hR
                _ = 15 * (X : ℝ) * (1 / ((k : ℝ) ^ 2)) := by ring
            exact (mul_le_mul (hcoeff_le k) hinner (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = (15 * (X : ℝ)) * ∑ k ∈ Finset.Icc (K + 1) (Nat.sqrt X), (1 : ℝ) / ((k : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (15 * (X : ℝ)) * (1 / (K : ℝ)) := by
            have hs := sum_inv_sq_Icc_le (K + 1) (Nat.sqrt X) (by omega)
            rw [ite_eq_right (by omega)] at hs
            have heq : (((K + 1 : ℕ) : ℝ) - 1) = (K : ℝ) := by push_cast; ring
            rw [heq] at hs
            exact mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ 30 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
            have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
            have hinvK : 1 / (K : ℝ) ≤ 2 / (Real.log (X : ℝ)) ^ (B + 2) := by
              rw [div_le_div_iff₀ hK_pos (by positivity)]; linarith only [hK_ge_half]
            have hdrop : (Real.log (X : ℝ)) ^ B ≤ (Real.log (X : ℝ)) ^ (B + 2) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge4]) (by linarith)
            calc (15 * (X : ℝ)) * (1 / (K : ℝ))
                ≤ (15 * (X : ℝ)) * (2 / (Real.log (X : ℝ)) ^ (B + 2)) :=
                  mul_le_mul_of_nonneg_left hinvK (by positivity)
              _ = 30 * (X : ℝ) / (Real.log (X : ℝ)) ^ (B + 2) := by ring
              _ ≤ 30 * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
                  div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog_pos B) hdrop
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ 2 * C1 * (4 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B +
          30 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := add_le_add hsmall_k htail_k
      _ = Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by dsimp only [Cbig]; ring
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)

/-- **Squarefree-norm Möbius `μ(N(z))` Siegel–Walfisz for primary Gaussian Grössencharacters**
`χ(z) (z/|z|)^{4k}` (for ALL even `χ` and ALL `k : ℤ`, including `(1, 0)`). -/
theorem gaussian_grossen_siegel_walfisz_natMu_gnorm (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : GaussianChar d) (k : ℤ), IsEvenChar χ →
          (|(k : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ z ∈ gPrimaryBall X, (ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenChar χ k z‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C0, hC0, hsw⟩ := gaussian_grossenM_siegel_walfisz_natMu_gnorm (A + 1) B (by linarith only [hA]) hB
  let N0 : ℕ := max 3 ⌈Real.exp 4⌉₊
  let Csmall : ℝ := 15 * (Real.log (N0 : ℝ)) ^ B
  refine ⟨max C0 Csmall, lt_of_lt_of_le hC0 (le_max_left _ _), fun X hX d hd hd_le χ k he hk_le => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ gPrimaryBall X, (ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenChar χ k z‖ ≤
        15 * (X : ℝ) := by
      calc _ ≤ ∑ z ∈ gPrimaryBall X, ‖(ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenChar χ k z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _z ∈ gPrimaryBall X, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul]
            have hmu_le : ‖(ArithmeticFunction.moebius (gnorm z) : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]
              by_cases hsf : Squarefree (gnorm z)
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
            exact (mul_le_mul hmu_le (norm_gGrossenChar_le_one hd χ k z) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        _ = ((gPrimaryBall X).card : ℝ) := by simp
        _ ≤ 15 * (X : ℝ) := card_gPrimaryBall_le X (by omega)
    have hpow_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlog_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc _ ≤ (15 * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          have hne := (Real.rpow_pos_of_pos hlog_pos B).ne'
          calc _ ≤ 15 * (X : ℝ) := htriv
            _ = (15 * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by field_simp [hne]
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hXpos.le) (by positivity)
      _ ≤ max C0 Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hL4 : (4 : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp 4 ≤ (N0 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 ⌈Real.exp 4⌉₊)
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 4) (h1.trans h2.le)
    have hpow_step : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [Real.rpow_add hlog_pos, Real.rpow_one]
      have : 1 ≤ Real.log (X : ℝ) := by linarith only [hL4]
      nlinarith only [this, Real.rpow_pos_of_pos hlog_pos A]
    have h4k_le : (|((4 * k : ℤ) : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        Real.rpow_add hlog_pos, Real.rpow_one]
      calc 4 * |(k : ℝ)| ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A :=
            mul_le_mul hL4 hk_le (abs_nonneg _) (by linarith only [hL4])
        _ = (Real.log (X : ℝ)) ^ A * Real.log (X : ℝ) := mul_comm _ _
    have hmain := hsw X hX d hd (hd_le.trans hpow_step) χ (4 * k)
      ((isCompatibleGrossenChar_mul_four_iff χ k).2 he) h4k_le
    exact hmain.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity))

/-! ### Part 3: Residue-Class (`z ≡ a (mod d)`) Harmonic Corollaries on `gBallPos X` -/

private lemma sum_gBallPos_filter_gModMk_eq {d : GaussianInt} (hd : d ≠ 0)
    [Fintype (GMod d)] [Fintype (GaussianChar d)]
    {a : GaussianInt} (hacop : IsCoprime a d) (X : ℕ) (m : ℤ)
    (f : GaussianInt → ℂ) (hinv : ∀ z, f (gi * z) = f z) :
    ∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), f z * gAngCharM m z =
      (gPhi d : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m),
          (χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, f z * gGrossenCharM χ m z) := by
  have hphi_ne : (gPhi d : ℂ) ≠ 0 := by exact_mod_cast (gPhi_pos hd).ne'
  have hau : IsUnit (gModMk d a) := isUnit_gModMk_iff.2 hacop
  have hinv_u : ∀ u : GaussianInt, IsUnit u → ∀ z : GaussianInt, f (u * z) = f z := by
    intro u hu z
    have hmem : u ∈ gUnits := (mem_gUnits_iff u).2 hu
    simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rw [one_mul]
    · rw [show (-1 : GaussianInt) * z = gi * (gi * z) by rw [← mul_assoc, gi_sq], hinv, hinv]
    · exact hinv z
    · rw [show (-gi : GaussianInt) * z = gi * (gi * (gi * z)) by rw [← mul_assoc, ← mul_assoc, gi_sq]; ring,
        hinv, hinv, hinv]
  have horth : ∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), f z * gAngCharM m z =
      (gPhi d : ℂ)⁻¹ * ∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ *
        ∑ z ∈ gBallPos X, f z * gGrossenCharM χ m z := by
    rw [Finset.mul_sum]
    have hswap : ∑ χ : GaussianChar d, (gPhi d : ℂ)⁻¹ * ((χ (gModMk d a))⁻¹ *
          ∑ z ∈ gBallPos X, f z * gGrossenCharM χ m z) =
        ∑ z ∈ gBallPos X, (f z * gAngCharM m z) *
          ((gPhi d : ℂ)⁻¹ * ∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ * χ (gModMk d z)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun χ _ => ?_
      unfold gGrossenCharM gCharEval; ring
    have hinv_eq : ∀ χ : GaussianChar d, (χ (gModMk d a))⁻¹ = χ⁻¹ (gModMk d a) := by
      intro χ
      have hmul : χ (gModMk d a) * χ⁻¹ (gModMk d a) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hau]
      have hne : χ (gModMk d a) ≠ 0 := (MulChar.apply_ne_zero_iff).2 hau
      exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])
    rw [hswap, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp_rw [hinv_eq]
    rw [sum_gaussianChar_inv_mul hd hau (gModMk d z)]
    by_cases hmz : gModMk d z = gModMk d a
    · rw [ite_eq_left hmz, ite_eq_left hmz.symm, inv_mul_cancel₀ hphi_ne, mul_one]
    · rw [ite_eq_right hmz, ite_eq_right (Ne.symm hmz), mul_zero, mul_zero]
  rw [horth]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun χ _ => ?_
  by_cases hc : IsCompatibleGrossenChar χ m
  · rw [ite_eq_left hc]
    congr 1
    rw [sum_gBallPos_eq_sum_units_primary]
    have hcongr : ∀ u ∈ gUnits,
        ∑ z ∈ gPrimaryBall X, f (u * z) * gGrossenCharM χ m (u * z) =
          ∑ z ∈ gPrimaryBall X, f z * gGrossenCharM χ m z := by
      intro u hu
      have hu' := (mem_gUnits_iff u).1 hu
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hinv_u u hu' z, gGrossenCharM_unit_mul hc hu' z]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
  · rw [ite_eq_right hc, sum_gBallPos_eq_zero_of_not_compatible hc X f hinv, mul_zero]

private lemma norm_gChar_inv_eq_one {d : GaussianInt} (hd : d ≠ 0) {a : GaussianInt}
    (hacop : IsCoprime a d) (χ : GaussianChar d) :
    ‖(χ (gModMk d a))⁻¹‖ = 1 := by
  have hau : IsUnit (gModMk d a) := isUnit_gModMk_iff.2 hacop
  rw [norm_inv, norm_gChar_apply hd χ (gModMk d a), ite_eq_left hau, inv_one]

/-- **Residue-class harmonic Siegel–Walfisz for `Λ_G` on `gBallPos X`** (`z ≡ a (mod d)`). -/
theorem gaussian_grossenM_siegel_walfisz_gLambda_ap (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ a : GaussianInt, IsCoprime a d →
          ∀ m : ℤ, (|(m : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
            ‖(∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
                (gLambda (primary z) : ℂ) * gAngCharM m z) -
              (if m = 0 then (4 * (X : ℝ) / (gPhi d : ℝ) : ℂ) else 0)‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C0, hC0, hsw0⟩ := gaussian_siegel_walfisz_gLambda_ap B A hB hA
  obtain ⟨C1, hC1, hsw1⟩ := gaussian_grossenM_siegel_walfisz_gLambda A B hA hB
  refine ⟨max C0 (4 * C1), lt_of_lt_of_le hC0 (le_max_left _ _), fun X hX d hd hd_le a hacop m hm_le => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hm : m = 0
  · subst hm
    rw [ite_eq_left rfl]
    have hsum_eq : ∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
          (gLambda (primary z) : ℂ) * gAngCharM 0 z =
        ((∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [gAngCharM_zero_freq (mem_gBallPos.1 (Finset.mem_filter.1 hz).1).1, mul_one]
    have hmain_cast : (4 * (X : ℝ) / (gPhi d : ℝ) : ℂ) = (((4 * (X : ℝ) / (gPhi d : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum_eq, hmain_cast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hsw0 X hX d hd hd_le a hacop).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity))
  · rw [ite_eq_right hm, sub_zero]
    let _ : Fintype (GMod d) := fintypeGMod hd
    let _ : Fintype (GaussianChar d) := fintypeGaussianChar hd
    have hgi_u : IsUnit gi := (mem_gUnits_iff gi).1 (by simp [gUnits])
    rw [sum_gBallPos_filter_gModMk_eq hd hacop X m (fun z => (gLambda (primary z) : ℂ))
      (fun z => by rw [primary_mul_unit hgi_u]), norm_mul, norm_inv, Complex.norm_natCast]
    have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
    have hsum_le : ‖∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m),
          (χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, (gLambda (primary z) : ℂ) * gGrossenCharM χ m z)‖ ≤
        (gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by
      calc _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m),
            ‖(χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, (gLambda (primary z) : ℂ) * gGrossenCharM χ m z)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m),
            (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            have hc : IsCompatibleGrossenChar χ m := (Finset.mem_filter.1 hχ).2
            rw [norm_mul, norm_gChar_inv_eq_one hd hacop χ, one_mul, norm_mul,
              show ‖(4 : ℂ)‖ = 4 by norm_num]
            have hprim_eq : ∑ z ∈ gPrimaryBall X, (gLambda (primary z) : ℂ) * gGrossenCharM χ m z =
                ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z :=
              Finset.sum_congr rfl fun z hz => by rw [primary_eq_self (mem_gPrimaryBall.1 hz).1]
            rw [hprim_eq]
            have hbd := hsw1 X hX d hd hd_le χ m hc (Or.inr hm) hm_le
            calc 4 * ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z‖
                ≤ 4 * (C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := mul_le_mul_of_nonneg_left hbd (by norm_num)
              _ = 4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
        _ = ((Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m)).card : ℝ) *
            (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by simp
        _ ≤ (gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : (Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m)).card ≤
                Fintype.card (GaussianChar d) := Finset.card_filter_le _ _
            rw [card_gaussianChar hd] at hcard
            exact_mod_cast hcard
    calc (gPhi d : ℝ)⁻¹ * _
        ≤ (gPhi d : ℝ)⁻¹ * ((gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by field_simp [hphi_pos.ne']
      _ ≤ max C0 (4 * C1) * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)

/-- **Residue-class harmonic Siegel–Walfisz for `μ_G` on `gBallPos X`** (`z ≡ a (mod d)`, all `m : ℤ`). -/
theorem gaussian_grossenM_siegel_walfisz_gMu_ap (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ a : GaussianInt, IsCoprime a d →
          ∀ m : ℤ, (|(m : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
            ‖∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
                (gMu (primary z) : ℂ) * gAngCharM m z‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hsw1⟩ := gaussian_grossenM_siegel_walfisz_gMu A B hA hB
  refine ⟨4 * C1, by positivity, fun X hX d hd hd_le a hacop m hm_le => ?_⟩
  let _ : Fintype (GMod d) := fintypeGMod hd
  let _ : Fintype (GaussianChar d) := fintypeGaussianChar hd
  have hgi_u : IsUnit gi := (mem_gUnits_iff gi).1 (by simp [gUnits])
  have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [sum_gBallPos_filter_gModMk_eq hd hacop X m (fun z => (gMu (primary z) : ℂ))
    (fun z => by rw [primary_mul_unit hgi_u]), norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_le : ‖∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m),
        (χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, (gMu (primary z) : ℂ) * gGrossenCharM χ m z)‖ ≤
      (gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by
    calc _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m),
          ‖(χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, (gMu (primary z) : ℂ) * gGrossenCharM χ m z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m),
          (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hc : IsCompatibleGrossenChar χ m := (Finset.mem_filter.1 hχ).2
          rw [norm_mul, norm_gChar_inv_eq_one hd hacop χ, one_mul, norm_mul,
            show ‖(4 : ℂ)‖ = 4 by norm_num]
          have hprim_eq : ∑ z ∈ gPrimaryBall X, (gMu (primary z) : ℂ) * gGrossenCharM χ m z =
              ∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gGrossenCharM χ m z :=
            Finset.sum_congr rfl fun z hz => by rw [primary_eq_self (mem_gPrimaryBall.1 hz).1]
          rw [hprim_eq]
          have hbd := hsw1 X hX d hd hd_le χ m hc hm_le
          calc 4 * ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gGrossenCharM χ m z‖
              ≤ 4 * (C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := mul_le_mul_of_nonneg_left hbd (by norm_num)
            _ = 4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
      _ = ((Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m)).card : ℝ) *
          (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by simp
      _ ≤ (gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m)).card ≤
              Fintype.card (GaussianChar d) := Finset.card_filter_le _ _
          rw [card_gaussianChar hd] at hcard
          exact_mod_cast hcard
  calc (gPhi d : ℝ)⁻¹ * _
      ≤ (gPhi d : ℝ)⁻¹ * ((gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by field_simp [hphi_pos.ne']

/-- **Residue-class harmonic Siegel–Walfisz for `μ(N(z))` on `gBallPos X`** (`z ≡ a (mod d)`, all `m : ℤ`). -/
theorem gaussian_grossenM_siegel_walfisz_natMu_gnorm_ap (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ a : GaussianInt, IsCoprime a d →
          ∀ m : ℤ, (|(m : ℝ)| : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
            ‖∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
                (ArithmeticFunction.moebius (gnorm z) : ℂ) * gAngCharM m z‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hsw1⟩ := gaussian_grossenM_siegel_walfisz_natMu_gnorm A B hA hB
  refine ⟨4 * C1, by positivity, fun X hX d hd hd_le a hacop m hm_le => ?_⟩
  let _ : Fintype (GMod d) := fintypeGMod hd
  let _ : Fintype (GaussianChar d) := fintypeGaussianChar hd
  have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [sum_gBallPos_filter_gModMk_eq hd hacop X m (fun z => (ArithmeticFunction.moebius (gnorm z) : ℂ))
    (fun z => by rw [gnorm_mul, gnorm_gi, one_mul]), norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_le : ‖∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m),
        (χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X,
          (ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenCharM χ m z)‖ ≤
      (gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by
    calc _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m),
          ‖(χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X,
            (ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenCharM χ m z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m),
          (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hc : IsCompatibleGrossenChar χ m := (Finset.mem_filter.1 hχ).2
          rw [norm_mul, norm_gChar_inv_eq_one hd hacop χ, one_mul, norm_mul,
            show ‖(4 : ℂ)‖ = 4 by norm_num]
          have hbd := hsw1 X hX d hd hd_le χ m hc hm_le
          calc 4 * ‖∑ z ∈ gPrimaryBall X, (ArithmeticFunction.moebius (gnorm z) : ℂ) * gGrossenCharM χ m z‖
              ≤ 4 * (C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := mul_le_mul_of_nonneg_left hbd (by norm_num)
            _ = 4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
      _ = ((Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m)).card : ℝ) *
          (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by simp
      _ ≤ (gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.univ.filter (fun χ : GaussianChar d => IsCompatibleGrossenChar χ m)).card ≤
              Fintype.card (GaussianChar d) := Finset.card_filter_le _ _
          rw [card_gaussianChar hd] at hcard
          exact_mod_cast hcard
  calc (gPhi d : ℝ)⁻¹ * _
      ≤ (gPhi d : ℝ)⁻¹ * ((gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by field_simp [hphi_pos.ne']

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
