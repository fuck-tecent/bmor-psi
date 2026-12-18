import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Carry

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

lemma linearized_mul_shift_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {lam M₁ M N₁ N r : ℕ}
    (hN : 1 ≤ N) (hNQ : N ≤ q ^ lam) (hr : 1 ≤ r)
    {δ₁ C₂ η₂ D : ℝ} (hC₂ : 0 ≤ C₂) (hη₂ : 0 < η₂) (hD : 0 < D)
    (hL1 : ∑ h ∈ range (q ^ lam), ‖fHat q α lam (h : ℤ)‖ ≤
      (q : ℝ) * ((q ^ lam : ℕ) : ℝ) ^ ((1 - δ₁) / 2))
    (hBoost : CosetBound q α lam η₂)
    (hL2 : ∀ (w h₀ : ℕ), w ∣ q ^ lam → 1 ≤ w →
      ∑ x ∈ (range (q ^ lam)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α lam (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂)) :
    let Q := q ^ lam
    let K_Q := M / Q + 1
    ∑ m ∈ Finset.Ico M₁ (M₁ + M),
      ‖∑ n ∈ Finset.Ico N₁ (N₁ + N),
        fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ≤
      (K_Q : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) +
      (K_Q : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
      (K_Q : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
        (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q : ℝ) / (r : ℝ)) ^ (-η₂)) := by
  intro Q K_Q
  set I_M := Finset.Ico M₁ (M₁ + M)
  set I_N := Finset.Ico N₁ (N₁ + N)
  have hQpos : 0 < Q := pow_pos (by omega) lam
  have hQ1 : 1 ≤ Q := hQpos
  have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)

  have hexpand : ∀ m ∈ I_M,
      ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ≤
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
            (n' : ℝ) / (Q : ℝ))‖ := by
    intro m _
    have heq : ∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n)) =
        ∑ h ∈ range Q, ∑ k ∈ range Q,
          fHat q α lam (h : ℤ) * star (fHat q α lam (k : ℤ)) *
            ∑ n ∈ I_N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
              (n : ℝ) / (Q : ℝ)) := by
      have hpt : ∀ n ∈ I_N,
          fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n)) =
          ∑ h ∈ range Q, ∑ k ∈ range Q,
            fHat q α lam (h : ℤ) * star (fHat q α lam (k : ℤ)) *
              eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                (n : ℝ) / (Q : ℝ)) := by
        intro n _
        rw [fTrunc_eq_sum_fHat hq α lam ((m + r) * n), fTrunc_eq_sum_fHat hq α lam (m * n),
          star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_mul, star_eAdd]
        have he : eAdd ((h : ℝ) * (((m + r) * n : ℕ) : ℝ) / ((q : ℝ) ^ lam)) *
            eAdd (-((k : ℝ) * ((m * n : ℕ) : ℝ) / ((q : ℝ) ^ lam))) =
            eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
              (n : ℝ) / (Q : ℝ)) := by
          rw [← eAdd_add]; refine congrArg eAdd ?_
          have hQR : (Q : ℝ) = (q : ℝ) ^ lam := by simp only [Q, Nat.cast_pow]
          rw [hQR]; push_cast; ring
        rw [← he]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [heq]
    calc _ ≤ ∑ h ∈ range Q, ‖∑ k ∈ range Q, fHat q α lam (h : ℤ) * star (fHat q α lam (k : ℤ)) *
              ∑ n ∈ I_N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                (n : ℝ) / (Q : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ range Q, ∑ k ∈ range Q,
            ‖fHat q α lam (h : ℤ) * star (fHat q α lam (k : ℤ)) *
              ∑ n ∈ I_N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                (n : ℝ) / (Q : ℝ))‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = _ := by
            refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_mul, norm_star]
            refine congrArg (fun x => ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * x) ?_
            set C : ℝ := ((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ)
            have hsh : ∑ n ∈ I_N, eAdd (C * (n : ℝ) / (Q : ℝ)) =
                eAdd (C * (N₁ : ℝ) / (Q : ℝ)) * ∑ n' ∈ range N, eAdd (C * (n' : ℝ) / (Q : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun n _ => n - N₁) ?_ ?_ ?_ ?_
              · intro n hn; simp only [I_N, Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
              · intro a ha b hb hab; simp only [I_N, Finset.mem_Ico] at ha hb; omega
              · intro n' hn'; simp only [Finset.mem_range] at hn'
                exact ⟨N₁ + n', Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn; simp only [I_N, Finset.mem_Ico] at hn
                rw [← eAdd_add]; refine congrArg eAdd ?_
                have hneq : n = N₁ + (n - N₁) := by omega
                conv_lhs => rw [hneq]
                push_cast; ring
            rw [hsh, norm_mul, norm_eAdd, one_mul]

  have hsum_m :
      ∑ m ∈ I_M, ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ≤
      (K_Q : ℝ) * ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
            mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ)) +
            (Q : ℝ) * (3 + Real.log (Q : ℝ))) := by
    have h1 := Finset.sum_le_sum hexpand
    rw [Finset.sum_comm] at h1
    have h2 : ∑ h ∈ range Q, ∑ m ∈ I_M, ∑ k ∈ range Q,
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
            ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
              (n' : ℝ) / (Q : ℝ))‖ =
        ∑ h ∈ range Q, ∑ k ∈ range Q,
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
            ∑ m ∈ I_M, ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
              (n' : ℝ) / (Q : ℝ))‖ := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [h2] at h1
    refine le_trans h1 ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hper : ∀ m,
        ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * ((m + Q : ℕ) : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
          (n' : ℝ) / (Q : ℝ))‖ =
        ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
          (n' : ℝ) / (Q : ℝ))‖ := by
      intro m
      refine congrArg norm (Finset.sum_congr rfl fun n' _ => ?_)
      have harg : (((((h : ℤ) - (k : ℤ)) * ((m + Q : ℕ) : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
            (n' : ℝ) / (Q : ℝ)) =
          (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) * (n' : ℝ) / (Q : ℝ)) +
            ((((h : ℤ) - (k : ℤ)) * (n' : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hQne]; ring
      rw [harg, eAdd_add_int]
    have hm_le := sum_Ico_periodic_le (M₁ := M₁) (M := M) hQpos
      (fun m => ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
        (n' : ℝ) / (Q : ℝ))‖) (fun _ => norm_nonneg _) hper
    have hlin := linear_coset_sum_bound hQ1 hN ((h : ℤ) - (k : ℤ)) ((h : ℤ) * (r : ℤ))
    have hcomb : ∑ m ∈ I_M, ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
          (n' : ℝ) / (Q : ℝ))‖ ≤
        (K_Q : ℝ) * ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
          mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ)) +
          (Q : ℝ) * (3 + Real.log (Q : ℝ))) :=
      le_trans hm_le (mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg K_Q))
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg (norm_nonneg (fHat q α lam (h : ℤ))) (norm_nonneg (fHat q α lam (k : ℤ))))
    linarith

  have hL1_sq : (∑ h ∈ range Q, ‖fHat q α lam (h : ℤ)‖) ^ 2 ≤ (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) := by
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hL1 2
    have hrhs : ((q : ℝ) * (Q : ℝ) ^ ((1 - δ₁) / 2)) ^ 2 = (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) := by
      rw [mul_pow, ← Real.rpow_natCast ((Q : ℝ) ^ ((1 - δ₁) / 2)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg Q)]
      congr 2; push_cast; ring
    rwa [hrhs] at hsq
  have herr_sum :
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * ((Q : ℝ) * (3 + Real.log (Q : ℝ))) ≤
      (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) := by
    have hfac : ∑ h ∈ range Q, ∑ k ∈ range Q,
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * ((Q : ℝ) * (3 + Real.log (Q : ℝ))) =
        ((Q : ℝ) * (3 + Real.log (Q : ℝ))) * (∑ h ∈ range Q, ‖fHat q α lam (h : ℤ)‖) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hfac]
    have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
    have h1 := mul_le_mul_of_nonneg_left hL1_sq (by positivity : (0 : ℝ) ≤ (Q : ℝ) * (3 + Real.log (Q : ℝ)))
    linarith
  have hmain_split :
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
            mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ))) ≤
      D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
      ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
        (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q : ℝ) / (r : ℝ)) ^ (-η₂)) := by
    have hpt_le : ∀ h ∈ range Q, ∀ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
            mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ))) ≤
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (D * (N : ℝ)) +
        ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
          if k % d = h % d then
            ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
              mainCosetTerm Q N d ((h : ℤ) * (r : ℤ))
          else 0 := by
      intro h _ k _
      set d₀ := Int.gcd ((h : ℤ) - (k : ℤ)) Q
      have hterm_nn : ∀ d : ℕ, 0 ≤ if k % d = h % d then
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
            mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) else 0 := by
        intro d; split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg d))
            (mainCosetTerm_nonneg Q N d _)
        · exact le_refl 0
      by_cases hdle : (d₀ : ℝ) ≤ D
      · have h1 : (d₀ : ℝ) * mainCosetTerm Q N d₀ ((h : ℤ) * (r : ℤ)) ≤ D * (N : ℝ) :=
          mul_le_mul hdle (mainCosetTerm_le_M Q N d₀ _) (mainCosetTerm_nonneg Q N d₀ _) (le_of_lt hD)
        have h2 := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (norm_nonneg (fHat q α lam (h : ℤ))) (norm_nonneg (fHat q α lam (k : ℤ))))
        have h3 : 0 ≤ ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
            if k % d = h % d then
              ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) else 0 :=
          Finset.sum_nonneg fun d _ => hterm_nn d
        linarith
      · push_neg at hdle
        have hd0_dvd_Q : d₀ ∣ Q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right ((h : ℤ) - (k : ℤ)) Q)
        have hd0_mem : d₀ ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)) :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd0_dvd_Q, Nat.ne_of_gt hQpos⟩, hdle⟩
        have hmod_eq : k % d₀ = h % d₀ := by
          have hdvd : (d₀ : ℤ) ∣ ((h : ℤ) - (k : ℤ)) := Int.gcd_dvd_left ((h : ℤ) - (k : ℤ)) Q
          have hmodZ : (k : ℤ) % (d₀ : ℤ) = (h : ℤ) % (d₀ : ℤ) := Int.modEq_iff_dvd.mpr hdvd
          have hmodN : ((k % d₀ : ℕ) : ℤ) = ((h % d₀ : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hmodZ
          exact Nat.cast_inj.mp hmodN
        have hsingle := Finset.single_le_sum (fun d _ => hterm_nn d) hd0_mem
        simp only [hmod_eq, ite_true] at hsingle
        have hnn_small : 0 ≤ ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (D * (N : ℝ)) := by positivity
        linarith
    have hsum_pt := Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun k hk => hpt_le h hh k hk
    simp_rw [Finset.sum_add_distrib] at hsum_pt

    have hsmall : ∑ h ∈ range Q, ∑ k ∈ range Q,
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (D * (N : ℝ)) ≤
        D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) := by
      have hfac : ∑ h ∈ range Q, ∑ k ∈ range Q,
            ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (D * (N : ℝ)) =
          (D * (N : ℝ)) * (∑ h ∈ range Q, ‖fHat q α lam (h : ℤ)‖) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hfac]
      have h1 := mul_le_mul_of_nonneg_left hL1_sq (by positivity : (0 : ℝ) ≤ D * (N : ℝ))
      linarith

    have hlarge : ∑ h ∈ range Q, ∑ k ∈ range Q,
          ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
            (if k % d = h % d then
              ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) else 0) ≤
        ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
          (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q : ℝ) / (r : ℝ)) ^ (-η₂)) := by
      have hswap :
          ∑ h ∈ range Q, ∑ k ∈ range Q,
            ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
              (if k % d = h % d then
                ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                  mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) else 0) =
          ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
            ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
              ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) := by
        have h1 : ∀ h ∈ range Q,
            ∑ k ∈ range Q, ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
              (if k % d = h % d then
                ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                  mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) else 0) =
            ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
              ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
                ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                  mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) := by
          intro h _
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      rw [hswap]
      have hterm_bd : ∀ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
          ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
            ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
              mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) ≤
          10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q : ℝ) / (r : ℝ)) ^ (-η₂) := by
        intro d hd_mem
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd_mem
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_mem.1.1 hQpos
        have hcd := coset_double_sum_mul_bound hq α hN hNQ hr hd1 hd_mem.1.1 hC₂ hη₂ hBoost hL2
        exact hcd
      have hcard_le : ((Q.divisors.filter (fun d : ℕ => D < (d : ℝ))).card : ℝ) ≤ ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) := by
        have h1 : (Q.divisors.filter (fun d : ℕ => D < (d : ℝ))).card ≤ (lam * q + 1) ^ (q + 1) :=
          le_trans (Finset.card_filter_le _ _) (divisors_pow_card_le hq lam)
        exact_mod_cast h1
      have hB_nn : 0 ≤ 10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q : ℝ) / (r : ℝ)) ^ (-η₂) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
      calc _ ≤ ∑ _d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
                (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q : ℝ) / (r : ℝ)) ^ (-η₂)) :=
              Finset.sum_le_sum hterm_bd
        _ = ((Q.divisors.filter (fun d : ℕ => D < (d : ℝ))).card : ℝ) *
              (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q : ℝ) / (r : ℝ)) ^ (-η₂)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard_le hB_nn
    linarith

  have hdist :
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
            mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ)) +
            (Q : ℝ) * (3 + Real.log (Q : ℝ))) =
      (∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
            mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ)))) +
      (∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * ((Q : ℝ) * (3 + Real.log (Q : ℝ)))) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hdist] at hsum_m
  have htot := add_le_add hmain_split herr_sum
  have hmul := mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg K_Q)
  linarith

end
end UniformTM
