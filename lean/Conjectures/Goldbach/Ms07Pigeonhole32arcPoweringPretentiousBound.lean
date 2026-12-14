import Mathlib

theorem Conjectures.Goldbach.Ms07Pigeonhole32arcPoweringPretentiousBound : (letI := Classical.propDecidable;
(∀ alpha : ℝ,
  ∃ a : ℕ, 1 ≤ a ∧ a ≤ 32 ∧
    |(a : ℝ) * alpha - ((⌊(a : ℝ) * alpha + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)| ≤ 1 / 32) ∧
(∀ (z w : ℂ) (a : ℕ), ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖z ^ a - w ^ a‖ ≤ (a : ℝ) * ‖z - w‖) ∧
(∀ (P : Finset ℕ) (z : ℕ → ℂ) (alpha : ℝ) (a : ℕ),
  (∀ p ∈ P, 1 ≤ p) →
  (∀ p ∈ P, z p = 0 ∨ ‖z p‖ = 1) →
  1 ≤ a →
  let e_alpha : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (alpha : ℂ))
  let D_cand : ℝ := P.sum (fun p => (1 - (e_alpha * star (z p)).re) / (p : ℝ))
  P.sum (fun p => (1 - ((z p) ^ a).re) / (p : ℝ)) ≤
    2 * ((a : ℝ) ^ 2) * D_cand +
      2 * (1 - Real.cos (2 * Real.pi * (a : ℝ) * alpha)) * (P.sum (fun p => 1 / (p : ℝ))))) := by
  have hpow : ∀ (z w : ℂ) (a : ℕ), ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖z ^ a - w ^ a‖ ≤ (a : ℝ) * ‖z - w‖ := by
    intro z w a hz hw
    induction a with
    | zero => simp
    | succ n ih =>
      have e1 : z ^ (n + 1) - w ^ (n + 1) = z * (z ^ n - w ^ n) + (z - w) * w ^ n := by ring
      rw [e1]
      have hwn : ‖w ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw
      calc ‖z * (z ^ n - w ^ n) + (z - w) * w ^ n‖
          ≤ ‖z * (z ^ n - w ^ n)‖ + ‖(z - w) * w ^ n‖ := norm_add_le _ _
        _ = ‖z‖ * ‖z ^ n - w ^ n‖ + ‖z - w‖ * ‖w ^ n‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1 * ((n : ℝ) * ‖z - w‖) + ‖z - w‖ * 1 := by
            gcongr
        _ = ((n + 1 : ℕ) : ℝ) * ‖z - w‖ := by push_cast; ring
  have hsq : ∀ v : ℂ, ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    intro v
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hunit : ∀ v : ℂ, ‖v‖ = 1 → ‖v - 1‖ ^ 2 = 2 - 2 * v.re := by
    intro v hv
    have h1 := hsq v
    rw [hv] at h1
    rw [hsq (v - 1)]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith
  refine ⟨?_, hpow, ?_⟩
  · intro alpha
    obtain ⟨k, hk0, hk1, hk⟩ := Real.exists_nat_abs_mul_sub_round_le alpha (n := 32) (by norm_num)
    refine ⟨k, hk0, hk1, ?_⟩
    rw [← round_eq]
    calc _ ≤ 1 / ((32 : ℕ) + 1 : ℝ) := hk
      _ ≤ 1 / 32 := by norm_num
  · intro P z alpha a hP hz ha
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hp' : (0 : ℝ) < (p : ℝ) := by
      have := hP p hp
      exact_mod_cast this
    have hcos : Real.cos (2 * Real.pi * (a : ℝ) * alpha) ≤ 1 := Real.cos_le_one _
    have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    suffices key : 1 - (z p ^ a).re ≤ 2 * (a : ℝ) ^ 2 *
        (1 - (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (alpha : ℂ)) * star (z p)).re) +
        2 * (1 - Real.cos (2 * Real.pi * (a : ℝ) * alpha)) by
      calc (1 - (z p ^ a).re) / (p : ℝ)
          ≤ (2 * (a : ℝ) ^ 2 *
            (1 - (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (alpha : ℂ)) * star (z p)).re) +
            2 * (1 - Real.cos (2 * Real.pi * (a : ℝ) * alpha))) / (p : ℝ) :=
            div_le_div_of_nonneg_right key hp'.le
        _ = _ := by ring
    rcases hz p hp with h0 | h1
    · rw [h0]
      have ha0 : a ≠ 0 := by omega
      simp only [zero_pow ha0, Complex.zero_re, star_zero, mul_zero]
      nlinarith
    · set u := z p with hu
      set e := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (alpha : ℂ)) with he
      have hexp : e = Complex.exp (((2 * Real.pi * alpha : ℝ) : ℂ) * Complex.I) := by
        rw [he]; congr 1; push_cast; ring
      have hea : e ^ a = Complex.exp (((2 * Real.pi * (a : ℝ) * alpha : ℝ) : ℂ) * Complex.I) := by
        rw [hexp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hen : ‖e‖ = 1 := by rw [hexp]; exact Complex.norm_exp_ofReal_mul_I _
      have hean : ‖e ^ a‖ = 1 := by rw [norm_pow, hen, one_pow]
      have hear : (e ^ a).re = Real.cos (2 * Real.pi * (a : ℝ) * alpha) := by
        rw [hea]; exact Complex.exp_ofReal_mul_I_re _
      have hua : ‖u ^ a‖ = 1 := by rw [norm_pow, h1, one_pow]
      have A1 := hunit (u ^ a) hua
      have A2 := hunit (e ^ a) hean
      rw [hear] at A2
      have A3 : ‖u - e‖ ^ 2 = 2 - 2 * (e * star u).re := by
        have q1 := hsq u
        have q2 := hsq e
        rw [h1] at q1
        rw [hen] at q2
        rw [hsq (u - e)]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        nlinarith
      have B1 : ‖u ^ a - e ^ a‖ ≤ (a : ℝ) * ‖u - e‖ := hpow u e a h1.le hen.le
      have B2 : ‖u ^ a - 1‖ ≤ ‖u ^ a - e ^ a‖ + ‖e ^ a - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have B3 : ‖u ^ a - 1‖ ≤ (a : ℝ) * ‖u - e‖ + ‖e ^ a - 1‖ := by linarith
      have B4 : ‖u ^ a - 1‖ ^ 2 ≤ ((a : ℝ) * ‖u - e‖ + ‖e ^ a - 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) B3 2
      have B5 : ((a : ℝ) * ‖u - e‖ + ‖e ^ a - 1‖) ^ 2 ≤
          2 * ((a : ℝ) ^ 2 * ‖u - e‖ ^ 2) + 2 * ‖e ^ a - 1‖ ^ 2 := by
        nlinarith [sq_nonneg ((a : ℝ) * ‖u - e‖ - ‖e ^ a - 1‖)]
      rw [A1, A2, A3] at *
      nlinarith
