import Mathlib

open Complex Real MeasureTheory Metric BigOperators

namespace ErdosBinomialJensen

private lemma exp_bound_133_340 : (25 : ℝ) / 17 ≤ Real.exp (133 / 340) := by
  have h := Real.sum_le_exp_of_nonneg (x := (133 / 340 : ℝ)) (by norm_num) 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_bound_207_680 : Real.exp (207 / 680) ≤ 34 / 25 := by
  have h := Real.exp_bound (x := (207 / 680 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  rw [abs_le] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma neg_log_cos_half_le {t : ℝ} (ht : |t| ≤ 6 / 25) :
    -Real.log (Real.cos (t / 2)) ≤ (13 / 100 : ℝ) * t ^ 2 := by
  have ht2 : t ^ 2 ≤ (6 / 25 : ℝ) ^ 2 := by
    nlinarith [abs_le.mp ht]
  have hcos_ge : 1 - (t / 2) ^ 2 / 2 ≤ Real.cos (t / 2) := Real.one_sub_sq_div_two_le_cos
  have hcos_pos : 0 < Real.cos (t / 2) := by nlinarith
  have hexp_le : Real.exp (-(13 / 100 : ℝ) * t ^ 2) ≤ Real.cos (t / 2) := by
    have h1 : 1 + (13 / 100 : ℝ) * t ^ 2 ≤ Real.exp ((13 / 100 : ℝ) * t ^ 2) := by
      linarith [Real.add_one_le_exp ((13 / 100 : ℝ) * t ^ 2)]
    have hpos1 : 0 < 1 + (13 / 100 : ℝ) * t ^ 2 := by nlinarith
    have hinv : Real.exp (-(13 / 100 : ℝ) * t ^ 2) ≤ (1 + (13 / 100 : ℝ) * t ^ 2)⁻¹ := by
      rw [show -(13 / 100 : ℝ) * t ^ 2 = -((13 / 100 : ℝ) * t ^ 2) by ring, Real.exp_neg]
      exact inv_anti₀ hpos1 h1
    have hrat : (1 + (13 / 100 : ℝ) * t ^ 2)⁻¹ ≤ 1 - (t / 2) ^ 2 / 2 := by
      rw [inv_le_comm₀ hpos1 (by nlinarith)]
      rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
      nlinarith
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  linarith

private lemma norm_one_add_z_sub_one_le (t : ℝ) :
    ‖(1 : ℂ) + Complex.exp ((t : ℂ) * Complex.I) / 100‖ - 1 ≤
      ((1 / 50 : ℝ) * Real.cos t + 1 / 10000) / 2 -
        (123 / 1000 : ℝ) * ((1 / 50 : ℝ) * Real.cos t + 1 / 10000) ^ 2 := by
  set x : ℝ := (1 / 50 : ℝ) * Real.cos t + 1 / 10000 with hx
  have hcos_bd : -1 ≤ Real.cos t ∧ Real.cos t ≤ 1 := ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  have hx_lo : -(21 / 1000 : ℝ) ≤ x := by rw [hx]; linarith [hcos_bd.1]
  have hx_hi : x ≤ 21 / 1000 := by rw [hx]; linarith [hcos_bd.2]
  have hnorm_sq : ‖(1 : ℂ) + Complex.exp ((t : ℂ) * Complex.I) / 100‖ ^ 2 = 1 + x := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.exp_ofReal_mul_I_re,
      Complex.add_im, Complex.one_im, Complex.div_ofNat_im, Complex.exp_ofReal_mul_I_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq t
    rw [hx]
    nlinarith
  have hrhs_nn : 0 ≤ 1 + x / 2 - (123 / 1000 : ℝ) * x ^ 2 := by nlinarith
  have hsq : 1 + x ≤ (1 + x / 2 - (123 / 1000 : ℝ) * x ^ 2) ^ 2 := by
    have hdiff :
        (1 + x / 2 - (123 / 1000 : ℝ) * x ^ 2) ^ 2 - (1 + x) =
          x ^ 2 * (4 / 1000 - (123 / 1000 : ℝ) * x + (123 / 1000 : ℝ) ^ 2 * x ^ 2) := by ring
    have hfac : 0 ≤ 4 / 1000 - (123 / 1000 : ℝ) * x + (123 / 1000 : ℝ) ^ 2 * x ^ 2 := by nlinarith
    have hmul : 0 ≤ x ^ 2 * (4 / 1000 - (123 / 1000 : ℝ) * x + (123 / 1000 : ℝ) ^ 2 * x ^ 2) :=
      mul_nonneg (sq_nonneg x) hfac
    linarith
  have hle : ‖(1 : ℂ) + Complex.exp ((t : ℂ) * Complex.I) / 100‖ ≤
      1 + x / 2 - (123 / 1000 : ℝ) * x ^ 2 := by
    have h1 : ‖(1 : ℂ) + Complex.exp ((t : ℂ) * Complex.I) / 100‖ ^ 2 ≤
        (1 + x / 2 - (123 / 1000 : ℝ) * x ^ 2) ^ 2 := by linarith
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.exp ((t : ℂ) * Complex.I) / 100)]
  linarith

private lemma norm_one_add_exp_div_two (t : ℝ) :
    ‖((1 : ℂ) + Complex.exp ((t : ℂ) * Complex.I)) / 2‖ = |Real.cos (t / 2)| := by
  have hsq : ‖((1 : ℂ) + Complex.exp ((t : ℂ) * Complex.I)) / 2‖ ^ 2 = (Real.cos (t / 2)) ^ 2 := by
    rw [norm_div, Complex.norm_ofNat, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq t
    have hcos2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (t / 2)
      rw [show (2 : ℝ) * (t / 2) = t by ring] at h
      exact h
    nlinarith
  have h1 : ‖((1 : ℂ) + Complex.exp ((t : ℂ) * Complex.I)) / 2‖ ^ 2 = |Real.cos (t / 2)| ^ 2 := by
    rw [sq_abs, hsq]
  nlinarith [norm_nonneg (((1 : ℂ) + Complex.exp ((t : ℂ) * Complex.I)) / 2), abs_nonneg (Real.cos (t / 2))]

private lemma integral_finset_sum_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b := by
      have heq : (fun t => ∑ j ∈ s, f j t) = ∑ j ∈ s, f j := by ext t; simp
      rw [heq]
      exact IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma parseval_poly (K : ℕ) (c : ℕ → ℝ) :
    (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
        ‖∑ k ∈ Finset.range K, (c k : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ k‖ ^ 2 =
      ∑ k ∈ Finset.range K, (c k) ^ 2 := by
  have hexp : ∀ t : ℝ,
      ‖∑ k ∈ Finset.range K, (c k : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ k‖ ^ 2 =
        ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          c k * c l * Real.cos (((k : ℝ) - (l : ℝ)) * t) := by
    intro t
    have hns :
        ((‖∑ k ∈ Finset.range K, (c k : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ k‖ ^ 2 : ℝ) : ℂ) =
          (∑ k ∈ Finset.range K, (c k : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ k) *
            starRingEnd ℂ (∑ l ∈ Finset.range K, (c l : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ l) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re hns
    simp only [Complex.ofReal_re] at hre
    rw [hre, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_mul, Complex.conj_ofReal, map_pow]
    have hconj_e : starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) =
        Complex.exp (-((t : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj]
      simp
    rw [hconj_e, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hprod :
        ((c k : ℂ) * Complex.exp ((k : ℂ) * ((t : ℂ) * Complex.I))) *
            ((c l : ℂ) * Complex.exp ((l : ℂ) * -((t : ℂ) * Complex.I))) =
          ((c k * c l : ℝ) : ℂ) * Complex.exp ((((k : ℝ) - (l : ℝ)) * t : ℝ) * Complex.I) := by
      have hex :
          Complex.exp ((k : ℂ) * ((t : ℂ) * Complex.I)) *
              Complex.exp ((l : ℂ) * -((t : ℂ) * Complex.I)) =
            Complex.exp ((((k : ℝ) - (l : ℝ)) * t : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [← hex]
      push_cast
      ring
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hexp]
  have hint_kl : ∀ k l : ℕ, IntervalIntegrable
      (fun t : ℝ => c k * c l * Real.cos (((k : ℝ) - (l : ℝ)) * t)) volume (-Real.pi) Real.pi := by
    intro k l
    exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [integral_finset_sum_Icc (Finset.range K)
    (fun k t => ∑ l ∈ Finset.range K, c k * c l * Real.cos (((k : ℝ) - (l : ℝ)) * t))
    (-Real.pi) Real.pi (fun k _ => by
      have heq : (fun t => ∑ l ∈ Finset.range K, c k * c l * Real.cos (((k : ℝ) - (l : ℝ)) * t)) =
          ∑ l ∈ Finset.range K, (fun t => c k * c l * Real.cos (((k : ℝ) - (l : ℝ)) * t)) := by
        ext t; simp
      rw [heq]
      exact IntervalIntegrable.sum (Finset.range K) (fun l _ => hint_kl k l))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [integral_finset_sum_Icc (Finset.range K)
    (fun l t => c k * c l * Real.cos (((k : ℝ) - (l : ℝ)) * t))
    (-Real.pi) Real.pi (fun l _ => hint_kl k l), Finset.mul_sum]
  rw [Finset.sum_eq_single k]
  · simp only [sub_self, zero_mul, Real.cos_zero, mul_one, intervalIntegral.integral_const,
      smul_eq_mul]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]
    ring
  · intro l _ hlk
    rw [intervalIntegral.integral_const_mul]
    have hne : (k : ℝ) - (l : ℝ) ≠ 0 := by
      intro h
      apply hlk
      have : (k : ℝ) = (l : ℝ) := sub_eq_zero.mp h
      exact_mod_cast this.symm
    have hcos_int : ∫ t in (-Real.pi)..Real.pi, Real.cos (((k : ℝ) - (l : ℝ)) * t) = 0 := by
      have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun x : ℝ => Real.sin (((k : ℝ) - (l : ℝ)) * x) / ((k : ℝ) - (l : ℝ)))
            (Real.cos (((k : ℝ) - (l : ℝ)) * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => ((k : ℝ) - (l : ℝ)) * x) ((k : ℝ) - (l : ℝ)) t := by
          simpa using (hasDerivAt_id t).const_mul ((k : ℝ) - (l : ℝ))
        have h2 := (Real.hasDerivAt_sin (((k : ℝ) - (l : ℝ)) * t)).comp t h1
        have h3 := h2.div_const ((k : ℝ) - (l : ℝ))
        exact h3.congr_deriv (by field_simp [hne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have hsin1 : Real.sin (((k : ℝ) - (l : ℝ)) * Real.pi) = 0 := by
        have : ((k : ℝ) - (l : ℝ)) * Real.pi = (((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * Real.pi := by
          push_cast; rfl
        rw [this, Real.sin_int_mul_pi]
      have hsin2 : Real.sin (((k : ℝ) - (l : ℝ)) * (-Real.pi)) = 0 := by
        have : ((k : ℝ) - (l : ℝ)) * (-Real.pi) = (-(((k : ℤ) - (l : ℤ) : ℤ) : ℝ)) * Real.pi := by
          push_cast; ring
        rw [this, neg_mul, Real.sin_neg, Real.sin_int_mul_pi, neg_zero]
      rw [hsin1, hsin2]
      simp
    rw [hcos_int, mul_zero, mul_zero]
  · intro hk'
    exact absurd hk hk'

private lemma poly_mul_binom_eval (N M : ℕ) (b : ℕ → ℝ) (J : Finset ℕ) (hJ : J ⊆ Finset.range (N + 1))
    (w : ℂ) :
    (∑ j ∈ J, (b j : ℂ) * (w / 100) ^ j) * ((1 + w) / 2) ^ M =
      ∑ k ∈ Finset.range (N + M + 1),
        ((∑ j ∈ J, if j ≤ k then
            b j * ((1 : ℝ) / 100) ^ j * (Nat.choose M (k - j) : ℝ) / (2 : ℝ) ^ M else 0 : ℝ) : ℂ) *
          w ^ k := by
  have hbin : ((1 + w) / 2) ^ M =
      ∑ m ∈ Finset.range (M + 1), ((Nat.choose M m : ℝ) / (2 : ℝ) ^ M : ℂ) * w ^ m := by
    rw [div_pow, add_comm 1 w, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [one_pow, mul_one]
    push_cast
    ring
  rw [hbin, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  trans ∑ j ∈ J, ∑ k ∈ Finset.range (N + M + 1),
      (if j ≤ k then
        ((b j * ((1 : ℝ) / 100) ^ j * (Nat.choose M (k - j) : ℝ) / (2 : ℝ) ^ M : ℝ) : ℂ) * w ^ k
      else 0)
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hJ hj))
    let f : ℕ → ℂ := fun k =>
      if j ≤ k then
        ((b j * ((1 : ℝ) / 100) ^ j * (Nat.choose M (k - j) : ℝ) / (2 : ℝ) ^ M : ℝ) : ℂ) * w ^ k
      else 0
    have hsub : (Finset.range (M + 1)).image (fun m => j + m) ⊆ Finset.range (N + M + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      rw [Finset.mem_range] at hm ⊢
      omega
    have hzero : ∀ k ∈ Finset.range (N + M + 1),
        k ∉ (Finset.range (M + 1)).image (fun m => j + m) → f k = 0 := by
      intro k hk hnot
      simp only [f]
      split_ifs with hjk
      · have hgt : M < k - j := by
          by_contra hle
          push Not at hle
          apply hnot
          refine Finset.mem_image.mpr ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
        simp [Nat.choose_eq_zero_of_lt hgt]
      · rfl
    have hsum_eq : ∑ k ∈ Finset.range (N + M + 1), f k =
        ∑ k ∈ (Finset.range (M + 1)).image (fun m => j + m), f k :=
      (Finset.sum_subset hsub hzero).symm
    rw [hsum_eq, Finset.sum_image (fun m₁ _ m₂ _ h => by omega)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [f, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, div_pow, pow_add, one_div, inv_pow]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp

private lemma circleAverage_eq_Icc_neg_pi_pi (h : ℂ → ℝ) :
    circleAverage h 0 1 = (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      h (Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [Real.circleAverage_def]
  simp only [smul_eq_mul, circleMap, zero_add, Complex.ofReal_one, one_mul]
  congr 1
  have hper : Function.Periodic (fun θ : ℝ => h (Complex.exp ((θ : ℂ) * Complex.I))) (2 * Real.pi) := by
    intro θ
    have hper_e : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact congrArg h hper_e
  have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
  have h2 : (-Real.pi) + 2 * Real.pi = Real.pi := by ring
  have h3 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  rw [h2, h3] at h1
  exact h1.symm

private lemma integral_cos_Icc (a b : ℝ) :
    ∫ t in a..b, Real.cos t = Real.sin b - Real.sin a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Real.hasDerivAt_sin t) (Real.continuous_cos.intervalIntegrable a b)

private lemma integral_cos_sq_Icc (a b : ℝ) :
    ∫ t in a..b, (Real.cos t) ^ 2 =
      (b / 2 + Real.sin (2 * b) / 4) - (a / 2 + Real.sin (2 * a) / 4) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x / 2 + Real.sin (2 * x) / 4) (fun t _ => ?_)
    ((by fun_prop : Continuous (fun t : ℝ => (Real.cos t) ^ 2)).intervalIntegrable a b)
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * t) / 2) t := by
    have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hb := (Real.hasDerivAt_sin (2 * t)).comp t ha
    exact (hb.div_const 4).congr_deriv (by ring)
  have h3 := h1.add h2
  have hcos2 : 1 / 2 + Real.cos (2 * t) / 2 = (Real.cos t) ^ 2 := by
    have := Real.cos_two_mul t
    linarith
  exact h3.congr_deriv hcos2

private lemma integral_sq_Icc (a b : ℝ) :
    ∫ t in a..b, t ^ 2 = b ^ 3 / 3 - a ^ 3 / 3 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x ^ 3 / 3) (fun t _ => ?_)
    ((by fun_prop : Continuous (fun t : ℝ => t ^ 2)).intervalIntegrable a b)
  have h1 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
    have := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
    exact this.congr_deriv (by ring)
  exact h1

end ErdosBinomialJensen

set_option maxHeartbeats 800000 in
theorem Conjectures.Erdos.SmoothTriplesBinomialJensenExtraction : (by
  classical
  exact
    ∀ (N : ℕ) (b : ℕ → ℝ) (W A : ℝ), 0 ≤ W → 0 < A →
    let I := Finset.range (N + 1)
    let J := I.filter (fun j : ℕ => 17 * W / 2500 < (j : ℝ) ∧ (j : ℝ) < 17 * W / 1250)
    let M := ⌈W / 32⌉₊
    let z := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) / 100
    let F := fun t : ℝ => ∑ j ∈ I, (b j : ℂ) * (z t) ^ j
    let C := fun k : ℕ => ∑ j ∈ J, if j ≤ k then
      b j * ((1 : ℝ) / 100)^j * (Nat.choose M (k-j) : ℝ) / (2 : ℝ)^M else 0
    (∀ u ∈ ({17/2500, 17/1250} : Finset ℝ),
      (∑ j ∈ I, |b j| * u^j) ≤ A * Real.exp (u * W)) →
    (∀ t : ℝ, ‖F t‖ ≤ A * Real.exp (W * (‖1 + z t‖ - 1))) →
    (∑ k ∈ Finset.range (N+M+1), (C k)^2) ≤ A^2 * Real.exp (473 * W / 25000) →
    |b 0| ≤ 20 * A * Real.exp (-W / 500000)) := by
  classical
  intro N b W A hW hA I J M z F C hTail hF hC
  by_cases hb0 : b 0 = 0
  · rw [hb0, abs_zero]
    positivity
  -- 1. Build polynomial P(w) = ∑_{j ∈ I} b_j (w/100)^j so P(0) = b_0, P(e^{it}) = F(t)
  let P : Polynomial ℂ :=
    ∑ j ∈ I, Polynomial.C (b j : ℂ) * (Polynomial.C ((1 : ℂ) / 100) * Polynomial.X) ^ j
  have hP_eval : ∀ w : ℂ, P.eval w = ∑ j ∈ I, (b j : ℂ) * (w / 100) ^ j := by
    intro w
    change Polynomial.evalRingHom w P = _
    simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, one_div, inv_mul_eq_div]
  have hP0 : P.eval 0 = (b 0 : ℂ) := by
    rw [hP_eval 0, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      simp [zero_div, zero_pow hj0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h0
  have hP0_ne : P.eval 0 ≠ 0 := by
    rw [hP0]
    exact_mod_cast hb0
  have hP_F : ∀ t : ℝ, P.eval (Complex.exp ((t : ℂ) * Complex.I)) = F t := by
    intro t
    exact hP_eval (Complex.exp ((t : ℂ) * Complex.I))
  -- 2. Jensen's inequality for P on the unit circle
  have hP_an : AnalyticOnNhd ℂ (fun w => P.eval w) (closedBall (0 : ℂ) 1) := by
    have hdiff : Differentiable ℂ (fun w => P.eval w) := fun w => P.differentiableAt
    exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hjensen := hP_an.circleAverage_log_norm (c := 0) (R := 1) hP0_ne
  have hsum_nn :
      0 ≤ ∑ᶠ u, MeromorphicOn.divisor (fun w => P.eval w) (closedBall (0 : ℂ) |1|) u *
        Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg (fun u => ?_)
    by_cases hu : u ∈ closedBall (0 : ℂ) |(1 : ℝ)|
    · by_cases hu0 : u = 0
      · subst hu0; simp
      · have hdiv : 0 ≤ (MeromorphicOn.divisor (fun w => P.eval w) (closedBall (0 : ℂ) |1|) u : ℝ) := by
          have hP_an' : AnalyticOnNhd ℂ (fun w => P.eval w) (closedBall (0 : ℂ) |(1 : ℝ)|) := by
            simpa using hP_an
          exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hP_an') u
        have hu_le : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hlog : 0 ≤ Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
          rw [zero_sub, norm_neg, one_mul]
          exact Real.log_nonneg (one_le_inv₀ hu_pos |>.mpr hu_le)
        exact mul_nonneg hdiv hlog
    · have h0 := Function.locallyFinsuppWithin.apply_eq_zero_of_notMem
        (MeromorphicOn.divisor (fun w => P.eval w) (closedBall (0 : ℂ) |1|)) hu
      simp [h0]
  have hlog_b0_le :
      Real.log |b 0| ≤ (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, Real.log ‖F t‖ := by
    have hnorm0 : ‖P.eval 0‖ = |b 0| := by
      rw [hP0, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm0]
    calc
      Real.log ‖P.eval 0‖ ≤ circleAverage (fun w => Real.log ‖P.eval w‖) 0 1 := by
        linarith [hjensen]
      _ = (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, Real.log ‖F t‖ := by
        rw [ErdosBinomialJensen.circleAverage_eq_Icc_neg_pi_pi]
        simp_rw [hP_F]
  -- 3. Tail bound on I \ J: ‖F t - F_J t‖ ≤ 2 A exp (473 W / 50000)
  let FJ : ℝ → ℂ := fun t => ∑ j ∈ J, (b j : ℂ) * (z t) ^ j
  have htail_diff : ∀ t : ℝ, ‖F t - FJ t‖ ≤ 2 * A * Real.exp (473 * W / 50000) := by
    intro t
    have hJsub : J ⊆ I := Finset.filter_subset _ _
    have hsub_eq : F t - FJ t = ∑ j ∈ I \ J, (b j : ℂ) * (z t) ^ j := by
      have := (Finset.sum_sdiff hJsub (f := fun j => (b j : ℂ) * (z t) ^ j)).symm
      change (∑ j ∈ I, (b j : ℂ) * (z t) ^ j) - (∑ j ∈ J, (b j : ℂ) * (z t) ^ j) = _
      rw [this]
      ring
    rw [hsub_eq]
    have hnorm_z : ‖z t‖ = (1 : ℝ) / 100 := by
      simp [z, Complex.norm_exp_ofReal_mul_I]
    have htri : ‖∑ j ∈ I \ J, (b j : ℂ) * (z t) ^ j‖ ≤ ∑ j ∈ I \ J, |b j| * ((1 : ℝ) / 100) ^ j := by
      calc
        ‖∑ j ∈ I \ J, (b j : ℂ) * (z t) ^ j‖
            ≤ ∑ j ∈ I \ J, ‖(b j : ℂ) * (z t) ^ j‖ := norm_sum_le _ _
        _ = ∑ j ∈ I \ J, |b j| * ((1 : ℝ) / 100) ^ j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hnorm_z]
    have hu1 := hTail (17 / 2500) (by simp)
    have hu2 := hTail (17 / 1250) (by simp)
    let I1 := (I \ J).filter (fun j : ℕ => (j : ℝ) ≤ 17 * W / 2500)
    let I2 := (I \ J).filter (fun j : ℕ => 17 * W / 1250 ≤ (j : ℝ))
    have hcov : I \ J ⊆ I1 ∪ I2 := by
      intro j hj
      rw [Finset.mem_sdiff] at hj
      have hnotJ : ¬ (17 * W / 2500 < (j : ℝ) ∧ (j : ℝ) < 17 * W / 1250) := by
        intro hcond
        exact hj.2 (Finset.mem_filter.mpr ⟨hj.1, hcond⟩)
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : (j : ℝ) ≤ 17 * W / 2500
      · exact Or.inl ⟨Finset.mem_sdiff.mpr hj, h1⟩
      · push Not at h1
        have h2 : 17 * W / 1250 ≤ (j : ℝ) := by
          by_contra hlt
          push Not at hlt
          exact hnotJ ⟨h1, hlt⟩
        exact Or.inr ⟨Finset.mem_sdiff.mpr hj, h2⟩
    have hsum_I1 : ∑ j ∈ I1, |b j| * ((1 : ℝ) / 100) ^ j ≤ A * Real.exp (473 * W / 50000) := by
      have hterm : ∀ j ∈ I1,
          |b j| * ((1 : ℝ) / 100) ^ j ≤
            Real.exp (133 * W / 50000) * (|b j| * (17 / 2500 : ℝ) ^ j) := by
        intro j hj
        have hjW : (j : ℝ) ≤ 17 * W / 2500 := (Finset.mem_filter.mp hj).2
        have hpow : ((25 : ℝ) / 17) ^ j ≤ Real.exp (133 * W / 50000) := by
          calc
            ((25 : ℝ) / 17) ^ j ≤ (Real.exp (133 / 340)) ^ j :=
              pow_le_pow_left₀ (by norm_num) ErdosBinomialJensen.exp_bound_133_340 j
            _ = Real.exp ((j : ℝ) * (133 / 340)) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (133 * W / 50000) := by
                apply Real.exp_le_exp.mpr
                nlinarith
        have hmul_eq : ((1 : ℝ) / 100) ^ j = ((25 : ℝ) / 17) ^ j * (17 / 2500 : ℝ) ^ j := by
          rw [← mul_pow]; norm_num
        rw [hmul_eq]
        have hnn : 0 ≤ |b j| * (17 / 2500 : ℝ) ^ j := by positivity
        calc
          |b j| * (((25 : ℝ) / 17) ^ j * (17 / 2500 : ℝ) ^ j)
              = ((25 : ℝ) / 17) ^ j * (|b j| * (17 / 2500 : ℝ) ^ j) := by ring
          _ ≤ Real.exp (133 * W / 50000) * (|b j| * (17 / 2500 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_right hpow hnn
      have hI1_sub : I1 ⊆ I := (Finset.filter_subset _ _).trans Finset.sdiff_subset
      calc
        ∑ j ∈ I1, |b j| * ((1 : ℝ) / 100) ^ j
            ≤ ∑ j ∈ I1, Real.exp (133 * W / 50000) * (|b j| * (17 / 2500 : ℝ) ^ j) :=
              Finset.sum_le_sum hterm
        _ = Real.exp (133 * W / 50000) * ∑ j ∈ I1, |b j| * (17 / 2500 : ℝ) ^ j :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (133 * W / 50000) * ∑ j ∈ I, |b j| * (17 / 2500 : ℝ) ^ j := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              exact Finset.sum_le_sum_of_subset_of_nonneg hI1_sub (fun _ _ _ => by positivity)
        _ ≤ Real.exp (133 * W / 50000) * (A * Real.exp (17 / 2500 * W)) :=
              mul_le_mul_of_nonneg_left hu1 (Real.exp_pos _).le
        _ = A * Real.exp (473 * W / 50000) := by
              rw [mul_left_comm, ← Real.exp_add]
              congr 2; ring
    have hsum_I2 : ∑ j ∈ I2, |b j| * ((1 : ℝ) / 100) ^ j ≤ A * Real.exp (473 * W / 50000) := by
      have hterm : ∀ j ∈ I2,
          |b j| * ((1 : ℝ) / 100) ^ j ≤
            Real.exp (-207 * W / 50000) * (|b j| * (17 / 1250 : ℝ) ^ j) := by
        intro j hj
        have hjW : 17 * W / 1250 ≤ (j : ℝ) := (Finset.mem_filter.mp hj).2
        have hpow : ((25 : ℝ) / 34) ^ j ≤ Real.exp (-207 * W / 50000) := by
          have hinv : Real.exp (207 * W / 50000) ≤ ((34 : ℝ) / 25) ^ j := by
            calc
              Real.exp (207 * W / 50000) ≤ Real.exp ((j : ℝ) * (207 / 680)) := by
                apply Real.exp_le_exp.mpr; nlinarith
              _ = (Real.exp (207 / 680)) ^ j := by rw [← Real.exp_nat_mul]
              _ ≤ ((34 : ℝ) / 25) ^ j :=
                pow_le_pow_left₀ (Real.exp_pos _).le ErdosBinomialJensen.exp_bound_207_680 j
          have hneg : Real.exp (-207 * W / 50000) = (Real.exp (207 * W / 50000))⁻¹ := by
            rw [show -207 * W / 50000 = -(207 * W / 50000) by ring, Real.exp_neg]
          rw [hneg]
          have hfrac : ((25 : ℝ) / 34) ^ j = (((34 : ℝ) / 25) ^ j)⁻¹ := by
            rw [← inv_pow]; norm_num
          rw [hfrac]
          exact inv_anti₀ (Real.exp_pos _) hinv
        have hmul_eq : ((1 : ℝ) / 100) ^ j = ((25 : ℝ) / 34) ^ j * (17 / 1250 : ℝ) ^ j := by
          rw [← mul_pow]; norm_num
        rw [hmul_eq]
        have hnn : 0 ≤ |b j| * (17 / 1250 : ℝ) ^ j := by positivity
        calc
          |b j| * (((25 : ℝ) / 34) ^ j * (17 / 1250 : ℝ) ^ j)
              = ((25 : ℝ) / 34) ^ j * (|b j| * (17 / 1250 : ℝ) ^ j) := by ring
          _ ≤ Real.exp (-207 * W / 50000) * (|b j| * (17 / 1250 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_right hpow hnn
      have hI2_sub : I2 ⊆ I := (Finset.filter_subset _ _).trans Finset.sdiff_subset
      calc
        ∑ j ∈ I2, |b j| * ((1 : ℝ) / 100) ^ j
            ≤ ∑ j ∈ I2, Real.exp (-207 * W / 50000) * (|b j| * (17 / 1250 : ℝ) ^ j) :=
              Finset.sum_le_sum hterm
        _ = Real.exp (-207 * W / 50000) * ∑ j ∈ I2, |b j| * (17 / 1250 : ℝ) ^ j :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (-207 * W / 50000) * ∑ j ∈ I, |b j| * (17 / 1250 : ℝ) ^ j := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              exact Finset.sum_le_sum_of_subset_of_nonneg hI2_sub (fun _ _ _ => by positivity)
        _ ≤ Real.exp (-207 * W / 50000) * (A * Real.exp (17 / 1250 * W)) :=
              mul_le_mul_of_nonneg_left hu2 (Real.exp_pos _).le
        _ = A * Real.exp (473 * W / 50000) := by
              rw [mul_left_comm, ← Real.exp_add]
              congr 2; ring
    have hsum_cov :
        ∑ j ∈ I \ J, |b j| * ((1 : ℝ) / 100) ^ j ≤
          (∑ j ∈ I1, |b j| * ((1 : ℝ) / 100) ^ j) + (∑ j ∈ I2, |b j| * ((1 : ℝ) / 100) ^ j) := by
      calc
        ∑ j ∈ I \ J, |b j| * ((1 : ℝ) / 100) ^ j
            ≤ ∑ j ∈ I1 ∪ I2, |b j| * ((1 : ℝ) / 100) ^ j :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
        _ ≤ (∑ j ∈ I1, |b j| * ((1 : ℝ) / 100) ^ j) + (∑ j ∈ I2, |b j| * ((1 : ℝ) / 100) ^ j) := by
              have hiu := Finset.sum_union_inter (s₁ := I1) (s₂ := I2)
                (f := fun j => |b j| * ((1 : ℝ) / 100) ^ j)
              have hnn : 0 ≤ ∑ j ∈ I1 ∩ I2, |b j| * ((1 : ℝ) / 100) ^ j :=
                Finset.sum_nonneg (fun _ _ => by positivity)
              linarith
    linarith
  -- 4. L^2 bound on Q(t) = F(t) * ((1 + e^{it})/2)^M
  let Q : ℝ → ℂ := fun t => F t * ((1 + Complex.exp ((t : ℂ) * Complex.I)) / 2) ^ M
  let QJ : ℝ → ℂ := fun t => FJ t * ((1 + Complex.exp ((t : ℂ) * Complex.I)) / 2) ^ M
  have hQ_cont : Continuous (fun t => ‖Q t‖ ^ 2) := by
    have hF_cont : Continuous F := by fun_prop
    have hB_cont : Continuous (fun t : ℝ => ((1 + Complex.exp ((t : ℂ) * Complex.I)) / 2) ^ M) := by fun_prop
    exact ((hF_cont.mul hB_cont).norm).pow 2
  have hQJ_cont : Continuous (fun t => ‖QJ t‖ ^ 2) := by
    have hFJ_cont : Continuous FJ := by fun_prop
    have hB_cont : Continuous (fun t : ℝ => ((1 + Complex.exp ((t : ℂ) * Complex.I)) / 2) ^ M) := by fun_prop
    exact ((hFJ_cont.mul hB_cont).norm).pow 2
  have hQ_L2 :
      ∫ t in (-Real.pi)..Real.pi, ‖Q t‖ ^ 2 ≤
        2 * Real.pi * (10 * A ^ 2 * Real.exp (473 * W / 25000)) := by
    have hpt : ∀ t : ℝ, ‖Q t‖ ^ 2 ≤ 2 * ‖QJ t‖ ^ 2 + 8 * A ^ 2 * Real.exp (473 * W / 25000) := by
      intro t
      have hdecomp : Q t = QJ t + (F t - FJ t) * ((1 + Complex.exp ((t : ℂ) * Complex.I)) / 2) ^ M := by
        simp only [Q, QJ]; ring
      have hB_le : ‖((1 + Complex.exp ((t : ℂ) * Complex.I)) / 2) ^ M‖ ≤ 1 := by
        rw [norm_pow, ErdosBinomialJensen.norm_one_add_exp_div_two]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      have hdiff_le :
          ‖(F t - FJ t) * ((1 + Complex.exp ((t : ℂ) * Complex.I)) / 2) ^ M‖ ≤
            2 * A * Real.exp (473 * W / 50000) := by
        rw [norm_mul]
        calc
          ‖F t - FJ t‖ * ‖((1 + Complex.exp ((t : ℂ) * Complex.I)) / 2) ^ M‖
              ≤ ‖F t - FJ t‖ * 1 := mul_le_mul_of_nonneg_left hB_le (norm_nonneg _)
          _ = ‖F t - FJ t‖ := mul_one _
          _ ≤ 2 * A * Real.exp (473 * W / 50000) := htail_diff t
      have htri : ‖Q t‖ ≤ ‖QJ t‖ + 2 * A * Real.exp (473 * W / 50000) := by
        rw [hdecomp]
        exact le_trans (norm_add_le _ _) (by linarith [hdiff_le])
      have hsq : ‖Q t‖ ^ 2 ≤ 2 * ‖QJ t‖ ^ 2 + 2 * (2 * A * Real.exp (473 * W / 50000)) ^ 2 := by
        set q := ‖Q t‖
        set qj := ‖QJ t‖
        set d := 2 * A * Real.exp (473 * W / 50000)
        have hq_nn : 0 ≤ q := norm_nonneg _
        have hqj_nn : 0 ≤ qj := norm_nonneg _
        have hd_nn : 0 ≤ d := by positivity
        nlinarith [sq_nonneg (qj - d)]
      have hexp2 : (2 * A * Real.exp (473 * W / 50000)) ^ 2 = 4 * A ^ 2 * Real.exp (473 * W / 25000) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
        have h2 : (2 : ℕ) * (473 * W / 50000) = 473 * W / 25000 := by push_cast; ring
        rw [h2]
        ring
      linarith
    have hparseval : (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, ‖QJ t‖ ^ 2 =
        ∑ k ∈ Finset.range (N + M + 1), (C k) ^ 2 := by
      have hQJ_eq : ∀ t : ℝ,
          QJ t = ∑ k ∈ Finset.range (N + M + 1), (C k : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ k := by
        intro t
        exact ErdosBinomialJensen.poly_mul_binom_eval N M b J (Finset.filter_subset _ _)
          (Complex.exp ((t : ℂ) * Complex.I))
      simp_rw [hQJ_eq]
      exact ErdosBinomialJensen.parseval_poly (N + M + 1) C
    have hQJ_int : ∫ t in (-Real.pi)..Real.pi, ‖QJ t‖ ^ 2 ≤
        2 * Real.pi * (A ^ 2 * Real.exp (473 * W / 25000)) := by
      have hpi_pos : 0 < 2 * Real.pi := by positivity
      have := mul_le_mul_of_nonneg_left (hparseval ▸ hC) hpi_pos.le
      rwa [mul_inv_cancel_left₀ hpi_pos.ne'] at this
    calc
      ∫ t in (-Real.pi)..Real.pi, ‖Q t‖ ^ 2
          ≤ ∫ t in (-Real.pi)..Real.pi, (2 * ‖QJ t‖ ^ 2 + 8 * A ^ 2 * Real.exp (473 * W / 25000)) :=
            intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
              (hQ_cont.intervalIntegrable _ _)
              ((continuous_const.mul hQJ_cont |>.add continuous_const).intervalIntegrable _ _)
              (fun t _ => hpt t)
      _ = 2 * (∫ t in (-Real.pi)..Real.pi, ‖QJ t‖ ^ 2) +
          (2 * Real.pi) * (8 * A ^ 2 * Real.exp (473 * W / 25000)) := by
            rw [intervalIntegral.integral_add ((hQJ_cont.intervalIntegrable _ _).const_mul 2)
              intervalIntegrable_const, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const, smul_eq_mul]
            ring
      _ ≤ 2 * (2 * Real.pi * (A ^ 2 * Real.exp (473 * W / 25000))) +
          (2 * Real.pi) * (8 * A ^ 2 * Real.exp (473 * W / 25000)) := by linarith
      _ = 2 * Real.pi * (10 * A ^ 2 * Real.exp (473 * W / 25000)) := by ring
  -- 5. Split ∫_{-π}^{π} log ‖F t‖ at ±t0 with t0 = 6/25
  set t0 : ℝ := 6 / 25 with ht0_def
  have ht0_pos : 0 < t0 := by norm_num [t0]
  have ht0_lt_pi : t0 < Real.pi := by rw [ht0_def]; linarith [Real.pi_gt_three]
  -- Integrability of log ‖F t‖ on [-π, π] and subintervals
  have hlogF_int_all : IntervalIntegrable (fun t => Real.log ‖F t‖) volume (-Real.pi) Real.pi := by
    have hci : CircleIntegrable (fun w => Real.log ‖P.eval w‖) 0 1 := by
      have h1 := (hP_an.mono sphere_subset_closedBall).meromorphicOn
      simpa using h1.circleIntegrable_log_norm
    have hper : ∀ t : ℝ, Real.log ‖F (t + 2 * Real.pi)‖ = Real.log ‖F t‖ := by
      intro t
      have hzeq : z (t + 2 * Real.pi) = z t := by
        simp only [z]
        congr 1
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [F, hzeq]
    have h02pi : IntervalIntegrable (fun t => Real.log ‖F t‖) volume 0 (2 * Real.pi) := by
      simpa [CircleIntegrable, circleMap, hP_F] using hci
    have h0pi : IntervalIntegrable (fun t => Real.log ‖F t‖) volume 0 Real.pi :=
      h02pi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)))
    have hpi2pi : IntervalIntegrable (fun t => Real.log ‖F t‖) volume Real.pi (2 * Real.pi) :=
      h02pi.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)) Set.right_mem_uIcc)
    have hnegpi0 : IntervalIntegrable (fun t => Real.log ‖F t‖) volume (-Real.pi) 0 := by
      have hcomp := hpi2pi.comp_add_right (2 * Real.pi)
      have h1 : Real.pi - 2 * Real.pi = -Real.pi := by ring
      have h2 : 2 * Real.pi - 2 * Real.pi = 0 := by ring
      rw [h1, h2] at hcomp
      simpa only [hper] using hcomp
    exact hnegpi0.trans h0pi
  have hlogF_int_1 : IntervalIntegrable (fun t => Real.log ‖F t‖) volume (-Real.pi) (-t0) :=
    hlogF_int_all.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have hlogF_int_2 : IntervalIntegrable (fun t => Real.log ‖F t‖) volume (-t0) t0 :=
    hlogF_int_all.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have hlogF_int_3 : IntervalIntegrable (fun t => Real.log ‖F t‖) volume t0 Real.pi :=
    hlogF_int_all.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) (Set.right_mem_uIcc))
  have hsplit_int :
      ∫ t in (-Real.pi)..Real.pi, Real.log ‖F t‖ =
        (∫ t in (-Real.pi)..(-t0), Real.log ‖F t‖) +
        (∫ t in (-t0)..t0, Real.log ‖F t‖) +
        (∫ t in t0..Real.pi, Real.log ‖F t‖) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hlogF_int_1.trans hlogF_int_2) hlogF_int_3,
      ← intervalIntegral.integral_add_adjacent_intervals hlogF_int_1 hlogF_int_2]
  -- F t ≠ 0 a.e. on [-π, π]
  have hP_ne : P ≠ 0 := by
    intro h0; apply hP0_ne; simp [h0]
  have hae_F_ne : ∀ᵐ t ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), F t ≠ 0 := by
    have hroots : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hinj : Set.InjOn (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (Set.Ico (-Real.pi) Real.pi) := by
      intro t₁ h₁ t₂ h₂ heq
      rw [Complex.exp_eq_exp_iff_exists_int] at heq
      obtain ⟨n, hn⟩ := heq
      have hn_real : t₁ = t₂ + (n : ℝ) * (2 * Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hn' : (t₁ : ℂ) * Complex.I = ((t₂ + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; linear_combination hn
        exact_mod_cast mul_right_cancel₀ hI hn'
      have hn0 : n = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [h₁.1, h₂.2, Real.pi_pos]
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
          nlinarith [h₁.2, h₂.1, Real.pi_pos]
      rw [hn0] at hn_real; simp at hn_real; exact hn_real
    have hfin_ico : {t ∈ Set.Ico (-Real.pi) Real.pi | F t = 0}.Finite := by
      have himg : ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
          {t ∈ Set.Ico (-Real.pi) Real.pi | F t = 0}).Finite := by
        refine hroots.subset ?_
        rintro w ⟨t, ⟨_, hFt⟩, rfl⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
          Polynomial.IsRoot.def, hP_F]
        exact hFt
      exact Set.Finite.of_finite_image himg (hinj.mono (fun t ht => ht.1))
    have hfin : {t ∈ Set.Icc (-Real.pi) Real.pi | F t = 0}.Finite := by
      refine (hfin_ico.union (Set.finite_singleton Real.pi)).subset ?_
      intro t ⟨ht, hFt⟩
      by_cases htop : t = Real.pi
      · exact Or.inr htop
      · exact Or.inl ⟨⟨ht.1, lt_of_le_of_ne ht.2 htop⟩, hFt⟩
    have hnull := hfin.measure_zero volume
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht hmem hzero
    exact ht ⟨hmem, hzero⟩
  -- 6. Bound on [-t0, t0] using log y ≤ y/K - 1 + log K
  set K : ℝ := (10 * Real.pi / t0) * A ^ 2 * Real.exp (473 * W / 25000)
  have hK_pos : 0 < K := by positivity
  have hint_mid :
      ∫ t in (-t0)..t0, Real.log ‖F t‖ ≤
        t0 * Real.log K + (M : ℝ) * (2 * (13 / 100 : ℝ) * t0 ^ 3 / 3) := by
    let g_mid : ℝ → ℝ := fun t =>
      (1 / 2 : ℝ) * (‖Q t‖ ^ 2 / K - 1 + Real.log K) + (M : ℝ) * ((13 / 100 : ℝ) * t ^ 2)
    have hg_cont : Continuous g_mid := by
      exact (continuous_const.mul ((hQ_cont.div_const K).sub continuous_const |>.add continuous_const)).add
        (continuous_const.mul (continuous_const.mul (continuous_id.pow 2)))
    have hae_mid : ∀ᵐ t ∂volume.restrict (Set.Icc (-t0) t0), Real.log ‖F t‖ ≤ g_mid t := by
      have hsub_ae : ∀ᵐ t ∂volume.restrict (Set.Icc (-t0) t0), F t ≠ 0 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        rw [ae_restrict_iff' measurableSet_Icc] at hae_F_ne
        filter_upwards [hae_F_ne] with t ht hmem
        exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [ae_restrict_iff' measurableSet_Icc] at hsub_ae ⊢
      filter_upwards [hsub_ae] with t ht hmem
      have hFt_ne : F t ≠ 0 := ht hmem
      have habs : |t| ≤ 6 / 25 := abs_le.mpr hmem
      have hcos_ge : 1 - (t / 2) ^ 2 / 2 ≤ Real.cos (t / 2) := Real.one_sub_sq_div_two_le_cos
      have hcos_pos : 0 < Real.cos (t / 2) := by
        have ht2 : t ^ 2 ≤ (6 / 25 : ℝ) ^ 2 := by
          nlinarith [abs_le.mp habs]
        nlinarith
      have hnormQ : ‖Q t‖ = ‖F t‖ * (Real.cos (t / 2)) ^ M := by
        simp only [Q, norm_mul, norm_pow, ErdosBinomialJensen.norm_one_add_exp_div_two,
          abs_of_pos hcos_pos]
      have hQ_pos : 0 < ‖Q t‖ := by
        rw [hnormQ]
        exact mul_pos (norm_pos_iff.mpr hFt_ne) (pow_pos hcos_pos M)
      have hlog_Q : Real.log ‖Q t‖ = Real.log ‖F t‖ + (M : ℝ) * Real.log (Real.cos (t / 2)) := by
        rw [hnormQ, Real.log_mul (norm_ne_zero_iff.mpr hFt_ne) (pow_pos hcos_pos M).ne',
          Real.log_pow]
      have hlog_sq : Real.log ‖Q t‖ ≤ (1 / 2 : ℝ) * (‖Q t‖ ^ 2 / K - 1 + Real.log K) := by
        have h1 : Real.log (‖Q t‖ ^ 2 / K) ≤ ‖Q t‖ ^ 2 / K - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hQ_pos) hK_pos)
        rw [Real.log_div (sq_pos_of_pos hQ_pos).ne' hK_pos.ne', Real.log_pow] at h1
        norm_num at h1
        linarith
      have hcos_neg := ErdosBinomialJensen.neg_log_cos_half_le habs
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hM_term : -(M : ℝ) * Real.log (Real.cos (t / 2)) ≤ (M : ℝ) * ((13 / 100 : ℝ) * t ^ 2) := by
        have := mul_le_mul_of_nonneg_left hcos_neg hM_nn
        linarith
      dsimp only [g_mid]
      linarith
    have hle1 : ∫ t in (-t0)..t0, Real.log ‖F t‖ ≤ ∫ t in (-t0)..t0, g_mid t :=
      intervalIntegral.integral_mono_ae_restrict (by linarith) hlogF_int_2
        (hg_cont.intervalIntegrable _ _) hae_mid
    have hQ_mid_le : ∫ t in (-t0)..t0, ‖Q t‖ ^ 2 ≤ 2 * t0 * K := by
      have h1 : ∫ t in (-t0)..t0, ‖Q t‖ ^ 2 ≤ ∫ t in (-Real.pi)..Real.pi, ‖Q t‖ ^ 2 := by
        have hi1 : IntervalIntegrable (fun t => ‖Q t‖ ^ 2) volume (-Real.pi) (-t0) :=
          hQ_cont.intervalIntegrable (-Real.pi) (-t0)
        have hi2 : IntervalIntegrable (fun t => ‖Q t‖ ^ 2) volume (-t0) t0 :=
          hQ_cont.intervalIntegrable (-t0) t0
        have hi3 : IntervalIntegrable (fun t => ‖Q t‖ ^ 2) volume t0 Real.pi :=
          hQ_cont.intervalIntegrable t0 Real.pi
        have hsp : ∫ t in (-Real.pi)..Real.pi, ‖Q t‖ ^ 2 =
            (∫ t in (-Real.pi)..(-t0), ‖Q t‖ ^ 2) +
            (∫ t in (-t0)..t0, ‖Q t‖ ^ 2) +
            (∫ t in t0..Real.pi, ‖Q t‖ ^ 2) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
            ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hn1 : 0 ≤ ∫ t in (-Real.pi)..(-t0), ‖Q t‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
        have hn3 : 0 ≤ ∫ t in t0..Real.pi, ‖Q t‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
        linarith
      have h2t0K : 2 * Real.pi * (10 * A ^ 2 * Real.exp (473 * W / 25000)) = 2 * t0 * K := by
        simp only [K]
        field_simp [ht0_pos.ne']
      exact h1.trans (hQ_L2.trans_eq h2t0K)
    have hg_eval :
        ∫ t in (-t0)..t0, g_mid t =
          (1 / 2 : ℝ) * ((∫ t in (-t0)..t0, ‖Q t‖ ^ 2) / K + 2 * t0 * (Real.log K - 1)) +
          (M : ℝ) * (2 * (13 / 100 : ℝ) * t0 ^ 3 / 3) := by
      have hiQ : IntervalIntegrable (fun t => ‖Q t‖ ^ 2) volume (-t0) t0 :=
        hQ_cont.intervalIntegrable (-t0) t0
      have hiSq : IntervalIntegrable (fun t : ℝ => t ^ 2) volume (-t0) t0 :=
        (by fun_prop : Continuous (fun t : ℝ => t ^ 2)).intervalIntegrable _ _
      have hpart1 :
          ∫ t in (-t0)..t0, (1 / 2 : ℝ) * (‖Q t‖ ^ 2 / K - 1 + Real.log K) =
            (1 / 2 : ℝ) * ((∫ t in (-t0)..t0, ‖Q t‖ ^ 2) / K + 2 * t0 * (Real.log K - 1)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hrew : ∀ t : ℝ, ‖Q t‖ ^ 2 / K - 1 + Real.log K = ‖Q t‖ ^ 2 / K + (Real.log K - 1) :=
          fun _ => by ring
        simp_rw [hrew]
        rw [intervalIntegral.integral_add (hiQ.div_const K) intervalIntegrable_const,
          intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hpart2 :
          ∫ t in (-t0)..t0, (M : ℝ) * ((13 / 100 : ℝ) * t ^ 2) =
            (M : ℝ) * (2 * (13 / 100 : ℝ) * t0 ^ 3 / 3) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          ErdosBinomialJensen.integral_sq_Icc]
        ring
      rw [intervalIntegral.integral_add
        (((hiQ.div_const K).sub intervalIntegrable_const |>.add intervalIntegrable_const).const_mul _)
        ((hiSq.const_mul _).const_mul _), hpart1, hpart2]
    have hdiv_le : (∫ t in (-t0)..t0, ‖Q t‖ ^ 2) / K ≤ 2 * t0 := by
      rw [div_le_iff₀ hK_pos]
      exact hQ_mid_le
    linarith
  -- 7. Bounds on [-π, -t0] and [t0, π]
  let a0 : ℝ := 1 / 50
  let b0 : ℝ := 1 / 10000
  let c0 : ℝ := 123 / 1000
  let q_out : ℝ → ℝ := fun t =>
    (a0 / 2 - 2 * a0 * b0 * c0) * Real.cos t +
    (b0 / 2 - b0 ^ 2 * c0) -
    (a0 ^ 2 * c0) * (Real.cos t) ^ 2
  have hq_out_eq : ∀ t : ℝ,
      ((1 / 50 : ℝ) * Real.cos t + 1 / 10000) / 2 -
        (123 / 1000 : ℝ) * ((1 / 50 : ℝ) * Real.cos t + 1 / 10000) ^ 2 = q_out t := by
    intro t
    simp only [q_out, a0, b0, c0]
    ring
  have hq_cont : Continuous q_out := by
    unfold q_out
    exact ((continuous_const.mul Real.continuous_cos).add continuous_const).sub
      (continuous_const.mul (Real.continuous_cos.pow 2))
  have hint_out_fn : ∀ u v : ℝ, -Real.pi ≤ u → u ≤ v → v ≤ Real.pi →
      IntervalIntegrable (fun t => Real.log ‖F t‖) volume u v →
      ∫ t in u..v, Real.log ‖F t‖ ≤
        (v - u) * Real.log A + W * ∫ t in u..v, q_out t := by
    intro u v hu huv hv hFint
    have hae_uv : ∀ᵐ t ∂volume.restrict (Set.Icc u v), Real.log ‖F t‖ ≤ Real.log A + W * q_out t := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae_F_ne ⊢
      filter_upwards [hae_F_ne] with t ht hmem
      have hFt_ne : F t ≠ 0 := ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hlog := Real.log_le_log (norm_pos_iff.mpr hFt_ne) (hF t)
      rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hquad := ErdosBinomialJensen.norm_one_add_z_sub_one_le t
      rw [hq_out_eq t] at hquad
      have hWmul := mul_le_mul_of_nonneg_left hquad hW
      linarith
    have hle := intervalIntegral.integral_mono_ae_restrict huv hFint
      ((by fun_prop : Continuous (fun t => Real.log A + W * q_out t)).intervalIntegrable u v) hae_uv
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hq_cont.intervalIntegrable u v).const_mul W),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hle
    exact hle
  have hint_1 := hint_out_fn (-Real.pi) (-t0) le_rfl (by linarith) (by linarith) hlogF_int_1
  have hint_3 := hint_out_fn t0 Real.pi (by linarith) (by linarith) le_rfl hlogF_int_3
  have hq_int_eval : ∀ u v : ℝ,
      ∫ t in u..v, q_out t =
        (a0 / 2 - 2 * a0 * b0 * c0) * (Real.sin v - Real.sin u) +
        (b0 / 2 - b0 ^ 2 * c0) * (v - u) -
        (a0 ^ 2 * c0) * ((v / 2 + Real.sin (2 * v) / 4) - (u / 2 + Real.sin (2 * u) / 4)) := by
    intro u v
    unfold q_out
    have hc1 : IntervalIntegrable Real.cos volume u v := Real.continuous_cos.intervalIntegrable u v
    have hc2 : IntervalIntegrable (fun t : ℝ => (Real.cos t) ^ 2) volume u v :=
      (by fun_prop : Continuous (fun t : ℝ => (Real.cos t) ^ 2)).intervalIntegrable u v
    rw [intervalIntegral.integral_sub ((hc1.const_mul _).add intervalIntegrable_const) (hc2.const_mul _),
      intervalIntegral.integral_add (hc1.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul,
      ErdosBinomialJensen.integral_cos_Icc, ErdosBinomialJensen.integral_cos_sq_Icc]
    ring
  have hq_sum_out :
      (∫ t in (-Real.pi)..(-t0), q_out t) + (∫ t in t0..Real.pi, q_out t) =
        2 * (-(a0 / 2 - 2 * a0 * b0 * c0) * Real.sin t0 +
          (b0 / 2 - b0 ^ 2 * c0 - a0 ^ 2 * c0 / 2) * (Real.pi - t0) +
          (a0 ^ 2 * c0 / 4) * Real.sin (2 * t0)) := by
    rw [hq_int_eval (-Real.pi) (-t0), hq_int_eval t0 Real.pi]
    have hsp : Real.sin Real.pi = 0 := Real.sin_pi
    have hsp2 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
    have hsnp : Real.sin (-Real.pi) = 0 := by rw [Real.sin_neg, Real.sin_pi, neg_zero]
    have hsnp2 : Real.sin (2 * (-Real.pi)) = 0 := by
      rw [show 2 * (-Real.pi) = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
    have hsn : Real.sin (-t0) = -Real.sin t0 := Real.sin_neg t0
    have hsn2 : Real.sin (2 * (-t0)) = -Real.sin (2 * t0) := by
      rw [show 2 * (-t0) = -(2 * t0) by ring, Real.sin_neg]
    rw [hsp, hsp2, hsnp, hsnp2, hsn, hsn2]
    ring
  -- 8. Assemble total bound on ∫_{-π}^{π} log ‖F t‖
  have hM_le : (M : ℝ) ≤ W / 32 + 1 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ W / 32 by positivity)
    linarith
  have hlogK :
      Real.log K = Real.log (10 * Real.pi / t0) + 2 * Real.log A + 473 * W / 25000 := by
    simp only [K]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (sq_pos_of_pos hA).ne',
      Real.log_pow, Real.log_exp]
    norm_num
  -- Numerical coefficient bounds
  have hW_coeff :
      t0 * (473 / 25000 : ℝ) + (1 / 32 : ℝ) * (2 * (13 / 100 : ℝ) * t0 ^ 3 / 3) +
        2 * (-(a0 / 2 - 2 * a0 * b0 * c0) * Real.sin t0 +
          (b0 / 2 - b0 ^ 2 * c0 - a0 ^ 2 * c0 / 2) * (Real.pi - t0) +
          (a0 ^ 2 * c0 / 4) * Real.sin (2 * t0)) ≤
        -(2 * Real.pi) / 500000 := by
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hsin_lo : t0 - t0 ^ 3 / 6 < Real.sin t0 :=
      Real.sin_gt_sub_cube ht0_pos
    have hsin2_hi : Real.sin (2 * t0) ≤ 2 * t0 := Real.sin_le (by positivity)
    have hca : 0 < a0 / 2 - 2 * a0 * b0 * c0 := by norm_num [a0, b0, c0]
    have hcb : 0 < b0 / 2 - b0 ^ 2 * c0 - a0 ^ 2 * c0 / 2 := by norm_num [a0, b0, c0]
    have hcc : 0 < a0 ^ 2 * c0 / 4 := by norm_num [a0, b0, c0]
    norm_num [t0, a0, b0, c0] at hsin_lo hsin2_hi ⊢
    nlinarith
  have hconst_le :
      t0 * Real.log (10 * Real.pi / t0) + (2 * (13 / 100 : ℝ) * t0 ^ 3 / 3) ≤
        2 * Real.pi * Real.log 20 := by
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hlog_ub : Real.log (10 * Real.pi / t0) ≤ 5 := by
      have hexp5 : 10 * Real.pi / t0 ≤ Real.exp 5 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h5 : (2.7 : ℝ) ^ 5 ≤ Real.exp 5 := by
          calc
            (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1.le 5
            _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        norm_num [t0] at *
        linarith
      have := Real.log_le_log (by positivity) hexp5
      rwa [Real.log_exp] at this
    have hlog20_ge : (2 : ℝ) ≤ Real.log 20 := by
      have hexp2 : Real.exp 2 ≤ 20 := by
        have h1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
        calc
          Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 2
          _ ≤ 20 := by norm_num
      have := Real.log_le_log (Real.exp_pos 2) hexp2
      rwa [Real.log_exp] at this
    norm_num [t0] at hlog_ub ⊢
    nlinarith
  have htot_int :
      ∫ t in (-Real.pi)..Real.pi, Real.log ‖F t‖ ≤
        2 * Real.pi * (Real.log 20 + Real.log A - W / 500000) := by
    have hM_part :
        (M : ℝ) * (2 * (13 / 100 : ℝ) * t0 ^ 3 / 3) ≤
          (W / 32 + 1) * (2 * (13 / 100 : ℝ) * t0 ^ 3 / 3) :=
      mul_le_mul_of_nonneg_right hM_le (by positivity)
    have hW_part := mul_le_mul_of_nonneg_left hW_coeff hW
    rw [hsplit_int]
    have hsum3 :
        (∫ t in (-Real.pi)..(-t0), Real.log ‖F t‖) +
        (∫ t in (-t0)..t0, Real.log ‖F t‖) +
        (∫ t in t0..Real.pi, Real.log ‖F t‖) ≤
          2 * Real.pi * Real.log A +
          (t0 * Real.log (10 * Real.pi / t0) + (2 * (13 / 100 : ℝ) * t0 ^ 3 / 3)) +
          W * (t0 * (473 / 25000 : ℝ) + (1 / 32 : ℝ) * (2 * (13 / 100 : ℝ) * t0 ^ 3 / 3) +
            2 * (-(a0 / 2 - 2 * a0 * b0 * c0) * Real.sin t0 +
              (b0 / 2 - b0 ^ 2 * c0 - a0 ^ 2 * c0 / 2) * (Real.pi - t0) +
              (a0 ^ 2 * c0 / 4) * Real.sin (2 * t0))) := by
      rw [hlogK] at hint_mid
      have h13 :
          (∫ t in (-Real.pi)..(-t0), Real.log ‖F t‖) + (∫ t in t0..Real.pi, Real.log ‖F t‖) ≤
            2 * (Real.pi - t0) * Real.log A +
            W * ((∫ t in (-Real.pi)..(-t0), q_out t) + (∫ t in t0..Real.pi, q_out t)) := by
        linarith
      rw [hq_sum_out] at h13
      linarith
    linarith
  have hlog_final : Real.log |b 0| ≤ Real.log 20 + Real.log A - W / 500000 := by
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have h1 := mul_le_mul_of_nonneg_left htot_int (inv_nonneg.mpr hpi_pos.le)
    rw [inv_mul_cancel_left₀ hpi_pos.ne'] at h1
    exact le_trans hlog_b0_le h1
  have habs_pos : 0 < |b 0| := abs_pos.mpr hb0
  calc
    |b 0| = Real.exp (Real.log |b 0|) := (Real.exp_log habs_pos).symm
    _ ≤ Real.exp (Real.log 20 + Real.log A - W / 500000) := Real.exp_le_exp.mpr hlog_final
    _ = 20 * A * Real.exp (-W / 500000) := by
          rw [show Real.log 20 + Real.log A - W / 500000 = Real.log 20 + Real.log A + (-W / 500000) by ring,
            Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hA]
