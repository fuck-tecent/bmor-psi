import Conjectures.TriangleLogSaving.Mbr05.Core
import Mathlib.Analysis.Real.Pi.Bounds

namespace Conjectures.TriangleLogSaving.Mbr05Proof

open scoped Classical BigOperators
open MeasureTheory intervalIntegral

noncomputable section

/-! ### Elementary trigonometric, logarithmic, and Abel summation bounds -/

lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := norm_E_sub_one_le x
  have hsq : ‖E x - 1‖ ^ 2 ≤ x ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [sq_abs] at h1
  have heq : ‖E x - 1‖ ^ 2 = 2 * (1 - Real.cos x) := by
    unfold E
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp (Complex.I * (x : ℂ)) - 1).re = Real.cos x - 1 := by
      rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp (Complex.I * (x : ℂ)) - 1).im = Real.sin x := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, mul_comm, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hsc := Real.sin_sq_add_cos_sq x
    nlinarith
  linarith

lemma norm_E_sub_one_eq (φ : ℝ) : ‖E φ - 1‖ = 2 * |Real.sin (φ / 2)| := by
  have hfac : E φ - 1 = E (φ / 2) * (2 * Complex.I * (Real.sin (φ / 2) : ℂ)) := by
    have h1 : E φ - 1 = E (φ / 2) * (E (φ / 2) - E (-(φ / 2))) := by
      rw [mul_sub, ← E_add, ← E_add]
      have ha : φ / 2 + φ / 2 = φ := by ring
      have hb : φ / 2 + -(φ / 2) = 0 := by ring
      rw [ha, hb, E_zero]
    rw [h1]
    congr 1
    unfold E
    have he1 : Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) =
        (Real.cos (φ / 2) : ℂ) + (Real.sin (φ / 2) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have he2 : Complex.exp (Complex.I * ((-(φ / 2) : ℝ) : ℂ)) =
        (Real.cos (φ / 2) : ℂ) - (Real.sin (φ / 2) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.ofReal_neg, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [he1, he2]; ring
  rw [hfac, norm_mul, norm_E, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma norm_one_sub_E_ge {φ : ℝ} (hφ : |φ| ≤ Real.pi) :
    (2 / Real.pi) * |φ| ≤ ‖1 - E φ‖ := by
  rw [norm_sub_rev, norm_E_sub_one_eq]
  have hhalf_nn : 0 ≤ |φ| / 2 := by positivity
  have hhalf_le : |φ| / 2 ≤ Real.pi / 2 := by linarith
  have hms := Real.mul_le_sin hhalf_nn hhalf_le
  have habs_sin : |Real.sin (φ / 2)| = Real.sin (|φ| / 2) := by
    rcases le_or_gt 0 φ with h | h
    · have hφ_le_pi : φ ≤ Real.pi := by rwa [abs_of_nonneg h] at hφ
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    · have hmφ_le_pi : -φ ≤ Real.pi := by rwa [abs_of_neg h] at hφ
      rw [abs_of_neg h, show (-φ) / 2 = -(φ / 2) by ring, Real.sin_neg]
      have hpos : 0 ≤ Real.sin (-(φ / 2)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hpos
      rw [abs_of_nonpos (by linarith)]
  rw [habs_sin]
  linarith

lemma abs_log_one_add_two_t {t : ℝ} (ht : |t| ≤ 3 / 8) :
    |t| ≤ |Real.log (1 + 2 * t)| ∧ |Real.log (1 + 2 * t)| ≤ 8 * |t| := by
  have hlo : -(3 / 8 : ℝ) ≤ t := (abs_le.mp ht).1
  have hhi : t ≤ 3 / 8 := (abs_le.mp ht).2
  have hpos : 0 < 1 + 2 * t := by linarith
  by_cases ht0 : 0 ≤ t
  · rw [abs_of_nonneg ht0]
    have hlog_nn : 0 ≤ Real.log (1 + 2 * t) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hlog_nn]
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + 2 * t)⁻¹ by positivity)
      rw [Real.log_inv] at h1
      have h2 : 1 - (1 + 2 * t)⁻¹ = 2 * t / (1 + 2 * t) := by field_simp [hpos.ne']; ring
      have h3 : t ≤ 2 * t / (1 + 2 * t) := by rw [le_div_iff₀ hpos]; nlinarith
      linarith
    · have h1 := Real.log_le_sub_one_of_pos hpos
      linarith
  · push Not at ht0
    rw [abs_of_neg ht0]
    have hlog_np : Real.log (1 + 2 * t) ≤ 0 := Real.log_nonpos hpos.le (by linarith)
    rw [abs_of_nonpos hlog_np]
    constructor
    · have h1 := Real.log_le_sub_one_of_pos hpos
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + 2 * t)⁻¹ by positivity)
      rw [Real.log_inv] at h1
      have h2 : (1 + 2 * t)⁻¹ - 1 = (-2 * t) / (1 + 2 * t) := by field_simp [hpos.ne']; ring
      have h3 : (-2 * t) / (1 + 2 * t) ≤ 8 * (-t) := by rw [div_le_iff₀ hpos]; nlinarith
      linarith

lemma abs_log_one_add_two_t_tight {t : ℝ} (ht : |t| ≤ 1 / 100) :
    |Real.log (1 + 2 * t)| ≤ (21 / 10 : ℝ) * |t| := by
  have hlo : -(1 / 100 : ℝ) ≤ t := (abs_le.mp ht).1
  have hhi : t ≤ 1 / 100 := (abs_le.mp ht).2
  have hpos : 0 < 1 + 2 * t := by linarith
  by_cases ht0 : 0 ≤ t
  · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.log_nonneg (by linarith))]
    have h1 := Real.log_le_sub_one_of_pos hpos
    linarith
  · push Not at ht0
    rw [abs_of_neg ht0, abs_of_nonpos (Real.log_nonpos hpos.le (by linarith))]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + 2 * t)⁻¹ by positivity)
    rw [Real.log_inv] at h1
    have h2 : (1 + 2 * t)⁻¹ - 1 = (-2 * t) / (1 + 2 * t) := by field_simp [hpos.ne']; ring
    have h3 : (-2 * t) / (1 + 2 * t) ≤ (21 / 10 : ℝ) * (-t) := by rw [div_le_iff₀ hpos]; nlinarith
    linarith

lemma abs_log_one_sub_four_sq {t : ℝ} (ht : |t| ≤ 3 / 8) :
    |Real.log (1 - 4 * t ^ 2)| ≤ 16 * t ^ 2 := by
  have hsq : t ^ 2 ≤ 9 / 64 := by
    have := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at this; linarith [show (3 / 8 : ℝ) ^ 2 = 9 / 64 by norm_num]
  have hpos : 0 < 1 - 4 * t ^ 2 := by linarith
  have hle1 : 1 - 4 * t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
  rw [abs_of_nonpos (Real.log_nonpos hpos.le hle1)]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 - 4 * t ^ 2)⁻¹ by positivity)
  rw [Real.log_inv] at h1
  have h2 : (1 - 4 * t ^ 2)⁻¹ - 1 = (4 * t ^ 2) / (1 - 4 * t ^ 2) := by
    field_simp [hpos.ne']; ring
  have h3 : (4 * t ^ 2) / (1 - 4 * t ^ 2) ≤ 16 * t ^ 2 := by
    rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg t]
  linarith

lemma norm_pow_sub_pow_le {u v : ℂ} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (r : ℕ) :
    ‖u ^ r - v ^ r‖ ≤ (r : ℝ) * M ^ (r - 1) * ‖u - v‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) hu
  induction r with
  | zero => simp
  | succ k ih =>
    have hrew : u ^ (k + 1) - v ^ (k + 1) = u ^ k * (u - v) + (u ^ k - v ^ k) * v := by ring
    rw [hrew]
    have htri := norm_add_le (u ^ k * (u - v)) ((u ^ k - v ^ k) * v)
    rw [norm_mul, norm_mul, norm_pow] at htri
    have h1 : ‖u‖ ^ k * ‖u - v‖ ≤ M ^ k * ‖u - v‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu k) (norm_nonneg _)
    cases k with
    | zero =>
      simp only [pow_zero, one_mul, sub_self, norm_zero, zero_mul, add_zero, Nat.sub_self] at htri ⊢
      push_cast
      linarith
    | succ m =>
      have h2 : ‖u ^ (m + 1) - v ^ (m + 1)‖ * ‖v‖ ≤ (((m + 1 : ℕ) : ℝ) * M ^ m * ‖u - v‖) * M :=
        mul_le_mul ih hv (norm_nonneg _) (by positivity)
      have hpow : M ^ m * M = M ^ (m + 1) := by rw [pow_succ]
      simp only [Nat.add_sub_cancel]
      have hcast : (((m + 1 + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hrew2 : (((m + 1 : ℕ) : ℝ) * M ^ m * ‖u - v‖) * M =
          ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖u - v‖ := by rw [← hpow]; ring
      linarith

lemma abel_geom_sum_bound {K : ℕ} (hK : 1 ≤ K) (g : ℕ → ℂ) {z : ℂ}
    (hz1 : ‖z‖ = 1) (h1z : 1 - z ≠ 0) :
    ‖∑ k ∈ Finset.range K, g k * z ^ k‖ ≤
      (2 / ‖1 - z‖) * (‖g (K - 1)‖ + ∑ k ∈ Finset.range (K - 1), ‖g (k + 1) - g k‖) := by
  let P : ℕ → ℂ := fun m => ∑ j ∈ Finset.range m, z ^ j
  have hP_bd : ∀ m : ℕ, ‖P m‖ ≤ 2 / ‖1 - z‖ := by
    intro m
    have hgs : (1 - z) * P m = 1 - z ^ m := by
      dsimp only [P]
      have := geom_sum_mul z m
      linear_combination -this
    have hnorm : ‖1 - z‖ * ‖P m‖ ≤ 2 := by
      rw [← norm_mul, hgs]
      have htri := norm_sub_le (1 : ℂ) (z ^ m)
      rw [norm_one, norm_pow, hz1, one_pow] at htri
      linarith
    exact (le_div_iff₀ (norm_pos_iff.mpr h1z)).mpr (by linarith)
  have hid : ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.range N, g k * z ^ k) =
        g (N - 1) * P N - ∑ k ∈ Finset.range (N - 1), (g (k + 1) - g k) * P (k + 1) := by
    intro N hN
    induction N with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [P]
      · have hm1 : 1 ≤ m := by omega
        rw [Finset.sum_range_succ, ih hm1]
        have hP_step : z ^ m = P (m + 1) - P m := by
          dsimp only [P]; rw [Finset.sum_range_succ]; ring
        have hrange : m = (m - 1) + 1 := by omega
        have hsum_step : (∑ k ∈ Finset.range m, (g (k + 1) - g k) * P (k + 1)) =
            (∑ k ∈ Finset.range (m - 1), (g (k + 1) - g k) * P (k + 1)) +
              (g m - g (m - 1)) * P m := by
          conv_lhs => rw [hrange]
          rw [Finset.sum_range_succ]
          simp only [← hrange]
        simp only [Nat.add_sub_cancel]
        rw [hP_step, hsum_step]
        ring
  rw [hid K hK]
  have htri := norm_sub_le (g (K - 1) * P K)
      (∑ k ∈ Finset.range (K - 1), (g (k + 1) - g k) * P (k + 1))
  have hA : ‖g (K - 1) * P K‖ ≤ (2 / ‖1 - z‖) * ‖g (K - 1)‖ := by
    rw [norm_mul, mul_comm (2 / ‖1 - z‖)]
    exact mul_le_mul_of_nonneg_left (hP_bd K) (norm_nonneg _)
  have hB : ‖∑ k ∈ Finset.range (K - 1), (g (k + 1) - g k) * P (k + 1)‖ ≤
      (2 / ‖1 - z‖) * ∑ k ∈ Finset.range (K - 1), ‖g (k + 1) - g k‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, mul_comm (2 / ‖1 - z‖)]
    exact mul_le_mul_of_nonneg_left (hP_bd (k + 1)) (norm_nonneg _)
  linarith

lemma ap_dirichlet_lower {K : ℕ} (hK : 1 ≤ K) {φ : ℝ}
    (hφ : |φ| ≤ Real.pi / (K : ℝ)) :
    (2 / Real.pi) * (K : ℝ) ≤ ‖∑ k ∈ Finset.range K, (E φ) ^ k‖ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  by_cases h0 : φ = 0
  · subst h0
    simp only [E_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    have h2pi : 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    nlinarith
  · have hφ_pos : 0 < |φ| := abs_pos.mpr h0
    have hKφ_le : |(K : ℝ) * φ| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hKpos]
      exact (mul_le_mul_of_nonneg_left hφ hKpos.le).trans_eq (mul_div_cancel₀ Real.pi hKpos.ne')
    have hgs : (1 - E φ) * (∑ k ∈ Finset.range K, (E φ) ^ k) = 1 - E ((K : ℝ) * φ) := by
      have hpow : (E φ) ^ K = E ((K : ℝ) * φ) := by
        unfold E; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [← hpow]
      have := geom_sum_mul (E φ) K
      linear_combination -this
    have hnorm_eq : ‖1 - E φ‖ * ‖∑ k ∈ Finset.range K, (E φ) ^ k‖ = ‖1 - E ((K : ℝ) * φ)‖ := by
      rw [← norm_mul, hgs]
    have hlo : (2 / Real.pi) * ((K : ℝ) * |φ|) ≤ ‖1 - E ((K : ℝ) * φ)‖ := by
      have h := norm_one_sub_E_ge hKφ_le
      rwa [abs_mul, abs_of_pos hKpos] at h
    have hhi : ‖1 - E φ‖ ≤ |φ| := by
      rw [norm_sub_rev]
      exact norm_E_sub_one_le φ
    have h1 : (2 / Real.pi) * ((K : ℝ) * |φ|) ≤ |φ| * ‖∑ k ∈ Finset.range K, (E φ) ^ k‖ := by
      have hm := mul_le_mul_of_nonneg_right hhi (norm_nonneg (∑ k ∈ Finset.range K, (E φ) ^ k))
      linarith
    have h2 : |φ| * ((2 / Real.pi) * (K : ℝ)) ≤ |φ| * ‖∑ k ∈ Finset.range K, (E φ) ^ k‖ := by
      linarith [show |φ| * ((2 / Real.pi) * (K : ℝ)) = (2 / Real.pi) * ((K : ℝ) * |φ|) by ring]
    exact le_of_mul_le_mul_left h2 hφ_pos

lemma ap_weighted_l2_bound {T K : ℕ} (hT : 100 ≤ T) (hK : 1 ≤ K)
    {step R : ℝ} (hstep_pos : 0 < step) (hstep_le : step ≤ 1 / 2)
    (hR_pos : 0 < R) (hKstep : (K : ℝ) * step ≤ 2 * R * (T : ℝ))
    {α : ℝ} (hα_rad : ∀ k < K, |α + (k : ℝ) * step - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ))
    (r : ℕ) :
    (∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ‖∑ k ∈ Finset.range K,
          (wFn T (α + (k : ℝ) * step)) ^ r * E ((k : ℝ) * step * Real.log (1 + 2 * t))‖ ^ 2) ≤
      16 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let Gf : ℝ → ℂ := fun t =>
    ∑ k ∈ Finset.range K, (wFn T (α + (k : ℝ) * step)) ^ r * E ((k : ℝ) * step * Real.log (1 + 2 * t))
  have hGf_cont : ContinuousOn (fun t => ‖Gf t‖ ^ 2) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
    have hlog : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
      Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun t ht => ne_of_gt (by linarith [ht.1])
    refine ((continuousOn_finset_sum' (Finset.range K) fun k _ => continuousOn_const.mul ?_).norm).pow 2
    unfold E
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog)))
  have hGf_int : IntervalIntegrable (fun t => ‖Gf t‖ ^ 2) volume (-3 / 8) (3 / 8) :=
    hGf_cont.intervalIntegrable_of_Icc (by norm_num)
  -- Pointwise trivial bound on all t: ‖Gf t‖ ≤ K * (R / 3)^r
  have htriv : ∀ t : ℝ, ‖Gf t‖ ≤ (K : ℝ) * (R / 3) ^ r := by
    intro t
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ k ∈ Finset.range K, ‖(wFn T (α + (k : ℝ) * step)) ^ r * E ((k : ℝ) * step * Real.log (1 + 2 * t))‖)
        ≤ ∑ _k ∈ Finset.range K, (R / 3) ^ r := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_E, mul_one, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_wFn_le hT (hα_rad k (Finset.mem_range.mp hk))) r
      _ = (K : ℝ) * (R / 3) ^ r := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Pointwise Abel bound on 0 < |t| ≤ 3 / 8
  have habel : ∀ t : ℝ, t ≠ 0 → |t| ≤ 3 / 8 →
      ‖Gf t‖ ≤ 4 * (2 * (r : ℝ) + 1) * (R / 3) ^ r / (step * |t|) := by
    intro t ht0 ht
    set φ : ℝ := step * Real.log (1 + 2 * t)
    have hlog := abs_log_one_add_two_t ht
    have hφ_lo : step * |t| ≤ |φ| := by
      dsimp only [φ]; rw [abs_mul, abs_of_pos hstep_pos]
      exact mul_le_mul_of_nonneg_left hlog.1 hstep_pos.le
    have hφ_hi : |φ| ≤ Real.pi := by
      dsimp only [φ]; rw [abs_mul, abs_of_pos hstep_pos]
      have h1 : step * |Real.log (1 + 2 * t)| ≤ (1 / 2) * (8 * (3 / 8)) :=
        mul_le_mul hstep_le (le_trans hlog.2 (show 8 * |t| ≤ 8 * (3 / 8) by linarith)) (abs_nonneg _) (by norm_num)
      linarith [Real.pi_gt_three]
    have h1z_ge : (1 / 2 : ℝ) * (step * |t|) ≤ ‖1 - E φ‖ := by
      have h1 := norm_one_sub_E_ge hφ_hi
      have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
        linarith [Real.pi_lt_four]
      have h2 := mul_le_mul_of_nonneg_right h2pi (abs_nonneg φ)
      have h3 := mul_le_mul_of_nonneg_left hφ_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have h1z_ne : 1 - E φ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h1z_ge
      have : 0 < (1 / 2 : ℝ) * (step * |t|) := mul_pos (by norm_num) (mul_pos hstep_pos (abs_pos.mpr ht0))
      linarith
    have hrew : Gf t = ∑ k ∈ Finset.range K, (wFn T (α + (k : ℝ) * step)) ^ r * (E φ) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpow : (E φ) ^ k = E ((k : ℝ) * φ) := by
        unfold E; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hpow]; congr 2; dsimp only [φ]; ring
    rw [hrew]
    have hab := abel_geom_sum_bound hK (fun k => (wFn T (α + (k : ℝ) * step)) ^ r) (norm_E φ) h1z_ne
    have hlast : ‖(wFn T (α + ((K - 1 : ℕ) : ℝ) * step)) ^ r‖ ≤ (R / 3) ^ r := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_wFn_le hT (hα_rad (K - 1) (by omega))) r
    have hdiff_sum : (∑ k ∈ Finset.range (K - 1),
        ‖(wFn T (α + ((k + 1 : ℕ) : ℝ) * step)) ^ r - (wFn T (α + (k : ℝ) * step)) ^ r‖) ≤
        2 * (r : ℝ) * (R / 3) ^ r := by
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hstep_diff : ∀ k ∈ Finset.range (K - 1),
            ‖(wFn T (α + ((k + 1 : ℕ) : ℝ) * step)) ^ r - (wFn T (α + (k : ℝ) * step)) ^ r‖ ≤
              (r : ℝ) * (R / 3) ^ (r - 1) * (step / (3 * (T : ℝ))) := by
          intro k hk
          have hklt : k < K - 1 := Finset.mem_range.mp hk
          have hu := norm_wFn_le hT (hα_rad (k + 1) (by omega))
          have hv := norm_wFn_le hT (hα_rad k (by omega))
          have hd := norm_pow_sub_pow_le hu hv r
          refine hd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          unfold wFn
          rw [← sub_div, ← mul_sub, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul]
          have hsub : (((α + ((k + 1 : ℕ) : ℝ) * step - 3 / 2 * (T : ℝ) : ℝ) : ℂ) -
              ((α + (k : ℝ) * step - 3 / 2 * (T : ℝ) : ℝ) : ℂ)) = (step : ℂ) := by
            push_cast; ring
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hstep_pos]
          have hden : 3 * (T : ℝ) ≤ ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
            have h := norm_one_add_mul_I_ge (3 * (T : ℝ))
            rw [abs_of_nonneg (by positivity)] at h; exact h
          exact div_le_div_of_nonneg_left hstep_pos.le (by positivity) hden
        refine (Finset.sum_le_sum hstep_diff).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hKm1 : ((K - 1 : ℕ) : ℝ) * (step / (3 * (T : ℝ))) ≤ 2 * (R / 3) := by
          have hleK : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
          have h1 : ((K - 1 : ℕ) : ℝ) * step ≤ 2 * R * (T : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right hleK hstep_pos.le) hKstep
          rw [show ((K - 1 : ℕ) : ℝ) * (step / (3 * (T : ℝ))) = ((K - 1 : ℕ) : ℝ) * step / (3 * (T : ℝ)) by ring,
              div_le_iff₀ (by positivity)]
          linarith [show 2 * (R / 3) * (3 * (T : ℝ)) = 2 * R * (T : ℝ) by ring]
        have hpow_r : (R / 3) ^ (r - 1) * (R / 3) = (R / 3) ^ r := by
          conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        have hm := mul_le_mul_of_nonneg_left hKm1 (by positivity : 0 ≤ (r : ℝ) * (R / 3) ^ (r - 1))
        have hrewL : ((K - 1 : ℕ) : ℝ) * ((r : ℝ) * (R / 3) ^ (r - 1) * (step / (3 * (T : ℝ)))) =
            (r : ℝ) * (R / 3) ^ (r - 1) * (((K - 1 : ℕ) : ℝ) * (step / (3 * (T : ℝ)))) := by ring
        have hrewR : (r : ℝ) * (R / 3) ^ (r - 1) * (2 * (R / 3)) = 2 * (r : ℝ) * (R / 3) ^ r := by
          rw [← hpow_r]; ring
        linarith
    have htot : ‖(wFn T (α + ((K - 1 : ℕ) : ℝ) * step)) ^ r‖ +
        ∑ k ∈ Finset.range (K - 1),
          ‖(wFn T (α + ((k + 1 : ℕ) : ℝ) * step)) ^ r - (wFn T (α + (k : ℝ) * step)) ^ r‖ ≤
        (2 * (r : ℝ) + 1) * (R / 3) ^ r := by linarith
    have hinv : 2 / ‖1 - E φ‖ ≤ 4 / (step * |t|) := by
      have hpos_d : 0 < (1 / 2 : ℝ) * (step * |t|) := mul_pos (by norm_num) (mul_pos hstep_pos (abs_pos.mpr ht0))
      have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hpos_d h1z_ge
      have h2 : 2 / ((1 / 2 : ℝ) * (step * |t|)) = 4 / (step * |t|) := by
        have hne : step * |t| ≠ 0 := (mul_pos hstep_pos (abs_pos.mpr ht0)).ne'
        field_simp [hne]; norm_num
      linarith
    have hm := mul_le_mul hinv htot (by positivity) (by positivity)
    have hrew_fin : 4 / (step * |t|) * ((2 * (r : ℝ) + 1) * (R / 3) ^ r) =
        4 * (2 * (r : ℝ) + 1) * (R / 3) ^ r / (step * |t|) := by ring
    linarith
  -- Split integral at c0 = 4 * (2*r + 1) / (K * step)
  set c0 : ℝ := 4 * (2 * (r : ℝ) + 1) / ((K : ℝ) * step)
  have hc0_pos : 0 < c0 := by positivity
  by_cases hc_big : 3 / 8 ≤ c0
  · -- Entire interval [-3/8, 3/8] has length 3/4 <= 2 * c0; trivial bound suffices!
    have htriv_sq : ∀ t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8),
        ‖Gf t‖ ^ 2 ≤ ((K : ℝ) * (R / 3) ^ r) ^ 2 := fun t _ =>
      pow_le_pow_left₀ (norm_nonneg _) (htriv t) 2
    have hle := intervalIntegral.integral_mono_on (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)
      hGf_int intervalIntegrable_const htriv_sq
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : (3 / 8 : ℝ) - (-3 / 8) ≤ 2 * c0 := by linarith
    have hm := mul_le_mul_of_nonneg_right hlen (sq_nonneg ((K : ℝ) * (R / 3) ^ r))
    have hcalc : 2 * c0 * ((K : ℝ) * (R / 3) ^ r) ^ 2 =
        8 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) := by
      dsimp only [c0]
      rw [mul_pow, ← pow_mul, mul_comm r 2]
      field_simp [hKpos.ne', hstep_pos.ne']
      ring
    have hnn : 0 ≤ (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) := by positivity
    linarith
  · push Not at hc_big
    have hsub1 : IntervalIntegrable (fun t => ‖Gf t‖ ^ 2) volume (-3 / 8) (-c0) :=
      hGf_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith))
    have hsub2 : IntervalIntegrable (fun t => ‖Gf t‖ ^ 2) volume (-c0) c0 :=
      hGf_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith)
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith))
    have hsub3 : IntervalIntegrable (fun t => ‖Gf t‖ ^ 2) volume c0 (3 / 8) :=
      hGf_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith)
        Set.right_mem_uIcc)
    have hsplit : (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖Gf t‖ ^ 2) =
        (∫ t in (-3 / 8 : ℝ)..(-c0), ‖Gf t‖ ^ 2) +
        (∫ t in (-c0)..c0, ‖Gf t‖ ^ 2) +
        (∫ t in c0..(3 / 8), ‖Gf t‖ ^ 2) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2,
          intervalIntegral.integral_add_adjacent_intervals (hsub1.trans hsub2) hsub3]
    have hinner : (∫ t in (-c0)..c0, ‖Gf t‖ ^ 2) ≤
        8 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) := by
      have hle := intervalIntegral.integral_mono_on (by linarith : -c0 ≤ c0)
        hsub2 intervalIntegrable_const fun t _ => pow_le_pow_left₀ (norm_nonneg _) (htriv t) 2
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hcalc : (c0 - -c0) * ((K : ℝ) * (R / 3) ^ r) ^ 2 =
          8 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) := by
        dsimp only [c0]
        rw [mul_pow, ← pow_mul, mul_comm r 2]
        field_simp [hKpos.ne', hstep_pos.ne']
        ring
      linarith
    set Aconst : ℝ := (4 * (2 * (r : ℝ) + 1) * (R / 3) ^ r / step) ^ 2
    have hA_nn : 0 ≤ Aconst := sq_nonneg _
    have hrpow_eval : (∫ t in c0..(3 / 8), Aconst * t ^ (-(2 : ℝ))) ≤
        4 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, fun h => by
        rw [Set.uIcc_of_le (by linarith : c0 ≤ 3 / 8)] at h; linarith [h.1]⟩)]
      have h1 : (-(2 : ℝ) + 1) = -1 := by norm_num
      rw [h1, Real.rpow_neg_one, Real.rpow_neg_one]
      have hpos38 : (0 : ℝ) ≤ (3 / 8 : ℝ)⁻¹ := by norm_num
      have hle1 : ((3 / 8 : ℝ)⁻¹ - c0⁻¹) / (-1 : ℝ) ≤ c0⁻¹ := by linarith
      have hm := mul_le_mul_of_nonneg_left hle1 hA_nn
      have hcalc : Aconst * c0⁻¹ = 4 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) := by
        dsimp only [Aconst, c0]
        rw [div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm r 2]
        have h2r1 : 2 * (r : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hKpos.ne', hstep_pos.ne', h2r1]
      linarith
    have hint_dom : IntervalIntegrable (fun t : ℝ => Aconst * t ^ (-(2 : ℝ))) volume c0 (3 / 8) :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr fun h => by
        rw [Set.uIcc_of_le (by linarith : c0 ≤ 3 / 8)] at h; linarith [h.1])).const_mul _
    have hpt_outer : ∀ t : ℝ, c0 ≤ |t| → |t| ≤ 3 / 8 →
        ‖Gf t‖ ^ 2 ≤ Aconst * |t| ^ (-(2 : ℝ)) := by
      intro t hlo hhi
      have ht0 : t ≠ 0 := by intro h0; rw [h0, abs_zero] at hlo; linarith
      have hab := habel t ht0 hhi
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hab 2
      have heq : (4 * (2 * (r : ℝ) + 1) * (R / 3) ^ r / (step * |t|)) ^ 2 =
          Aconst * |t| ^ (-(2 : ℝ)) := by
        dsimp only [Aconst]
        rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
            div_pow, div_pow, mul_pow]
        have hne : |t| ≠ 0 := abs_ne_zero.mpr ht0
        field_simp [hstep_pos.ne', hne]
      linarith
    have houter_pos : (∫ t in c0..(3 / 8), ‖Gf t‖ ^ 2) ≤
        4 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) := by
      have hm := intervalIntegral.integral_mono_on (by linarith : c0 ≤ 3 / 8) hsub3 hint_dom
        fun t ht => by
          have htpos : 0 < t := lt_of_lt_of_le hc0_pos ht.1
          have h := hpt_outer t (by rw [abs_of_pos htpos]; exact ht.1) (by rw [abs_of_pos htpos]; exact ht.2)
          rwa [abs_of_pos htpos] at h
      exact hm.trans hrpow_eval
    have houter_neg : (∫ t in (-3 / 8 : ℝ)..(-c0), ‖Gf t‖ ^ 2) ≤
        4 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) := by
      have hsub := intervalIntegral.integral_comp_neg (fun t => ‖Gf t‖ ^ 2) (a := c0) (b := 3 / 8)
      rw [show (-3 / 8 : ℝ) = -(3 / 8) by norm_num, ← hsub]
      have hsub_int : IntervalIntegrable (fun t => ‖Gf (-t)‖ ^ 2) volume c0 (3 / 8) :=
        (hGf_cont.comp continuous_neg.continuousOn fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩).intervalIntegrable_of_Icc
          (by linarith)
      have hm := intervalIntegral.integral_mono_on (by linarith : c0 ≤ 3 / 8) hsub_int hint_dom
        fun t ht => by
          have htpos : 0 < t := lt_of_lt_of_le hc0_pos ht.1
          have h := hpt_outer (-t) (by rw [abs_neg, abs_of_pos htpos]; exact ht.1)
            (by rw [abs_neg, abs_of_pos htpos]; exact ht.2)
          rwa [abs_neg, abs_of_pos htpos] at h
      exact hm.trans hrpow_eval
    linarith


lemma ap_slow_main_bounds {K : ℕ} (hK : 1 ≤ K)
    {step : ℝ} (hstep_pos : 0 < step) (hstep_le : step ≤ 1 / 2)
    (hKs_big : (10 : ℝ) ^ 14 ≤ (K : ℝ) * step) :
    let S_K : ℝ → ℂ := fun t => ∑ k ∈ Finset.range K, E ((k : ℝ) * step * Real.log (1 + 2 * t))
    let R₀ : ℝ := 2000 / ((K : ℝ) * step)
    let M_int : ℝ := ∫ t in (-R₀)..R₀, (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖S_K t‖ ^ 2
    (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_K t‖ ^ 2) ≤ 16 * ((K : ℝ) / step) ∧
    (19 / 10 : ℝ) * ((K : ℝ) / step) ≤ M_int ∧
    M_int ≤ 48 * ((K : ℝ) / step) := by
  intro S_K R₀ M_int
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKs_pos : 0 < (K : ℝ) * step := mul_pos hKpos hstep_pos
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR₀_le : R₀ ≤ 1 / 100 := by
    dsimp only [R₀]; rw [div_le_iff₀ hKs_pos]
    have hnum : (2000 : ℝ) ≤ (1 / 100 : ℝ) * (10 : ℝ) ^ 14 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hKs_big (by norm_num : (0 : ℝ) ≤ 1 / 100)
    linarith only [hnum, hmul]
  have hlogp : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.1])
  have hSp : ContinuousOn S_K (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    continuousOn_finset_sum' (Finset.range K) fun k _ => by
      unfold E
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogp)))
  let mainFn : ℝ → ℝ := fun t => (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖S_K t‖ ^ 2
  have hIcc_sub : Set.Icc (-R₀) R₀ ⊆ Set.Icc (-3 / 8 : ℝ) (3 / 8) := fun t ht =>
    ⟨by linarith only [ht.1, hR₀_le], by linarith only [ht.2, hR₀_le]⟩
  have hmain_cont : ContinuousOn mainFn (Set.Icc (-R₀) R₀) := by
    refine (continuousOn_const.div ?_ ?_).mul (((hSp.mono hIcc_sub).norm).pow 2)
    · exact (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul
        (continuous_const.sub continuous_id))).continuousOn
    · intro t ht
      exact (Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1, hR₀_le]) (by linarith only [ht.2, hR₀_le]))).ne'
  have hmain_int : IntervalIntegrable mainFn volume (-R₀) R₀ :=
    hmain_cont.intervalIntegrable_of_Icc (by linarith only [hR₀_pos])
  have hSK_l2 : (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_K t‖ ^ 2) ≤ 16 * ((K : ℝ) / step) := by
    have hRbig : (K : ℝ) * step ≤ 2 * (1 : ℝ) * ((K : ℝ) * step + 100) := by nlinarith only [hKs_pos]
    -- Use ap_weighted_l2_bound with r = 0 and a dummy T' >= 100, R' = K * step + 1
    set T' : ℕ := max 100 (Nat.ceil ((K : ℝ) * step))
    have hT'100 : 100 ≤ T' := le_max_left _ _
    have hT'ge : (K : ℝ) * step ≤ (T' : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 100 (Nat.ceil ((K : ℝ) * step)))
    have h := ap_weighted_l2_bound (T := T') (K := K) hT'100 hK hstep_pos hstep_le
      (R := 1) (by norm_num) (by linarith only [hT'ge])
      (α := (3 / 2 : ℝ) * (T' : ℝ)) (fun k hk => by
        have hklt : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_of_lt hk)
        have h1 : (k : ℝ) * step ≤ (K : ℝ) * step := mul_le_mul_of_nonneg_right hklt hstep_pos.le
        rw [show (3 / 2 : ℝ) * (T' : ℝ) + (k : ℝ) * step - 3 / 2 * (T' : ℝ) = (k : ℝ) * step by ring,
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hstep_pos.le)]
        linarith only [h1, hT'ge]) 0
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add, mul_one] at h
    exact h
  -- Upper bound on M_int <= 48 * (K / step)
  have hM_hi : M_int ≤ 48 * ((K : ℝ) / step) := by
    have h1 : M_int ≤ ∫ t in (-R₀)..R₀, 3 * ‖S_K t‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith only [hR₀_pos]) hmain_int
        ((((hSp.mono hIcc_sub).norm).pow 2).const_mul 3 |>.intervalIntegrable_of_Icc (by linarith only [hR₀_pos]))
        fun t ht => ?_
      have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
        Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1, hR₀_le]) (by linarith only [ht.2, hR₀_le]))
      have hle3 : 1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) ≤ 3 := by
        rw [div_le_iff₀ hpos]
        have hge : 1 / 3 ≤ Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
          rw [Real.le_sqrt (by norm_num) (by nlinarith only [ht.1, ht.2, hR₀_le])]
          nlinarith only [ht.1, ht.2, hR₀_le]
        linarith only [hge]
      exact mul_le_mul_of_nonneg_right hle3 (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h1
    have hS2_int : IntervalIntegrable (fun t => ‖S_K t‖ ^ 2) volume (-3 / 8) (3 / 8) :=
      ((hSp.norm).pow 2).intervalIntegrable_of_Icc (by norm_num)
    have hsub1 : IntervalIntegrable (fun t => ‖S_K t‖ ^ 2) volume (-3 / 8) (-R₀) :=
      hS2_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le]))
    have hsub2 : IntervalIntegrable (fun t => ‖S_K t‖ ^ 2) volume (-R₀) R₀ :=
      hS2_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le])
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le]))
    have hsub3 : IntervalIntegrable (fun t => ‖S_K t‖ ^ 2) volume R₀ (3 / 8) :=
      hS2_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le])
        Set.right_mem_uIcc)
    have hsp := intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hsub1.trans hsub2) hsub3
    have hnn1 : 0 ≤ ∫ t in (-3 / 8 : ℝ)..(-R₀), ‖S_K t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith only [hR₀_le]) fun _ _ => sq_nonneg _
    have hnn3 : 0 ≤ ∫ t in R₀..(3 / 8), ‖S_K t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith only [hR₀_le]) fun _ _ => sq_nonneg _
    linarith only [h1, hSK_l2, hsp, hsp2, hnn1, hnn3]
  -- Lower bound on M_int >= (19/10) * (K / step) via Dirichlet lower bound on [-r₀, r₀]
  have hM_lo : (19 / 10 : ℝ) * ((K : ℝ) / step) ≤ M_int := by
    set r₀ : ℝ := Real.pi / ((21 / 10 : ℝ) * ((K : ℝ) * step))
    have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
    have hr₀_le_R₀ : r₀ ≤ R₀ := by
      dsimp only [r₀, R₀]
      rw [div_le_div_iff₀ (by positivity) hKs_pos]
      have h1 : Real.pi ≤ 2000 * (21 / 10 : ℝ) := by linarith only [Real.pi_lt_four]
      exact (mul_le_mul_of_nonneg_right h1 hKs_pos.le).trans_eq (by ring)
    have hsub1 : IntervalIntegrable mainFn volume (-R₀) (-r₀) :=
      hmain_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (by linarith only [hR₀_pos])]; constructor <;> linarith only [hr₀_pos, hr₀_le_R₀]))
    have hsub2 : IntervalIntegrable mainFn volume (-r₀) r₀ :=
      hmain_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith only [hR₀_pos])]; constructor <;> linarith only [hr₀_pos, hr₀_le_R₀])
        (by rw [Set.uIcc_of_le (by linarith only [hR₀_pos])]; constructor <;> linarith only [hr₀_pos, hr₀_le_R₀]))
    have hsub3 : IntervalIntegrable mainFn volume r₀ R₀ :=
      hmain_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith only [hR₀_pos])]; constructor <;> linarith only [hr₀_pos, hr₀_le_R₀])
        Set.right_mem_uIcc)
    have hsp := intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hsub1.trans hsub2) hsub3
    have hnn1 : 0 ≤ ∫ t in (-R₀)..(-r₀), mainFn t :=
      intervalIntegral.integral_nonneg (by linarith only [hr₀_le_R₀]) fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hnn3 : 0 ≤ ∫ t in r₀..R₀, mainFn t :=
      intervalIntegral.integral_nonneg (by linarith only [hr₀_le_R₀]) fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hpt_lo : ∀ t ∈ Set.Icc (-r₀) r₀, 2 * ((2 / Real.pi) * (K : ℝ)) ^ 2 ≤ mainFn t := by
      intro t ht
      have htabs : |t| ≤ r₀ := abs_le.mpr ht
      have ht100 : |t| ≤ 1 / 100 := le_trans htabs (le_trans hr₀_le_R₀ hR₀_le)
      have hlog := abs_log_one_add_two_t_tight ht100
      set φ : ℝ := step * Real.log (1 + 2 * t)
      have hφ_le : |φ| ≤ Real.pi / (K : ℝ) := by
        dsimp only [φ]; rw [abs_mul, abs_of_pos hstep_pos]
        have h1 : step * |Real.log (1 + 2 * t)| ≤ step * ((21 / 10 : ℝ) * r₀) :=
          mul_le_mul_of_nonneg_left (le_trans hlog (mul_le_mul_of_nonneg_left htabs (by norm_num))) hstep_pos.le
        have h2 : step * ((21 / 10 : ℝ) * r₀) = Real.pi / (K : ℝ) := by
          dsimp only [r₀]; field_simp [hstep_pos.ne', hKpos.ne']
        exact h1.trans_eq h2
      have hSK_eq : S_K t = ∑ k ∈ Finset.range K, (E φ) ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpow : (E φ) ^ k = E ((k : ℝ) * φ) := by
          unfold E; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [hpow]; congr 1; dsimp only [φ]; ring
      have hSK_ge : (2 / Real.pi) * (K : ℝ) ≤ ‖S_K t‖ := by
        rw [hSK_eq]; exact ap_dirichlet_lower hK hφ_le
      have hwt_ge : (2 : ℝ) ≤ 1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
        have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
          Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1, hr₀_le_R₀, hR₀_le])
            (by linarith only [ht.2, hr₀_le_R₀, hR₀_le]))
        rw [le_div_iff₀ hpos]
        have hle : Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) ≤ 1 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [sq_nonneg t]
        linarith only [hle]
      dsimp only [mainFn]
      exact mul_le_mul hwt_ge (pow_le_pow_left₀ (by positivity) hSK_ge 2) (by positivity) (by norm_num)
    have hmid := intervalIntegral.integral_mono_on (by linarith only [hr₀_pos])
      intervalIntegrable_const hsub2 hpt_lo
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
    have hcalc : (r₀ - -r₀) * (2 * ((2 / Real.pi) * (K : ℝ)) ^ 2) =
        (16 / ((21 / 10 : ℝ) * Real.pi)) * ((K : ℝ) / step) := by
      dsimp only [r₀]
      rw [mul_pow, div_pow]
      field_simp [hstep_pos.ne', hKpos.ne', Real.pi_pos.ne']
      ring
    have hcoeff : (19 / 10 : ℝ) ≤ 16 / ((21 / 10 : ℝ) * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [Real.pi_lt_four]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (K : ℝ) / step)
    linarith only [hmid, hcalc, hmul, hsp, hsp2, hnn1, hnn3]
  exact ⟨hSK_l2, hM_lo, hM_hi⟩

lemma ap_slow_outer_bounds {K : ℕ} (hK : 1 ≤ K)
    {step : ℝ} (hstep_pos : 0 < step) (hstep_le : step ≤ 1 / 2)
    (hKs_big : (10 : ℝ) ^ 14 ≤ (K : ℝ) * step)
    {W : ℝ → ℂ} {M_W : ℝ} (hMW : 0 ≤ M_W)
    (hW_bd : ∀ t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8), ‖W t‖ ≤ M_W) :
    let S_K : ℝ → ℂ := fun t => ∑ k ∈ Finset.range K, E ((k : ℝ) * step * Real.log (1 + 2 * t))
    let R₀ : ℝ := 2000 / ((K : ℝ) * step)
    let g : ℝ → ℂ := fun t =>
      ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t)
    ‖∫ t in R₀..(3 / 8), g t‖ ≤ (64 / 2000 : ℝ) * M_W * ((K : ℝ) / step) ∧
    ‖∫ t in (-3 / 8 : ℝ)..(-R₀), g t‖ ≤ (64 / 2000 : ℝ) * M_W * ((K : ℝ) / step) := by
  intro S_K R₀ g
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKs_pos : 0 < (K : ℝ) * step := mul_pos hKpos hstep_pos
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR₀_le : R₀ ≤ 1 / 100 := by
    dsimp only [R₀]; rw [div_le_iff₀ hKs_pos]
    have hnum : (2000 : ℝ) ≤ (1 / 100 : ℝ) * (10 : ℝ) ^ 14 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hKs_big (by norm_num : (0 : ℝ) ≤ 1 / 100)
    linarith only [hnum, hmul]
  have hSK_tail : ∀ t : ℝ, t ≠ 0 → |t| ≤ 3 / 8 → ‖S_K t‖ ≤ 4 / (step * |t|) := by
    intro t ht0 ht
    set φ : ℝ := step * Real.log (1 + 2 * t)
    have hlog := abs_log_one_add_two_t ht
    have hφ_lo : step * |t| ≤ |φ| := by
      dsimp only [φ]; rw [abs_mul, abs_of_pos hstep_pos]
      exact mul_le_mul_of_nonneg_left hlog.1 hstep_pos.le
    have hφ_hi : |φ| ≤ Real.pi := by
      dsimp only [φ]; rw [abs_mul, abs_of_pos hstep_pos]
      have h1 : step * |Real.log (1 + 2 * t)| ≤ (1 / 2) * (8 * (3 / 8)) :=
        mul_le_mul hstep_le (le_trans hlog.2 (show 8 * |t| ≤ 8 * (3 / 8) by linarith only [ht]))
          (abs_nonneg _) (by norm_num)
      linarith only [h1, Real.pi_gt_three]
    have h1z_ge : (1 / 2 : ℝ) * (step * |t|) ≤ ‖1 - E φ‖ := by
      have h1 := norm_one_sub_E_ge hφ_hi
      have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [Real.pi_lt_four]
      have h2 := mul_le_mul_of_nonneg_right h2pi (abs_nonneg φ)
      have h3 := mul_le_mul_of_nonneg_left hφ_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith only [h1, h2, h3]
    have h1z_ne : 1 - E φ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h1z_ge
      have : 0 < (1 / 2 : ℝ) * (step * |t|) := mul_pos (by norm_num) (mul_pos hstep_pos (abs_pos.mpr ht0))
      linarith only [h1z_ge, this]
    have hSK_eq : S_K t = ∑ k ∈ Finset.range K, (1 : ℂ) * (E φ) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_mul]
      have hpow : (E φ) ^ k = E ((k : ℝ) * φ) := by
        unfold E; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hpow]; congr 1; dsimp only [φ]; ring
    rw [hSK_eq]
    have hab := abel_geom_sum_bound hK (fun _ => (1 : ℂ)) (norm_E φ) h1z_ne
    simp only [sub_self, norm_zero, Finset.sum_const_zero, add_zero, norm_one, mul_one] at hab
    have hpos_d : 0 < (1 / 2 : ℝ) * (step * |t|) := mul_pos (by norm_num) (mul_pos hstep_pos (abs_pos.mpr ht0))
    have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hpos_d h1z_ge
    have h2 : 2 / ((1 / 2 : ℝ) * (step * |t|)) = 4 / (step * |t|) := by
      have hne : step * |t| ≠ 0 := (mul_pos hstep_pos (abs_pos.mpr ht0)).ne'
      field_simp [hne]; norm_num
    linarith only [hab, hinv, h2]
  have hg_outer_pt : ∀ t : ℝ, R₀ ≤ |t| → |t| ≤ 3 / 8 →
      ‖g t‖ ≤ (64 * M_W / step ^ 2) * t ^ (-(2 : ℝ)) := by
    intro t hlo hhi
    have ht0 : t ≠ 0 := by intro h0; rw [h0, abs_zero] at hlo; linarith only [hlo, hR₀_pos]
    have htI : t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) := ⟨by linarith only [(abs_le.mp hhi).1], (abs_le.mp hhi).2⟩
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hwt : |χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))| ≤ 4 := by
      have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
        Real.sqrt_pos.mpr (mul_pos (by linarith only [htI.1]) (by linarith only [htI.2]))
      have hge : 1 / 4 ≤ Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith only [htI.1, htI.2])]; nlinarith only [htI.1, htI.2]
      rw [abs_div, abs_of_pos hpos, abs_of_nonneg (χ_bounds _).1, div_le_iff₀ hpos]
      linarith only [(χ_bounds (1 / 2 + t)).2, hge]
    have h1 := mul_le_mul hwt (hW_bd t htI) (norm_nonneg _) (by norm_num)
    have h2 := hSK_tail t ht0 hhi
    have h3 := hSK_tail (-t) (neg_ne_zero.mpr ht0) (by rwa [abs_neg])
    rw [abs_neg] at h3
    have h4 := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
    have h5 := mul_le_mul h1 h4 (by positivity) (by positivity)
    have hrew : (4 * M_W) * (4 / (step * |t|) * (4 / (step * |t|))) =
        (64 * M_W / step ^ 2) * t ^ (-(2 : ℝ)) := by
      rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
          show 4 / (step * |t|) * (4 / (step * |t|)) = 16 / (step ^ 2 * |t| ^ 2) by ring, sq_abs]
      have ht2 : t * t ≠ 0 := mul_ne_zero ht0 ht0
      field_simp [hstep_pos.ne', ht2]
      ring
    rw [mul_assoc]
    exact h5.trans_eq hrew
  have hint_dom : IntervalIntegrable (fun t : ℝ => (64 * M_W / step ^ 2) * t ^ (-(2 : ℝ))) volume R₀ (3 / 8) :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr fun h => by
      rw [Set.uIcc_of_le (by linarith only [hR₀_le] : R₀ ≤ 3 / 8)] at h; linarith only [h.1, hR₀_pos])).const_mul _
  have heval : (∫ t in R₀..(3 / 8), (64 * M_W / step ^ 2) * t ^ (-(2 : ℝ))) ≤
      (64 / 2000 : ℝ) * M_W * ((K : ℝ) / step) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, fun h => by
      rw [Set.uIcc_of_le (by linarith only [hR₀_le] : R₀ ≤ 3 / 8)] at h; linarith only [h.1, hR₀_pos]⟩)]
    have h1 : (-(2 : ℝ) + 1) = -1 := by norm_num
    rw [h1, Real.rpow_neg_one, Real.rpow_neg_one]
    have hinvR : R₀⁻¹ = (K : ℝ) * step / 2000 := by dsimp only [R₀]; field_simp [hKs_pos.ne']
    rw [hinvR]
    have hpos38 : (0 : ℝ) ≤ (3 / 8 : ℝ)⁻¹ := by norm_num
    have hle1 : ((3 / 8 : ℝ)⁻¹ - (K : ℝ) * step / 2000) / (-1 : ℝ) ≤ (K : ℝ) * step / 2000 := by
      linarith only [hpos38]
    have hm := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 64 * M_W / step ^ 2)
    have hsimp : 64 * M_W / step ^ 2 * ((K : ℝ) * step / 2000) = (64 / 2000 : ℝ) * M_W * ((K : ℝ) / step) := by
      field_simp [hstep_pos.ne']
    exact hm.trans_eq hsimp
  have houter_pos : ‖∫ t in R₀..(3 / 8), g t‖ ≤ (64 / 2000 : ℝ) * M_W * ((K : ℝ) / step) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith only [hR₀_le])
      (Filter.Eventually.of_forall fun t ht => by
        have htpos : 0 < t := lt_trans hR₀_pos ht.1
        exact hg_outer_pt t (by rw [abs_of_pos htpos]; exact ht.1.le)
          (by rw [abs_of_pos htpos]; exact ht.2)) hint_dom).trans heval
  have houter_neg : ‖∫ t in (-3 / 8 : ℝ)..(-R₀), g t‖ ≤ (64 / 2000 : ℝ) * M_W * ((K : ℝ) / step) := by
    have hsub := intervalIntegral.integral_comp_neg g (a := R₀) (b := 3 / 8)
    rw [show (-3 / 8 : ℝ) = -(3 / 8) by norm_num, ← hsub]
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith only [hR₀_le])
      (Filter.Eventually.of_forall fun t ht => by
        have htpos : 0 < t := lt_trans hR₀_pos ht.1
        have h := hg_outer_pt (-t) (by rw [abs_neg, abs_of_pos htpos]; exact ht.1.le)
          (by rw [abs_neg, abs_of_pos htpos]; exact ht.2)
        have hsq : (-t) ^ (-(2 : ℝ)) = t ^ (-(2 : ℝ)) := by
          rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast,
              zpow_neg, zpow_neg, zpow_two, zpow_two, neg_mul_neg]
        rwa [hsq] at h) hint_dom).trans heval
  exact ⟨houter_pos, houter_neg⟩

lemma ap_slow_inner_bound {K : ℕ} (hK : 1 ≤ K)
    {step : ℝ} (hstep_pos : 0 < step)
    (hKs_big : (10 : ℝ) ^ 14 ≤ (K : ℝ) * step)
    {W : ℝ → ℂ} {C0 : ℂ} {L_W : ℝ} (hLW : 0 ≤ L_W)
    (hW_cont : ContinuousOn W (Set.Icc (-3 / 8 : ℝ) (3 / 8)))
    (hW_lip : ∀ t ∈ Set.Icc (-(2000 / ((K : ℝ) * step))) (2000 / ((K : ℝ) * step)),
      ‖W t - C0‖ ≤ L_W)
    (hSK_l2 : (∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ‖∑ k ∈ Finset.range K, E ((k : ℝ) * step * Real.log (1 + 2 * t))‖ ^ 2) ≤ 16 * ((K : ℝ) / step)) :
    let S_K : ℝ → ℂ := fun t => ∑ k ∈ Finset.range K, E ((k : ℝ) * step * Real.log (1 + 2 * t))
    let R₀ : ℝ := 2000 / ((K : ℝ) * step)
    let M_int : ℝ := ∫ t in (-R₀)..R₀, (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖S_K t‖ ^ 2
    let g : ℝ → ℂ := fun t =>
      ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t)
    ‖(∫ t in (-R₀)..R₀, g t) - C0 * (M_int : ℂ)‖ ≤
      (48 * L_W + (1 / 100 : ℝ) * ‖C0‖) * ((K : ℝ) / step) := by
  intro S_K R₀ M_int g
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKs_pos : 0 < (K : ℝ) * step := mul_pos hKpos hstep_pos
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR₀_le : R₀ ≤ 1 / 100 := by
    dsimp only [R₀]; rw [div_le_iff₀ hKs_pos]
    have hnum : (2000 : ℝ) ≤ (1 / 100 : ℝ) * (10 : ℝ) ^ 14 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hKs_big (by norm_num : (0 : ℝ) ≤ 1 / 100)
    linarith only [hnum, hmul]
  have hlogp : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.1])
  have hlogm : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * (-t))) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_neg)).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.2])
  have hSp : ContinuousOn S_K (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    continuousOn_finset_sum' (Finset.range K) fun k _ => by
      unfold E
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogp)))
  have hSm : ContinuousOn (fun t => S_K (-t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    continuousOn_finset_sum' (Finset.range K) fun k _ => by
      unfold E
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogm)))
  have hwt_cont : ContinuousOn (fun t : ℝ => ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ))
      (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
    refine Complex.continuous_ofReal.comp_continuousOn
      ((continuous_χ.comp (continuous_const.add continuous_id)).continuousOn.div ?_ ?_)
    · exact (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul
        (continuous_const.sub continuous_id))).continuousOn
    · intro t ht
      exact (Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1]) (by linarith only [ht.2]))).ne'
  have hg_int : IntervalIntegrable g volume (-3 / 8) (3 / 8) :=
    (((hwt_cont.mul hW_cont).mul hSp).mul hSm).intervalIntegrable_of_Icc (by norm_num)
  have hsub2 : IntervalIntegrable g volume (-R₀) R₀ :=
    hg_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le])
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le]))
  let mainFn : ℝ → ℝ := fun t => (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖S_K t‖ ^ 2
  have hIcc_sub : Set.Icc (-R₀) R₀ ⊆ Set.Icc (-3 / 8 : ℝ) (3 / 8) := fun t ht =>
    ⟨by linarith only [ht.1, hR₀_le], by linarith only [ht.2, hR₀_le]⟩
  have hmain_cont : ContinuousOn mainFn (Set.Icc (-R₀) R₀) := by
    refine (continuousOn_const.div ?_ ?_).mul (((hSp.mono hIcc_sub).norm).pow 2)
    · exact (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul
        (continuous_const.sub continuous_id))).continuousOn
    · intro t ht
      exact (Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1, hR₀_le]) (by linarith only [ht.2, hR₀_le]))).ne'
  have hCM : C0 * (M_int : ℂ) = ∫ t in (-R₀)..R₀, C0 * (mainFn t : ℂ) := by
    dsimp only [M_int]
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  rw [hCM]
  have hint_mC : IntervalIntegrable (fun t => C0 * (mainFn t : ℂ)) volume (-R₀) R₀ :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hmain_cont)).intervalIntegrable_of_Icc
      (by linarith only [hR₀_pos])
  rw [← intervalIntegral.integral_sub hsub2 hint_mC]
  have hpt_in : ∀ t ∈ Set.Icc (-R₀) R₀,
      ‖g t - C0 * (mainFn t : ℂ)‖ ≤
        3 * L_W * (‖S_K t‖ * ‖S_K (-t)‖) +
        48 * ‖C0‖ * (K : ℝ) ^ 3 * step * R₀ ^ 2 := by
    intro t ht
    have htabs : |t| ≤ R₀ := abs_le.mpr ht
    have hχ1 : χ (1 / 2 + t) = 1 := χ_eq_one_of_Icc (by linarith only [ht.1, hR₀_le]) (by linarith only [ht.2, hR₀_le])
    have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
      Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1, hR₀_le]) (by linarith only [ht.2, hR₀_le]))
    have hwt_le : 1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) ≤ 3 := by
      rw [div_le_iff₀ hpos]
      have hge : 1 / 3 ≤ Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith only [ht.1, ht.2, hR₀_le])]
        nlinarith only [ht.1, ht.2, hR₀_le]
      linarith only [hge]
    have hmain_rew : C0 * (mainFn t : ℂ) =
        ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * C0 * S_K t * starRingEnd ℂ (S_K t) := by
      dsimp only [mainFn]
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      ring
    have hrew : g t - C0 * (mainFn t : ℂ) =
        ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * (W t - C0) * S_K t * S_K (-t) +
        ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * C0 * S_K t * (S_K (-t) - starRingEnd ℂ (S_K t)) := by
      dsimp only [g]; rw [hχ1, hmain_rew]; ring
    rw [hrew]
    have htri := norm_add_le
      (((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * (W t - C0) * S_K t * S_K (-t))
      (((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * C0 * S_K t * (S_K (-t) - starRingEnd ℂ (S_K t)))
    have hA : ‖((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * (W t - C0) * S_K t * S_K (-t)‖ ≤
        3 * L_W * (‖S_K t‖ * ‖S_K (-t)‖) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr hpos)]
      have h1 := mul_le_mul hwt_le (hW_lip t ht) (norm_nonneg _) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg (S_K t)) (norm_nonneg (S_K (-t))))
      linarith only [h2, show (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖W t - C0‖ * ‖S_K t‖ * ‖S_K (-t)‖ =
        (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖W t - C0‖ * (‖S_K t‖ * ‖S_K (-t)‖) by ring]
    have hSK_triv : ‖S_K t‖ ≤ (K : ℝ) := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      calc
        (∑ k ∈ Finset.range K, ‖E ((k : ℝ) * step * Real.log (1 + 2 * t))‖)
          = ∑ _k ∈ Finset.range K, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_E _
        _ = (K : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hconj : ‖S_K (-t) - starRingEnd ℂ (S_K t)‖ ≤ 16 * (K : ℝ) ^ 2 * step * R₀ ^ 2 := by
      dsimp only [S_K]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.range K,
          ‖E ((k : ℝ) * step * Real.log (1 + 2 * (-t))) -
            starRingEnd ℂ (E ((k : ℝ) * step * Real.log (1 + 2 * t)))‖ ≤
          16 * (K : ℝ) * step * R₀ ^ 2 := by
        intro k hk
        rw [← E_neg]
        refine (norm_E_sub_E_le _ _).trans ?_
        have hlog_eq : Real.log (1 + 2 * (-t)) - -(Real.log (1 + 2 * t)) = Real.log (1 - 4 * t ^ 2) := by
          rw [sub_neg_eq_add, ← Real.log_mul (by linarith only [ht.2, hR₀_le]) (by linarith only [ht.1, hR₀_le])]
          congr 1; ring
        rw [show (k : ℝ) * step * Real.log (1 + 2 * (-t)) - -((k : ℝ) * step * Real.log (1 + 2 * t)) =
              (k : ℝ) * step * (Real.log (1 + 2 * (-t)) - -(Real.log (1 + 2 * t))) by ring,
            hlog_eq, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hstep_pos.le)]
        have hk_le : (k : ℝ) * step ≤ (K : ℝ) * step :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le) hstep_pos.le
        have hlog_bd := abs_log_one_sub_four_sq (le_trans htabs (by linarith only [hR₀_le]))
        have htsq : t ^ 2 ≤ R₀ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg t) htabs 2; rwa [sq_abs] at this
        have h1 := mul_le_mul hk_le (hlog_bd.trans (mul_le_mul_of_nonneg_left htsq (by norm_num)))
          (abs_nonneg _) (by positivity)
        linarith only [h1, show (K : ℝ) * step * (16 * R₀ ^ 2) = 16 * (K : ℝ) * step * R₀ ^ 2 by ring]
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hB : ‖((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * C0 * S_K t *
          (S_K (-t) - starRingEnd ℂ (S_K t))‖ ≤ 48 * ‖C0‖ * (K : ℝ) ^ 3 * step * R₀ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr hpos)]
      have h1 := mul_le_mul_of_nonneg_right hwt_le (norm_nonneg C0)
      have h2 := mul_le_mul h1 hSK_triv (norm_nonneg _) (by positivity)
      have h3 := mul_le_mul h2 hconj (norm_nonneg _) (by positivity)
      linarith only [h3, show 3 * ‖C0‖ * (K : ℝ) * (16 * (K : ℝ) ^ 2 * step * R₀ ^ 2) =
        48 * ‖C0‖ * (K : ℝ) ^ 3 * step * R₀ ^ 2 by ring]
    linarith only [htri, hA, hB]
  have hint_A : IntervalIntegrable (fun t => 3 * L_W * (‖S_K t‖ * ‖S_K (-t)‖)) volume (-R₀) R₀ :=
    ((((hSp.mono hIcc_sub).norm).mul ((hSm.mono hIcc_sub).norm)).const_mul (3 * L_W)).intervalIntegrable_of_Icc
      (by linarith only [hR₀_pos])
  have hint_B : IntervalIntegrable (fun _ : ℝ => 48 * ‖C0‖ * (K : ℝ) ^ 3 * step * R₀ ^ 2) volume (-R₀) R₀ :=
    intervalIntegrable_const
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith only [hR₀_pos])
    (Filter.Eventually.of_forall fun t ht => hpt_in t ⟨ht.1.le, ht.2⟩) (hint_A.add hint_B)).trans ?_
  rw [intervalIntegral.integral_add hint_A hint_B, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  -- Bound ∫_{-R₀}^{R₀} ‖S_K t‖ * ‖S_K (-t)‖ via Cauchy-Schwarz + hSK_l2
  have hcs_in : (∫ t in (-R₀)..R₀, ‖S_K t‖ * ‖S_K (-t)‖) ≤ 16 * ((K : ℝ) / step) := by
    have hcs := intervalIntegral_cauchy_schwarz (by linarith only [hR₀_pos])
      ((hSp.mono hIcc_sub).norm) ((hSm.mono hIcc_sub).norm)
    have hneg_eq : (∫ t in (-R₀)..R₀, ‖S_K (-t)‖ ^ 2) = ∫ t in (-R₀)..R₀, ‖S_K t‖ ^ 2 := by
      have h := intervalIntegral.integral_comp_neg (fun t => ‖S_K t‖ ^ 2) (a := -R₀) (b := R₀)
      simp only [neg_neg] at h; exact h
    rw [hneg_eq] at hcs
    have hS2_le : (∫ t in (-R₀)..R₀, ‖S_K t‖ ^ 2) ≤ 16 * ((K : ℝ) / step) := by
      have hS2_int : IntervalIntegrable (fun t => ‖S_K t‖ ^ 2) volume (-3 / 8) (3 / 8) :=
        ((hSp.norm).pow 2).intervalIntegrable_of_Icc (by norm_num)
      have h1 : IntervalIntegrable (fun t => ‖S_K t‖ ^ 2) volume (-3 / 8) (-R₀) :=
        hS2_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le]))
      have h2 : IntervalIntegrable (fun t => ‖S_K t‖ ^ 2) volume (-R₀) R₀ :=
        hS2_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le])
          (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le]))
      have h3 : IntervalIntegrable (fun t => ‖S_K t‖ ^ 2) volume R₀ (3 / 8) :=
        hS2_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le])
          Set.right_mem_uIcc)
      have hsp := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
      have hnn1 : 0 ≤ ∫ t in (-3 / 8 : ℝ)..(-R₀), ‖S_K t‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith only [hR₀_le]) fun _ _ => sq_nonneg _
      have hnn3 : 0 ≤ ∫ t in R₀..(3 / 8), ‖S_K t‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith only [hR₀_le]) fun _ _ => sq_nonneg _
      linarith only [hSK_l2, hsp, hsp2, hnn1, hnn3]
    have hnn : 0 ≤ ∫ t in (-R₀)..R₀, ‖S_K t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith only [hR₀_pos]) fun _ _ => sq_nonneg _
    have hsq := hcs.trans (mul_le_mul hS2_le hS2_le hnn (by positivity))
    rw [← sq] at hsq
    exact le_of_sq_le_sq hsq (by positivity)
  have hterm1 : 3 * L_W * (∫ t in (-R₀)..R₀, ‖S_K t‖ * ‖S_K (-t)‖) ≤ 48 * L_W * ((K : ℝ) / step) := by
    have hm := mul_le_mul_of_nonneg_left hcs_in (by positivity : 0 ≤ 3 * L_W)
    linarith only [hm, show 3 * L_W * (16 * ((K : ℝ) / step)) = 48 * L_W * ((K : ℝ) / step) by ring]
  have hterm2 : (R₀ - -R₀) * (48 * ‖C0‖ * (K : ℝ) ^ 3 * step * R₀ ^ 2) ≤
      (1 / 100 : ℝ) * ‖C0‖ * ((K : ℝ) / step) := by
    have hcalc : (R₀ - -R₀) * (48 * ‖C0‖ * (K : ℝ) ^ 3 * step * R₀ ^ 2) =
        (96 * 2000 ^ 3 / ((K : ℝ) * step)) * (‖C0‖ * ((K : ℝ) / step)) := by
      dsimp only [R₀]
      field_simp [hKpos.ne', hstep_pos.ne']
      ring
    rw [hcalc]
    have hcoeff : 96 * (2000 : ℝ) ^ 3 / ((K : ℝ) * step) ≤ 1 / 100 := by
      rw [div_le_iff₀ hKs_pos]
      have hnum : 96 * (2000 : ℝ) ^ 3 ≤ (1 / 100 : ℝ) * (10 : ℝ) ^ 14 := by norm_num
      have hm := mul_le_mul_of_nonneg_left hKs_big (by norm_num : (0 : ℝ) ≤ 1 / 100)
      linarith only [hnum, hm]
    have hm := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ ‖C0‖ * ((K : ℝ) / step))
    linarith only [hm, show (1 / 100 : ℝ) * (‖C0‖ * ((K : ℝ) / step)) = (1 / 100 : ℝ) * ‖C0‖ * ((K : ℝ) / step) by ring]
  linarith only [hterm1, hterm2]

lemma ap_slow_weighted_integral {T K : ℕ} (hT_big : (10 : ℝ) ^ 17 ≤ (T : ℝ)) (hK : 1 ≤ K)
    {step : ℝ} (hstep_pos : 0 < step) (hstep_le : step ≤ 1 / 2)
    (hKstep_lo : (1 / 1000 : ℝ) * (T : ℝ) ≤ (K : ℝ) * step)
    {W : ℝ → ℂ} {C0 : ℂ} {M_W L_W : ℝ}
    (hMW : 0 ≤ M_W) (hLW : 0 ≤ L_W)
    (hW_cont : ContinuousOn W (Set.Icc (-3 / 8 : ℝ) (3 / 8)))
    (hW_bd : ∀ t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8), ‖W t‖ ≤ M_W)
    (hW_lip : ∀ t ∈ Set.Icc (-(2000 / ((K : ℝ) * step))) (2000 / ((K : ℝ) * step)),
      ‖W t - C0‖ ≤ L_W) :
    let S_K : ℝ → ℂ := fun t => ∑ k ∈ Finset.range K, E ((k : ℝ) * step * Real.log (1 + 2 * t))
    let R₀ : ℝ := 2000 / ((K : ℝ) * step)
    let M_int : ℝ := ∫ t in (-R₀)..R₀, (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖S_K t‖ ^ 2
    (19 / 10 : ℝ) * ((K : ℝ) / step) ≤ M_int ∧
    M_int ≤ 48 * ((K : ℝ) / step) ∧
    ‖(∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t)) -
      C0 * (M_int : ℂ)‖ ≤
      ((128 / 2000 : ℝ) * M_W + 48 * L_W + (1 / 100 : ℝ) * ‖C0‖) * ((K : ℝ) / step) := by
  intro S_K R₀ M_int
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKs_big : (10 : ℝ) ^ 14 ≤ (K : ℝ) * step := by
    have hmul := mul_le_mul_of_nonneg_left hT_big (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have hnum : (1 / 1000 : ℝ) * (10 : ℝ) ^ 17 = (10 : ℝ) ^ 14 := by norm_num
    linarith only [hmul, hnum, hKstep_lo]
  have hKs_pos : 0 < (K : ℝ) * step := mul_pos hKpos hstep_pos
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR₀_le : R₀ ≤ 1 / 100 := by
    dsimp only [R₀]; rw [div_le_iff₀ hKs_pos]
    have hnum : (2000 : ℝ) ≤ (1 / 100 : ℝ) * (10 : ℝ) ^ 14 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hKs_big (by norm_num : (0 : ℝ) ≤ 1 / 100)
    linarith only [hnum, hmul]
  have hmain := ap_slow_main_bounds hK hstep_pos hstep_le hKs_big
  dsimp only at hmain
  have houter := ap_slow_outer_bounds hK hstep_pos hstep_le hKs_big hMW hW_bd
  dsimp only at houter
  have hinner := ap_slow_inner_bound hK hstep_pos hKs_big hLW hW_cont hW_lip hmain.1
  dsimp only at hinner
  let g : ℝ → ℂ := fun t =>
    ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t)
  have hlogp : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.1])
  have hlogm : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * (-t))) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_neg)).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.2])
  have hSp : ContinuousOn S_K (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    continuousOn_finset_sum' (Finset.range K) fun k _ => by
      unfold E
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogp)))
  have hSm : ContinuousOn (fun t => S_K (-t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    continuousOn_finset_sum' (Finset.range K) fun k _ => by
      unfold E
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogm)))
  have hwt_cont : ContinuousOn (fun t : ℝ => ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ))
      (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
    refine Complex.continuous_ofReal.comp_continuousOn
      ((continuous_χ.comp (continuous_const.add continuous_id)).continuousOn.div ?_ ?_)
    · exact (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul
        (continuous_const.sub continuous_id))).continuousOn
    · intro t ht
      exact (Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1]) (by linarith only [ht.2]))).ne'
  have hg_int : IntervalIntegrable g volume (-3 / 8) (3 / 8) :=
    (((hwt_cont.mul hW_cont).mul hSp).mul hSm).intervalIntegrable_of_Icc (by norm_num)
  have hsub1 : IntervalIntegrable g volume (-3 / 8) (-R₀) :=
    hg_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le]))
  have hsub2 : IntervalIntegrable g volume (-R₀) R₀ :=
    hg_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le])
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le]))
  have hsub3 : IntervalIntegrable g volume R₀ (3 / 8) :=
    hg_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le])
      Set.right_mem_uIcc)
  have hsplit : (∫ t in (-3 / 8 : ℝ)..(3 / 8), g t) =
      (∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in (-R₀)..R₀, g t) + (∫ t in R₀..(3 / 8), g t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2,
        intervalIntegral.integral_add_adjacent_intervals (hsub1.trans hsub2) hsub3]
  refine ⟨hmain.2.1, hmain.2.2, ?_⟩
  change ‖(∫ t in (-3 / 8 : ℝ)..(3 / 8), g t) - C0 * (M_int : ℂ)‖ ≤ _
  rw [hsplit, show (∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in (-R₀)..R₀, g t) +
        (∫ t in R₀..(3 / 8), g t) - C0 * (M_int : ℂ) =
      ((∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in R₀..(3 / 8), g t)) +
      ((∫ t in (-R₀)..R₀, g t) - C0 * (M_int : ℂ)) by ring]
  have htri1 := norm_add_le
    ((∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in R₀..(3 / 8), g t))
    ((∫ t in (-R₀)..R₀, g t) - C0 * (M_int : ℂ))
  have htri2 := norm_add_le (∫ t in (-3 / 8 : ℝ)..(-R₀), g t) (∫ t in R₀..(3 / 8), g t)
  linarith only [htri1, htri2, houter.2, houter.1, hinner,
    show (64 / 2000 : ℝ) * M_W * ((K : ℝ) / step) + (64 / 2000 : ℝ) * M_W * ((K : ℝ) / step) +
      (48 * L_W + (1 / 100 : ℝ) * ‖C0‖) * ((K : ℝ) / step) =
      ((128 / 2000 : ℝ) * M_W + 48 * L_W + (1 / 100 : ℝ) * ‖C0‖) * ((K : ℝ) / step) by ring]

end

end Conjectures.TriangleLogSaving.Mbr05Proof
