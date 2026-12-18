import Conjectures.TriangleLogSaving.Mbr04.Mid
import Mathlib.Analysis.Real.Pi.Bounds

namespace Conjectures.TriangleLogSaving.Mbr04Proof

open scoped Classical BigOperators
open MeasureTheory intervalIntegral

noncomputable section

/-! ### Part 4: Lower bound via Arithmetic Progression and Uniform Shift -/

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

lemma ap_geom_tail_bound {N : ℕ} {x₀ Δ t : ℝ}
    (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1 / 16) (ht0 : t ≠ 0) (ht : |t| ≤ 3 / 8) :
    ‖∑ k : Fin N, E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t))‖ ≤ Real.pi / (Δ * |t|) := by
  set φ : ℝ := Δ * Real.log (1 + 2 * t)
  have hlog := abs_log_one_add_two_t ht
  have hφ_lo : Δ * |t| ≤ |φ| := by
    dsimp only [φ]; rw [abs_mul, abs_of_pos hΔpos]
    exact mul_le_mul_of_nonneg_left hlog.1 hΔpos.le
  have hφ_hi : |φ| ≤ Real.pi := by
    dsimp only [φ]; rw [abs_mul, abs_of_pos hΔpos]
    have h1 : Δ * |Real.log (1 + 2 * t)| ≤ (1 / 16) * (8 * (3 / 8)) := by
      have hm := mul_le_mul hΔle (le_trans hlog.2 (show 8 * |t| ≤ 8 * (3 / 8) by linarith))
        (abs_nonneg _) (by norm_num)
      linarith
    linarith [Real.pi_gt_three]
  have hsin_lo : (2 / Real.pi) * (Δ * |t|) ≤ ‖E φ - 1‖ := by
    rw [norm_E_sub_one_eq]
    have hhalf_nn : 0 ≤ |φ| / 2 := by positivity
    have hhalf_le : |φ| / 2 ≤ Real.pi / 2 := by linarith
    have hms := Real.mul_le_sin hhalf_nn hhalf_le
    have habs_sin : |Real.sin (φ / 2)| = Real.sin (|φ| / 2) := by
      rcases le_or_gt 0 φ with h | h
      · have hφ_le_pi : φ ≤ Real.pi := by rwa [abs_of_nonneg h] at hφ_hi
        rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      · have hmφ_le_pi : -φ ≤ Real.pi := by rwa [abs_of_neg h] at hφ_hi
        rw [abs_of_neg h, show (-φ) / 2 = -(φ / 2) by ring, Real.sin_neg]
        have hpos : 0 ≤ Real.sin (-(φ / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hpos
        rw [abs_of_nonpos (by linarith)]
    rw [habs_sin]
    have h1 : (2 / Real.pi) * |φ| ≤ 2 * Real.sin (|φ| / 2) := by linarith
    have h2 : (2 / Real.pi) * (Δ * |t|) ≤ (2 / Real.pi) * |φ| :=
      mul_le_mul_of_nonneg_left hφ_lo (by positivity)
    linarith
  have hfac : (∑ k : Fin N, E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t))) =
      E (x₀ * Real.log (1 + 2 * t)) * ∑ k ∈ Finset.range N, (E φ) ^ k := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => E ((x₀ + (k : ℝ) * Δ) * Real.log (1 + 2 * t)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : (E φ) ^ k = E ((k : ℝ) * φ) := by
      unfold E; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hpow, ← E_add]
    congr 1; dsimp only [φ]; ring
  rw [hfac, norm_mul, norm_E, one_mul]
  have hEne : E φ - 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hsin_lo
    have : 0 < (2 / Real.pi) * (Δ * |t|) := mul_pos (by positivity) (mul_pos hΔpos (abs_pos.mpr ht0))
    linarith
  have hgs : (E φ - 1) * (∑ k ∈ Finset.range N, (E φ) ^ k) = (E φ) ^ N - 1 := by
    have := geom_sum_mul (E φ) N
    linear_combination this
  have hnorm_mul : ‖E φ - 1‖ * ‖∑ k ∈ Finset.range N, (E φ) ^ k‖ ≤ 2 := by
    rw [← norm_mul, hgs]
    have htri := norm_sub_le ((E φ) ^ N) 1
    rw [norm_pow, norm_E, one_pow, norm_one] at htri
    linarith
  have hpos_d : 0 < (2 / Real.pi) * (Δ * |t|) := mul_pos (by positivity) (mul_pos hΔpos (abs_pos.mpr ht0))
  have hpos_E : 0 < ‖E φ - 1‖ := lt_of_lt_of_le hpos_d hsin_lo
  have h1 : ‖∑ k ∈ Finset.range N, (E φ) ^ k‖ ≤ 2 / ‖E φ - 1‖ :=
    (le_div_iff₀ hpos_E).mpr (by linarith)
  have h2 : 2 / ‖E φ - 1‖ ≤ 2 / ((2 / Real.pi) * (Δ * |t|)) :=
    div_le_div_of_nonneg_left (by norm_num) hpos_d hsin_lo
  have h3 : 2 / ((2 / Real.pi) * (Δ * |t|)) = Real.pi / (Δ * |t|) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hdt : Δ * |t| ≠ 0 := (mul_pos hΔpos (abs_pos.mpr ht0)).ne'
    field_simp [hpi, hdt]
  linarith

lemma ap_inner_err_bound {T N : ℕ} {x₀ Δ R₀ : ℝ}
    (hT_big : (10 : ℝ) ^ 45 ≤ (T : ℝ))
    (hΔpos : 0 < Δ)
    (hN_lo : (1 / 2 : ℝ) * ((1 / 10 ^ 12 : ℝ) * (T : ℝ)) ≤ (N : ℝ) * Δ)
    (hx₀_lo : (T : ℝ) ≤ x₀)
    (hx₀_hi : x₀ + (N : ℝ) * Δ ≤ 2 * (T : ℝ))
    (hR₀_def : R₀ = 10000 / ((N : ℝ) * Δ))
    (hR₀_pos : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 8)
    (hg_int : IntervalIntegrable (fun t =>
      ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
        (∑ k : Fin N, E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t))) *
        (∑ k : Fin N, E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * (-t))))) volume (-3 / 8) (3 / 8))
    (hmain_cont : ContinuousOn (fun t =>
      (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) *
        ‖∑ k : Fin N, E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t))‖ ^ 2) (Set.Icc (-R₀) R₀)) :
    let S : ℝ → ℂ := fun t => ∑ k : Fin N, E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t))
    let g : ℝ → ℂ := fun t =>
      ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * S t * S (-t)
    let mainFn : ℝ → ℝ := fun t => (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖S t‖ ^ 2
    ‖(∫ t in (-R₀)..R₀, g t) - ((∫ t in (-R₀)..R₀, mainFn t : ℝ) : ℂ)‖ ≤
      (1 / 1000 : ℝ) * ((N : ℝ) / Δ) := by
  intro S g mainFn
  have h10_45 : (1000 : ℝ) ≤ (10 : ℝ) ^ 45 := by norm_num
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big, h10_45]
  have hND_pos : 0 < (N : ℝ) * Δ := by
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) * ((1 / 10 ^ 12 : ℝ) * (T : ℝ)) := by positivity
    exact lt_of_lt_of_le h1 hN_lo
  rw [← intervalIntegral.integral_ofReal]
  have hint_g_in : IntervalIntegrable g volume (-R₀) R₀ :=
    hg_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le])
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le]))
  have hint_m_in : IntervalIntegrable (fun t => (mainFn t : ℂ)) volume (-R₀) R₀ :=
    (Complex.continuous_ofReal.comp_continuousOn hmain_cont).intervalIntegrable_of_Icc (by linarith only [hR₀_pos])
  rw [← intervalIntegral.integral_sub hint_g_in hint_m_in]
  have hpt_err : ∀ t ∈ Set.uIoc (-R₀) R₀, ‖g t - (mainFn t : ℂ)‖ ≤ 96 * (N : ℝ) ^ 2 * (T : ℝ) * R₀ ^ 2 := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith only [hR₀_pos] : -R₀ ≤ R₀)] at ht
    have htabs : |t| ≤ R₀ := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hχ1 : χ (1 / 2 + t) = 1 :=
      χ_eq_one_of_Icc (by linarith only [ht.1, hR₀_le]) (by linarith only [ht.2, hR₀_le])
    have hwt_pos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
      Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1, hR₀_le]) (by linarith only [ht.2, hR₀_le]))
    have hwt_le : 1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) ≤ 3 := by
      rw [div_le_iff₀ hwt_pos]
      have hge : 1 / 3 ≤ Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith only [ht.1, ht.2, hR₀_le])]
        nlinarith only [ht.1, ht.2, hR₀_le]
      linarith only [hge]
    have hS_bd : ‖S t‖ ≤ (N : ℝ) := by
      dsimp only [S]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      calc
        (∑ k : Fin N, ‖E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t))‖)
          = ∑ _k : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun k _ => norm_E _
        _ = (N : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hconj_diff : ‖S (-t) - starRingEnd ℂ (S t)‖ ≤ 32 * (N : ℝ) * (T : ℝ) * R₀ ^ 2 := by
      dsimp only [S]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k : Fin N,
          ‖E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * (-t))) -
            starRingEnd ℂ (E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t)))‖ ≤
          32 * (T : ℝ) * R₀ ^ 2 := by
        intro k
        rw [← E_neg]
        refine (norm_E_sub_E_le _ _).trans ?_
        have hlog_eq : Real.log (1 + 2 * (-t)) - -(Real.log (1 + 2 * t)) = Real.log (1 - 4 * t ^ 2) := by
          rw [sub_neg_eq_add, ← Real.log_mul (by linarith only [ht.2, hR₀_le]) (by linarith only [ht.1, hR₀_le])]
          congr 1; ring
        rw [show (x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * (-t)) -
              -((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t)) =
            (x₀ + (k.val : ℝ) * Δ) * (Real.log (1 + 2 * (-t)) - -(Real.log (1 + 2 * t))) by ring,
            hlog_eq, abs_mul]
        have hxk_nn : 0 ≤ x₀ + (k.val : ℝ) * Δ := by
          linarith only [hx₀_lo, hTpos, mul_nonneg (Nat.cast_nonneg k.val) hΔpos.le]
        have hxk_le : x₀ + (k.val : ℝ) * Δ ≤ 2 * (T : ℝ) := by
          have hk : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt.le
          have h1 := mul_le_mul_of_nonneg_right hk hΔpos.le
          linarith only [h1, hx₀_hi]
        rw [abs_of_nonneg hxk_nn]
        have hlog_bd := abs_log_one_sub_four_sq (le_trans htabs (by linarith only [hR₀_le]))
        have htsq : t ^ 2 ≤ R₀ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg t) htabs 2
          rwa [sq_abs] at this
        have hmul := mul_le_mul hxk_le (le_trans hlog_bd (show 16 * t ^ 2 ≤ 16 * R₀ ^ 2 by linarith only [htsq]))
          (abs_nonneg _) (by positivity)
        linarith only [hmul, show 2 * (T : ℝ) * (16 * R₀ ^ 2) = 32 * (T : ℝ) * R₀ ^ 2 by ring]
      calc
        (∑ k : Fin N, ‖E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * (-t))) -
            starRingEnd ℂ (E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t)))‖)
          ≤ ∑ _k : Fin N, (32 * (T : ℝ) * R₀ ^ 2) := Finset.sum_le_sum fun k _ => hterm k
        _ = (N : ℝ) * (32 * (T : ℝ) * R₀ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 32 * (N : ℝ) * (T : ℝ) * R₀ ^ 2 := by ring
    have hmain_rew : (mainFn t : ℂ) =
        ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * S t * starRingEnd ℂ (S t) := by
      dsimp only [mainFn]
      rw [Complex.ofReal_mul, mul_assoc]
      congr 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    dsimp only [g]
    rw [hχ1, hmain_rew]
    rw [show ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * S t * S (-t) -
          ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * S t * starRingEnd ℂ (S t) =
        ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * S t * (S (-t) - starRingEnd ℂ (S t)) by ring]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hwt_pos)]
    have hm1 := mul_le_mul hwt_le hS_bd (norm_nonneg _) (by norm_num)
    have hm2 := mul_le_mul hm1 hconj_diff (norm_nonneg _) (by positivity)
    linarith only [hm2, show 3 * (N : ℝ) * (32 * (N : ℝ) * (T : ℝ) * R₀ ^ 2) =
      96 * (N : ℝ) ^ 2 * (T : ℝ) * R₀ ^ 2 by ring]
  have hnorm_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt_err
  have hlen : |R₀ - (-R₀)| = 2 * R₀ := by rw [show R₀ - -R₀ = 2 * R₀ by ring, abs_of_pos (by positivity)]
  rw [hlen] at hnorm_bd
  have hR3 : 96 * (N : ℝ) ^ 2 * (T : ℝ) * R₀ ^ 2 * (2 * R₀) =
      (192 * (10 : ℝ) ^ 12 * (T : ℝ) / ((N : ℝ) * Δ) ^ 2) * ((N : ℝ) / Δ) := by
    rw [hR₀_def]
    field_simp [hND_pos.ne', hΔpos.ne']
    ring
  have hcoeff : 192 * (10 : ℝ) ^ 12 * (T : ℝ) / ((N : ℝ) * Δ) ^ 2 ≤ 1 / 1000 := by
    rw [div_le_iff₀ (pow_pos hND_pos 2)]
    have hND2 : ((1 / 2 : ℝ) * ((1 / 10 ^ 12 : ℝ) * (T : ℝ))) ^ 2 ≤ ((N : ℝ) * Δ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hN_lo 2
    have hnum : 192 * (10 : ℝ) ^ 12 * (T : ℝ) ≤ (1 / 1000 : ℝ) * ((1 / 2 : ℝ) * ((1 / 10 ^ 12 : ℝ) * (T : ℝ))) ^ 2 := by
      have hrew : (1 / 1000 : ℝ) * ((1 / 2 : ℝ) * ((1 / 10 ^ 12 : ℝ) * (T : ℝ))) ^ 2 =
          ((T : ℝ) / (4 * (10 : ℝ) ^ 27)) * (T : ℝ) := by ring
      rw [hrew]
      have hT1 : 192 * (10 : ℝ) ^ 12 ≤ (T : ℝ) / (4 * (10 : ℝ) ^ 27) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [hT_big, show (192 * (10 : ℝ) ^ 12) * (4 * (10 : ℝ) ^ 27) ≤ (10 : ℝ) ^ 45 by norm_num]
      exact mul_le_mul_of_nonneg_right hT1 hTpos.le
    have hmul2 := mul_le_mul_of_nonneg_left hND2 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    exact hnum.trans hmul2
  have hmul := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (N : ℝ) / Δ)
  linarith only [hnorm_bd, hR3, hmul]

lemma ap_main_integral_bounds {T N : ℕ} {x₀ Δ : ℝ}
    (hT_big : (10 : ℝ) ^ 45 ≤ (T : ℝ))
    (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1 / 16)
    (hN_lo : (1 / 2 : ℝ) * ((1 / 10 ^ 12 : ℝ) * (T : ℝ)) ≤ (N : ℝ) * Δ)
    (_hN_hi : (N : ℝ) * Δ ≤ (1 / 10 ^ 12 : ℝ) * (T : ℝ))
    (hx₀_lo : (T : ℝ) ≤ x₀)
    (hx₀_hi : x₀ + (N : ℝ) * Δ ≤ 2 * (T : ℝ)) :
    let S : ℝ → ℂ := fun t => ∑ k : Fin N, E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t))
    let Z : ℂ := ∫ t in (-3 / 8 : ℝ)..(3 / 8),
      ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * S t * S (-t)
    (8 / 100 : ℝ) * ((N : ℝ) / Δ) ≤ Z.re ∧ |Z.im| ≤ (16 / 1000 : ℝ) * ((N : ℝ) / Δ) := by
  intro S Z
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big]
  have hND_pos : 0 < (N : ℝ) * Δ := by linarith
  have hNpos : 0 < (N : ℝ) := by
    by_contra h; push Not at h
    have : (N : ℝ) * Δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hΔpos.le
    linarith
  set R₀ : ℝ := 10000 / ((N : ℝ) * Δ)
  set r₀ : ℝ := 1 / (10 * (N : ℝ) * Δ)
  have hR₀_pos : 0 < R₀ := by positivity
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt_R₀ : r₀ < R₀ := by
    dsimp only [r₀, R₀]
    rw [div_lt_div_iff₀ (by positivity) hND_pos]
    nlinarith
  have hR₀_le : R₀ ≤ 1 / 8 := by
    dsimp only [R₀]
    rw [div_le_iff₀ hND_pos]
    linarith
  let g : ℝ → ℂ := fun t =>
    ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * S t * S (-t)
  have hg_cont : ContinuousOn g (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
    have hlogp : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
      Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun t ht => ne_of_gt (by linarith [ht.1])
    have hlogm : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * (-t))) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
      Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_neg)).continuousOn
        fun t ht => ne_of_gt (by linarith [ht.2])
    have hSp : ContinuousOn S (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
      refine continuousOn_finset_sum' Finset.univ fun k _ => ?_
      unfold E
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogp)))
    have hSm : ContinuousOn (fun t => S (-t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
      refine continuousOn_finset_sum' Finset.univ fun k _ => ?_
      unfold E
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogm)))
    have hwt : ContinuousOn (fun t : ℝ => ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ))
        (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
      refine Complex.continuous_ofReal.comp_continuousOn
        ((continuous_χ.comp (continuous_const.add continuous_id)).continuousOn.div ?_ ?_)
      · exact (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul
          (continuous_const.sub continuous_id))).continuousOn
      · intro t ht
        exact (Real.sqrt_pos.mpr (mul_pos (by linarith [ht.1]) (by linarith [ht.2]))).ne'
    exact (hwt.mul hSp).mul hSm
  have hg_int : IntervalIntegrable g volume (-3 / 8) (3 / 8) :=
    hg_cont.intervalIntegrable_of_Icc (by norm_num)
  have hZ_split : Z = (∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in (-R₀)..R₀, g t) +
      (∫ t in R₀..(3 / 8), g t) := by
    have h1 : IntervalIntegrable g volume (-3 / 8) (-R₀) :=
      hg_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith))
    have h2 : IntervalIntegrable g volume (-R₀) R₀ :=
      hg_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith)
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith))
    have h3 : IntervalIntegrable g volume R₀ (3 / 8) :=
      hg_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith) Set.right_mem_uIcc)
    dsimp only [Z]
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
        intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
  -- Bound norm of g on outer regions R₀ ≤ |t| ≤ 3/8
  have hg_outer_pt : ∀ t : ℝ, R₀ ≤ |t| → |t| ≤ 3 / 8 →
      ‖g t‖ ≤ (64 / Δ ^ 2) * t ^ (-(2 : ℝ)) := by
    intro t htlo hthi
    have htne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at htlo; linarith
    dsimp only [g]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hwt : |χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))| ≤ 4 := by
      have hlo := (abs_le.mp hthi).1
      have hhi := (abs_le.mp hthi).2
      have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
        Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
      have hge : 1 / 4 ≤ Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith)]
        nlinarith
      rw [abs_div, abs_of_pos hpos, abs_of_nonneg (χ_bounds _).1, div_le_iff₀ hpos]
      linarith [(χ_bounds (1 / 2 + t)).2]
    have hSp := ap_geom_tail_bound (N := N) (x₀ := x₀) hΔpos hΔle htne hthi
    have hSm := ap_geom_tail_bound (N := N) (x₀ := x₀) hΔpos hΔle (neg_ne_zero.mpr htne) (by rwa [abs_neg])
    rw [abs_neg] at hSm
    have hprod := mul_le_mul hSp hSm (norm_nonneg _) (by positivity)
    have hmul := mul_le_mul hwt hprod (by positivity) (by norm_num)
    have hpi4 : Real.pi ^ 2 ≤ 16 := by
      have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
      linarith [show (4 : ℝ) ^ 2 = 16 by norm_num]
    have ht2 : t ^ (-(2 : ℝ)) = 1 / t ^ 2 := by
      rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, one_div]
      ring
    rw [ht2]
    have hsq_abs : |t| ^ 2 = t ^ 2 := sq_abs t
    have hrew1 : 4 * (Real.pi / (Δ * |t|) * (Real.pi / (Δ * |t|))) =
        4 * Real.pi ^ 2 / (Δ ^ 2 * t ^ 2) := by
      rw [show Real.pi / (Δ * |t|) * (Real.pi / (Δ * |t|)) = Real.pi ^ 2 / (Δ ^ 2 * |t| ^ 2) by ring,
          hsq_abs]; ring
    have hrew2 : 64 / Δ ^ 2 * (1 / t ^ 2) = 64 / (Δ ^ 2 * t ^ 2) := by ring
    rw [hrew1] at hmul
    rw [hrew2, mul_assoc]
    have hle : 4 * Real.pi ^ 2 / (Δ ^ 2 * t ^ 2) ≤ 64 / (Δ ^ 2 * t ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact hmul.trans hle
  have houter_pos : ‖∫ t in R₀..(3 / 8), g t‖ ≤ (64 / 10000 : ℝ) * ((N : ℝ) / Δ) := by
    have hint_dom : IntervalIntegrable (fun t : ℝ => (64 / Δ ^ 2) * t ^ (-(2 : ℝ))) volume R₀ (3 / 8) :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr fun h => by
        rw [Set.uIcc_of_le (by linarith : R₀ ≤ 3 / 8)] at h; linarith [h.1])).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith : R₀ ≤ 3 / 8)
      (Filter.Eventually.of_forall fun t ht => by
        have ht_pos : 0 < t := lt_trans hR₀_pos ht.1
        exact hg_outer_pt t (by rw [abs_of_pos ht_pos]; exact ht.1.le)
          (by rw [abs_of_pos ht_pos]; exact ht.2)) hint_dom).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, fun h => by
      rw [Set.uIcc_of_le (by linarith : R₀ ≤ 3 / 8)] at h; linarith [h.1]⟩)]
    have h1 : (-(2 : ℝ) + 1) = -1 := by norm_num
    rw [h1, Real.rpow_neg_one, Real.rpow_neg_one]
    have hpos38 : (0 : ℝ) ≤ (3 / 8 : ℝ)⁻¹ := by norm_num
    have hinvR : R₀⁻¹ = (N : ℝ) * Δ / 10000 := by dsimp only [R₀]; field_simp [hND_pos.ne']
    rw [hinvR]
    have hle1 : ((3 / 8 : ℝ)⁻¹ - (N : ℝ) * Δ / 10000) / (-1 : ℝ) ≤ (N : ℝ) * Δ / 10000 := by linarith
    have hm := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 64 / Δ ^ 2)
    have hsimp : 64 / Δ ^ 2 * ((N : ℝ) * Δ / 10000) = (64 / 10000 : ℝ) * ((N : ℝ) / Δ) := by
      field_simp [hΔpos.ne']
    linarith
  have houter_neg : ‖∫ t in (-3 / 8 : ℝ)..(-R₀), g t‖ ≤ (64 / 10000 : ℝ) * ((N : ℝ) / Δ) := by
    have hsub := intervalIntegral.integral_comp_neg g (a := R₀) (b := 3 / 8)
    rw [show (-3 / 8 : ℝ) = -(3 / 8) by norm_num, ← hsub]
    have hint_dom : IntervalIntegrable (fun t : ℝ => (64 / Δ ^ 2) * t ^ (-(2 : ℝ))) volume R₀ (3 / 8) :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr fun h => by
        rw [Set.uIcc_of_le (by linarith : R₀ ≤ 3 / 8)] at h; linarith [h.1])).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith : R₀ ≤ 3 / 8)
      (Filter.Eventually.of_forall fun t ht => by
        have ht_pos : 0 < t := lt_trans hR₀_pos ht.1
        have := hg_outer_pt (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht.1.le)
          (by rw [abs_neg, abs_of_pos ht_pos]; exact ht.2)
        have hsq : (-t) ^ (-(2 : ℝ)) = t ^ (-(2 : ℝ)) := by
          rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast,
              zpow_neg, zpow_neg, zpow_two, zpow_two, neg_mul_neg]
        rwa [hsq] at this) hint_dom).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, fun h => by
      rw [Set.uIcc_of_le (by linarith : R₀ ≤ 3 / 8)] at h; linarith [h.1]⟩)]
    have h1 : (-(2 : ℝ) + 1) = -1 := by norm_num
    rw [h1, Real.rpow_neg_one, Real.rpow_neg_one]
    have hpos38 : (0 : ℝ) ≤ (3 / 8 : ℝ)⁻¹ := by norm_num
    have hinvR : R₀⁻¹ = (N : ℝ) * Δ / 10000 := by dsimp only [R₀]; field_simp [hND_pos.ne']
    rw [hinvR]
    have hle1 : ((3 / 8 : ℝ)⁻¹ - (N : ℝ) * Δ / 10000) / (-1 : ℝ) ≤ (N : ℝ) * Δ / 10000 := by linarith
    have hm := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 64 / Δ ^ 2)
    have hsimp : 64 / Δ ^ 2 * ((N : ℝ) * Δ / 10000) = (64 / 10000 : ℝ) * ((N : ℝ) / Δ) := by
      field_simp [hΔpos.ne']
    linarith
  -- Inner region [-R₀, R₀]: compare g t to real nonneg (1 / √((1/2+t)(1/2-t))) * ‖S t‖^2
  let mainFn : ℝ → ℝ := fun t => (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖S t‖ ^ 2
  have hmain_cont : ContinuousOn mainFn (Set.Icc (-R₀) R₀) := by
    have hlogp : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * t)) (Set.Icc (-R₀) R₀) :=
      Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun t ht => ne_of_gt (by linarith [ht.1])
    have hSp : ContinuousOn S (Set.Icc (-R₀) R₀) := by
      refine continuousOn_finset_sum' Finset.univ fun k _ => ?_
      unfold E
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogp)))
    have hwt : ContinuousOn (fun t : ℝ => 1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) (Set.Icc (-R₀) R₀) :=
      continuousOn_const.div (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul
        (continuous_const.sub continuous_id))).continuousOn
        fun t ht => (Real.sqrt_pos.mpr (mul_pos (by linarith [ht.1]) (by linarith [ht.2]))).ne'
    exact hwt.mul ((hSp.norm).pow 2)
  have hinner_err : ‖(∫ t in (-R₀)..R₀, g t) - ((∫ t in (-R₀)..R₀, mainFn t : ℝ) : ℂ)‖ ≤
      (1 / 1000 : ℝ) * ((N : ℝ) / Δ) :=
    ap_inner_err_bound hT_big hΔpos hN_lo hx₀_lo hx₀_hi rfl hR₀_pos hR₀_le hg_int hmain_cont
  -- Lower bound main integral by restricting to [-r₀, r₀]
  have hmain_lo : (1 / 10 : ℝ) * ((N : ℝ) / Δ) ≤ ∫ t in (-R₀)..R₀, mainFn t := by
    have hhint : IntervalIntegrable mainFn volume (-R₀) R₀ :=
      hmain_cont.intervalIntegrable_of_Icc (by linarith : -R₀ ≤ R₀)
    have hsub1 : IntervalIntegrable mainFn volume (-R₀) (-r₀) :=
      hhint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith))
    have hsub2 : IntervalIntegrable mainFn volume (-r₀) r₀ :=
      hhint.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith)
        (by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith))
    have hsub3 : IntervalIntegrable mainFn volume r₀ R₀ :=
      hhint.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith) Set.right_mem_uIcc)
    have hsplit : (∫ t in (-R₀)..R₀, mainFn t) =
        (∫ t in (-R₀)..(-r₀), mainFn t) + (∫ t in (-r₀)..r₀, mainFn t) + (∫ t in r₀..R₀, mainFn t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2,
          intervalIntegral.integral_add_adjacent_intervals (hsub1.trans hsub2) hsub3]
    have hnn1 : 0 ≤ ∫ t in (-R₀)..(-r₀), mainFn t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hnn3 : 0 ≤ ∫ t in r₀..R₀, mainFn t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hpt_lo : ∀ t ∈ Set.Icc (-r₀) r₀, (1 / 2 : ℝ) * (N : ℝ) ^ 2 ≤ mainFn t := by
      intro t ht
      have htabs : |t| ≤ r₀ := abs_le.mpr ht
      have hlog := abs_log_one_add_two_t (le_trans htabs (show r₀ ≤ 3 / 8 by linarith only [hr₀_lt_R₀, hR₀_le]))
      have hS_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ‖S t‖ := by
        have hfac : S t = E (x₀ * Real.log (1 + 2 * t)) *
            ∑ k : Fin N, E ((k.val : ℝ) * Δ * Real.log (1 + 2 * t)) := by
          dsimp only [S]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← E_add]; congr 1; ring
        rw [hfac, norm_mul, norm_E, one_mul]
        refine le_trans ?_ (Complex.re_le_norm _)
        rw [Complex.re_sum]
        calc
          (1 / 2 : ℝ) * (N : ℝ) = ∑ _k : Fin N, (1 / 2 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ k : Fin N, (E ((k.val : ℝ) * Δ * Real.log (1 + 2 * t))).re := by
            refine Finset.sum_le_sum fun k _ => ?_
            unfold E
            rw [mul_comm, Complex.exp_ofReal_mul_I_re]
            have harg : |(k.val : ℝ) * Δ * Real.log (1 + 2 * t)| ≤ 4 / 5 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k.val), abs_of_pos hΔpos]
              have hk : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt.le
              have h1 : (k.val : ℝ) * Δ * |Real.log (1 + 2 * t)| ≤ ((N : ℝ) * Δ) * (8 * r₀) := by
                have hm1 : (k.val : ℝ) * Δ ≤ (N : ℝ) * Δ := mul_le_mul_of_nonneg_right hk hΔpos.le
                have hm2 : |Real.log (1 + 2 * t)| ≤ 8 * r₀ := by linarith only [hlog.2, htabs]
                exact mul_le_mul hm1 hm2 (abs_nonneg _) hND_pos.le
              have h2 : ((N : ℝ) * Δ) * (8 * r₀) = 4 / 5 := by
                dsimp only [r₀]; field_simp [hND_pos.ne']; norm_num
              linarith only [h1, h2]
            have hsq : ((k.val : ℝ) * Δ * Real.log (1 + 2 * t)) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg _) harg 2
              rwa [sq_abs] at this
            linarith only [one_sub_sq_div_two_le_cos ((k.val : ℝ) * Δ * Real.log (1 + 2 * t)), hsq]
      have hwt_ge : (2 : ℝ) ≤ 1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
        have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
          Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1, hr₀_lt_R₀, hR₀_le])
            (by linarith only [ht.2, hr₀_lt_R₀, hR₀_le]))
        rw [le_div_iff₀ hpos]
        have hle : Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) ≤ 1 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]
          nlinarith only [sq_nonneg t]
        linarith only [hle]
      dsimp only [mainFn]
      have hsq := pow_le_pow_left₀ (by positivity) hS_ge 2
      have hmul := mul_le_mul hwt_ge hsq (by positivity) (by norm_num)
      linarith only [hmul, show 2 * ((1 / 2 : ℝ) * (N : ℝ)) ^ 2 = (1 / 2 : ℝ) * (N : ℝ) ^ 2 by ring]
    have hmid_lo : (1 / 10 : ℝ) * ((N : ℝ) / Δ) ≤ ∫ t in (-r₀)..r₀, mainFn t := by
      have hm := intervalIntegral.integral_mono_on (by linarith : -r₀ ≤ r₀)
        intervalIntegrable_const hsub2 hpt_lo
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have hcalc : (r₀ - -r₀) * (1 / 2 * (N : ℝ) ^ 2) = (1 / 10 : ℝ) * ((N : ℝ) / Δ) := by
        dsimp only [r₀]; field_simp [hND_pos.ne', hΔpos.ne']; ring
      linarith
    linarith
  -- Combine outer + inner error + main real integral
  have hZ_diff : ‖Z - ((∫ t in (-R₀)..R₀, mainFn t : ℝ) : ℂ)‖ ≤ (14 / 1000 : ℝ) * ((N : ℝ) / Δ) := by
    rw [hZ_split, show (∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in (-R₀)..R₀, g t) +
          (∫ t in R₀..(3 / 8), g t) - ((∫ t in (-R₀)..R₀, mainFn t : ℝ) : ℂ) =
        ((∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in R₀..(3 / 8), g t)) +
        ((∫ t in (-R₀)..R₀, g t) - ((∫ t in (-R₀)..R₀, mainFn t : ℝ) : ℂ)) by ring]
    have htri1 := norm_add_le
        ((∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in R₀..(3 / 8), g t))
        ((∫ t in (-R₀)..R₀, g t) - ((∫ t in (-R₀)..R₀, mainFn t : ℝ) : ℂ))
    have htri2 := norm_add_le (∫ t in (-3 / 8 : ℝ)..(-R₀), g t) (∫ t in R₀..(3 / 8), g t)
    linarith [show (64 / 10000 : ℝ) * ((N : ℝ) / Δ) + (64 / 10000 : ℝ) * ((N : ℝ) / Δ) +
      (1 / 1000 : ℝ) * ((N : ℝ) / Δ) = (138 / 10000 : ℝ) * ((N : ℝ) / Δ) by ring,
      show (0 : ℝ) ≤ (N : ℝ) / Δ by positivity]
  have hre_diff : |Z.re - ∫ t in (-R₀)..R₀, mainFn t| ≤ (14 / 1000 : ℝ) * ((N : ℝ) / Δ) := by
    have h1 := Complex.abs_re_le_norm (Z - ((∫ t in (-R₀)..R₀, mainFn t : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    exact h1.trans hZ_diff
  have him_diff : |Z.im| ≤ (14 / 1000 : ℝ) * ((N : ℝ) / Δ) := by
    have h1 := Complex.abs_im_le_norm (Z - ((∫ t in (-R₀)..R₀, mainFn t : ℝ) : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    exact h1.trans hZ_diff
  constructor
  · linarith [(abs_le.mp hre_diff).1, show (0 : ℝ) ≤ (N : ℝ) / Δ by positivity]
  · linarith [show (0 : ℝ) ≤ (N : ℝ) / Δ by positivity]

lemma mbr04_lower_res {T N : ℕ} {x₀ Δ h h' θ : ℝ}
    (hT_big : (10 : ℝ) ^ 45 ≤ (T : ℝ))
    (hL_ge : (65 : ℝ) ≤ Real.log (T : ℝ))
    (hh : 0 < h) (hh'def : h' = h / 20)
    (hΔpos : 0 < Δ) (hΔle16 : Δ ≤ 1 / 16)
    (hΔ_lo : 2 * Real.pi / (3 * Real.log (T : ℝ)) ≤ Δ)
    (hND_pos : 0 < (N : ℝ) * Δ) :
    let L := Real.log (T : ℝ)
    let D0 : ℂ := 1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I
    let S : ℝ → ℂ := fun t => ∑ k : Fin N, E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t))
    ‖(E θ / D0) * ∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
          (E (h' * Real.log (1 - 4 * t ^ 2)) - 1) * (S t * S (-t))‖ ≤
      (1 / 10 ^ 25 : ℝ) * h * L ^ 3 := by
  intro L D0 S
  have h10_45 : (1000 : ℝ) ≤ (10 : ℝ) ^ 45 := by norm_num
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big, h10_45]
  have hh'pos : 0 < h' := by rw [hh'def]; positivity
  have hD0_ge : 3 * (T : ℝ) ≤ ‖D0‖ := by
    have h := norm_one_add_mul_I_ge (3 * (T : ℝ))
    rw [abs_of_nonneg (by positivity)] at h; exact h
  rw [norm_mul, norm_div, norm_E]
  have hinv : 1 / ‖D0‖ ≤ 1 / (3 * (T : ℝ)) := one_div_le_one_div_of_le (by positivity) hD0_ge
  have hpt : ∀ t ∈ Set.uIoc (-3 / 8 : ℝ) (3 / 8),
      ‖((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
        (E (h' * Real.log (1 - 4 * t ^ 2)) - 1) * (S t * S (-t))‖ ≤ 1024 * h' / Δ ^ 2 := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)] at ht
    have htabs : |t| ≤ 3 / 8 := abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hwt : |χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))| ≤ 4 := by
      have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
        Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1]) (by linarith only [ht.2]))
      have hge : 1 / 4 ≤ Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith only [ht.1, ht.2])]; nlinarith only [ht.1, ht.2]
      rw [abs_div, abs_of_pos hpos, abs_of_nonneg (χ_bounds _).1, div_le_iff₀ hpos]
      linarith only [(χ_bounds (1 / 2 + t)).2, hge]
    have hph : ‖E (h' * Real.log (1 - 4 * t ^ 2)) - 1‖ ≤ 16 * h' * t ^ 2 := by
      refine (norm_E_sub_one_le _).trans ?_
      rw [abs_mul, abs_of_pos hh'pos]
      have hm := mul_le_mul_of_nonneg_left (abs_log_one_sub_four_sq htabs) hh'pos.le
      linarith only [hm, show h' * (16 * t ^ 2) = 16 * h' * t ^ 2 by ring]
    by_cases ht_sm : |t| ≤ 1 / ((N : ℝ) * Δ)
    · have hS_bd : ∀ s : ℝ, ‖S s‖ ≤ (N : ℝ) := fun s => by
        dsimp only [S]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        calc
          (∑ k : Fin N, ‖E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * s))‖)
            = ∑ _k : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_E _
          _ = (N : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have htsq : t ^ 2 ≤ 1 / ((N : ℝ) * Δ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg t) ht_sm 2
        rwa [sq_abs, div_pow, one_pow] at this
      have h1 : ‖E (h' * Real.log (1 - 4 * t ^ 2)) - 1‖ * (‖S t‖ * ‖S (-t)‖) ≤ 16 * h' / Δ ^ 2 := by
        have hS2 : ‖S t‖ * ‖S (-t)‖ ≤ (N : ℝ) ^ 2 := by
          have := mul_le_mul (hS_bd t) (hS_bd (-t)) (norm_nonneg _) (Nat.cast_nonneg N)
          linarith only [this, show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
        have hph2 : ‖E (h' * Real.log (1 - 4 * t ^ 2)) - 1‖ ≤ 16 * h' * (1 / ((N : ℝ) * Δ) ^ 2) :=
          hph.trans (mul_le_mul_of_nonneg_left htsq (by positivity))
        have hm := mul_le_mul hph2 hS2 (by positivity) (by positivity)
        have hc : 16 * h' * (1 / ((N : ℝ) * Δ) ^ 2) * (N : ℝ) ^ 2 = 16 * h' / Δ ^ 2 := by
          have hN_ne : (N : ℝ) ≠ 0 := by intro h0; rw [h0, zero_mul] at hND_pos; exact lt_irrefl 0 hND_pos
          field_simp [hN_ne, hΔpos.ne']
        exact hm.trans_eq hc
      have hm2 := mul_le_mul hwt h1 (by positivity) (by norm_num)
      have hnn : 0 ≤ h' / Δ ^ 2 := by positivity
      rw [mul_assoc]
      exact hm2.trans (by linarith only [hnn, show 4 * (16 * h' / Δ ^ 2) = 64 * (h' / Δ ^ 2) by ring,
        show 1024 * h' / Δ ^ 2 = 1024 * (h' / Δ ^ 2) by ring])
    · push Not at ht_sm
      have htne : t ≠ 0 := by
        intro h0; rw [h0, abs_zero] at ht_sm
        have hpos : 0 < 1 / ((N : ℝ) * Δ) := one_div_pos.mpr hND_pos
        linarith only [ht_sm, hpos]
      have hSp := ap_geom_tail_bound (N := N) (x₀ := x₀) hΔpos hΔle16 htne htabs
      have hSm := ap_geom_tail_bound (N := N) (x₀ := x₀) hΔpos hΔle16 (neg_ne_zero.mpr htne) (by rwa [abs_neg])
      rw [abs_neg] at hSm
      have hS2 := mul_le_mul hSp hSm (norm_nonneg _) (by positivity)
      have hpi4 : Real.pi ^ 2 ≤ 16 := by
        have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
        linarith only [this, show (4 : ℝ) ^ 2 = 16 by norm_num]
      have h1 : ‖E (h' * Real.log (1 - 4 * t ^ 2)) - 1‖ * (‖S t‖ * ‖S (-t)‖) ≤ 256 * h' / Δ ^ 2 := by
        have hm := mul_le_mul hph hS2 (by positivity) (by positivity)
        have hc : 16 * h' * t ^ 2 * (Real.pi / (Δ * |t|) * (Real.pi / (Δ * |t|))) =
            16 * Real.pi ^ 2 * h' / Δ ^ 2 := by
          have ht2_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 htne
          rw [show Real.pi / (Δ * |t|) * (Real.pi / (Δ * |t|)) = Real.pi ^ 2 / (Δ ^ 2 * |t| ^ 2) by ring, sq_abs]
          field_simp [hΔpos.ne', ht2_ne]
        have hle : 16 * Real.pi ^ 2 * h' / Δ ^ 2 ≤ 256 * h' / Δ ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith only [hpi4, hh'pos]) (by positivity)
        linarith only [hm, hc, hle]
      have hm2 := mul_le_mul hwt h1 (by positivity) (by norm_num)
      rw [mul_assoc]
      exact hm2.trans_eq (by ring)
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hlen : |(3 / 8 : ℝ) - (-3 / 8)| ≤ 1 := by norm_num
  have hint_le : ‖∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
          (E (h' * Real.log (1 - 4 * t ^ 2)) - 1) * (S t * S (-t))‖ ≤ 1024 * h' / Δ ^ 2 := by
    have hnn : 0 ≤ 1024 * h' / Δ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlen hnn
    linarith only [hint_bd, hmul]
  have hm := mul_le_mul hinv hint_le (norm_nonneg _) (by positivity)
  have hinvΔ : 1 / Δ ≤ L := by
    rw [div_le_iff₀ hΔpos]
    have h1 : 1 ≤ L * (2 * Real.pi / (3 * L)) := by
      have hc : L * (2 * Real.pi / (3 * L)) = 2 * Real.pi / 3 := by
        field_simp [(by linarith only [hL_ge] : L ≠ 0)]
      rw [hc]; linarith only [Real.pi_gt_three]
    exact h1.trans (mul_le_mul_of_nonneg_left hΔ_lo (by linarith only [hL_ge]))
  have hinvΔ2 : 1 / Δ ^ 2 ≤ L ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hinvΔ 2
    rwa [div_pow, one_pow] at this
  have h1 : 1 / (3 * (T : ℝ)) * (1024 * h' / Δ ^ 2) ≤ (20 / (T : ℝ)) * h * L ^ 2 := by
    have h2 : 1024 * h' / Δ ^ 2 ≤ 60 * h * L ^ 2 := by
      rw [hh'def]
      have hm1 := mul_le_mul_of_nonneg_left hinvΔ2 (by positivity : 0 ≤ 1024 * (h / 20))
      linarith only [hm1, show 1024 * (h / 20) * (1 / Δ ^ 2) = 1024 * (h / 20) / Δ ^ 2 by ring,
                show 0 ≤ h * L ^ 2 by positivity]
    have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (3 * (T : ℝ)))
    linarith only [hm2, show 1 / (3 * (T : ℝ)) * (60 * h * L ^ 2) = (20 / (T : ℝ)) * h * L ^ 2 by ring]
  have h2 : (20 / (T : ℝ)) * h * L ^ 2 ≤ (1 / 10 ^ 25 : ℝ) * h * L ^ 3 := by
    have h20 : 20 / (T : ℝ) ≤ (1 / 10 ^ 25 : ℝ) * L := by
      rw [div_le_iff₀ hTpos]
      have hm1 := mul_le_mul hL_ge hT_big (by positivity) (by linarith only [hL_ge])
      have hm2 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ (1 / 10 ^ 25 : ℝ))
      have hnum : (20 : ℝ) ≤ (1 / 10 ^ 25 : ℝ) * (65 * (10 : ℝ) ^ 45) := by norm_num
      linarith only [hm2, hnum, show (1 / 10 ^ 25 : ℝ) * (L * (T : ℝ)) = (1 / 10 ^ 25 : ℝ) * L * (T : ℝ) by ring]
    have hm3 := mul_le_mul_of_nonneg_right h20 (by positivity : 0 ≤ h * L ^ 2)
    linarith only [hm3, show (1 / 10 ^ 25 : ℝ) * L * (h * L ^ 2) = (1 / 10 ^ 25 : ℝ) * h * L ^ 3 by ring,
      show 20 / (T : ℝ) * (h * L ^ 2) = 20 / (T : ℝ) * h * L ^ 2 by ring]
  exact hm.trans (h1.trans h2)

lemma mbr04_lower_lead {T N : ℕ} {Δ δ h ω : ℝ} {Z : ℂ}
    (hT100 : 100 ≤ T)
    (hL_ge : (65 : ℝ) ≤ Real.log (T : ℝ))
    (hh : 0 < h) (hhL : h ≤ 1 / Real.log (T : ℝ))
    (hω_lo : 2 * Real.log (T : ℝ) ≤ ω) (hω_hi : ω ≤ 3 * Real.log (T : ℝ))
    (hΔpos : 0 < Δ) (hΔ_hi : Δ ≤ Real.pi / Real.log (T : ℝ))
    (hδ_def : δ = 1 / 10 ^ 12)
    (hND_lo : (1 / 2 : ℝ) * (δ * (T : ℝ)) ≤ (N : ℝ) * Δ)
    (hZ_bd : (8 / 100 : ℝ) * ((N : ℝ) / Δ) ≤ Z.re ∧ |Z.im| ≤ (16 / 1000 : ℝ) * ((N : ℝ) / Δ)) :
    let L := Real.log (T : ℝ)
    let D0 : ℂ := 1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I
    let θ : ℝ := 2 * (h / 20) * ω
    (6 / 10 ^ 18 : ℝ) * h * L ^ 3 ≤ (((E θ - 1) / D0) * Z).re := by
  intro L D0 θ
  have hT100_r : (100 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT100
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT100_r]
  have hδpos : 0 < δ := by rw [hδ_def]; positivity
  have hω_pos : 0 < ω := by linarith only [hL_ge, hω_lo]
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lo : (1 / 5 : ℝ) * h * L ≤ θ := by
    dsimp only [θ]
    have hm := mul_le_mul_of_nonneg_left hω_lo (by positivity : 0 ≤ 2 * (h / 20))
    linarith only [hm, show 2 * (h / 20) * (2 * L) = (1 / 5 : ℝ) * h * L by ring]
  have hθ_hi : θ ≤ 3 / 10 := by
    dsimp only [θ]
    have h1 : h * L ≤ 1 := (le_div_iff₀ (by linarith only [hL_ge])).mp hhL
    have hm := mul_le_mul_of_nonneg_left hω_hi (by positivity : 0 ≤ 2 * (h / 20))
    linarith only [hm, h1, show 2 * (h / 20) * (3 * L) = (3 / 10 : ℝ) * (h * L) by ring]
  have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_lt_four]
  have hms := Real.mul_le_sin hθ_pos.le (by linarith only [hθ_hi, Real.pi_gt_three])
  have hhalf_sin : (1 / 2 : ℝ) * θ ≤ Real.sin θ :=
    (mul_le_mul_of_nonneg_right h2pi hθ_pos.le).trans hms
  have hsin_lo : (1 / 10 : ℝ) * h * L ≤ Real.sin θ := by linarith only [hhalf_sin, hθ_lo]
  have hsin_pos : 0 < Real.sin θ := by
    have : 0 < (1 / 10 : ℝ) * h * L := by positivity
    linarith only [hsin_lo, this]
  have h1mc_nn : 0 ≤ 1 - Real.cos θ := by linarith only [Real.cos_le_one θ]
  have h1mc_le : 1 - Real.cos θ ≤ (3 / 10 : ℝ) * Real.sin θ := by
    have hcos := one_sub_sq_div_two_le_cos θ
    have hth_sq : θ ^ 2 ≤ (3 / 10 : ℝ) * θ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hθ_hi hθ_pos.le
    linarith only [hcos, hth_sq, hhalf_sin]
  set A : ℂ := (E θ - 1) / D0
  have hAre : A.re = (-(1 - Real.cos θ) + 3 * (T : ℝ) * Real.sin θ) / (1 + 9 * (T : ℝ) ^ 2) := by
    dsimp only [A, D0, E]
    rw [Complex.div_re]
    have hre1 : (Complex.exp (Complex.I * (θ : ℂ)) - 1).re = Real.cos θ - 1 := by
      rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
    have him1 : (Complex.exp (Complex.I * (θ : ℂ)) - 1).im = Real.sin θ := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, mul_comm, Complex.exp_ofReal_mul_I_im]
    have hre2 : ((1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I).re = 1 := by simp
    have him2 : ((1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I).im = 3 * (T : ℝ) := by simp
    have hnsq : Complex.normSq ((1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I) = 1 + 9 * (T : ℝ) ^ 2 := by
      rw [Complex.normSq_apply, hre2, him2]; ring
    rw [hre1, him1, hre2, him2, hnsq]; ring
  have hAim : A.im = (Real.sin θ + 3 * (T : ℝ) * (1 - Real.cos θ)) / (1 + 9 * (T : ℝ) ^ 2) := by
    dsimp only [A, D0, E]
    rw [Complex.div_im]
    have hre1 : (Complex.exp (Complex.I * (θ : ℂ)) - 1).re = Real.cos θ - 1 := by
      rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
    have him1 : (Complex.exp (Complex.I * (θ : ℂ)) - 1).im = Real.sin θ := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, mul_comm, Complex.exp_ofReal_mul_I_im]
    have hre2 : ((1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I).re = 1 := by simp
    have him2 : ((1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I).im = 3 * (T : ℝ) := by simp
    have hnsq : Complex.normSq ((1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I) = 1 + 9 * (T : ℝ) ^ 2 := by
      rw [Complex.normSq_apply, hre2, him2]; ring
    rw [hre1, him1, hre2, him2, hnsq]; ring
  have hT2 : 100 * (T : ℝ) ≤ (T : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hT100_r hTpos.le
  have hT2_1 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by linarith only [hT2, hT100_r]
  have hAre_lo : (29 / 100 : ℝ) / (T : ℝ) * Real.sin θ ≤ A.re := by
    rw [hAre, div_mul_eq_mul_div, div_le_div_iff₀ hTpos (by positivity)]
    have h1 : (1 - Real.cos θ) * (T : ℝ) ≤ (3 / 10 : ℝ) * Real.sin θ * (T : ℝ) :=
      mul_le_mul_of_nonneg_right h1mc_le hTpos.le
    have hpoly : (29 / 100 : ℝ) * (1 + 9 * (T : ℝ) ^ 2) ≤ -(3 / 10 : ℝ) * (T : ℝ) + 3 * (T : ℝ) ^ 2 := by
      linarith only [hT2, hT2_1]
    have hmul := mul_le_mul_of_nonneg_right hpoly hsin_pos.le
    linarith only [h1, hmul,
      show (29 / 100 : ℝ) * (1 + 9 * (T : ℝ) ^ 2) * Real.sin θ =
        (29 / 100 : ℝ) * Real.sin θ * (1 + 9 * (T : ℝ) ^ 2) by ring,
      show (-(3 / 10 : ℝ) * (T : ℝ) + 3 * (T : ℝ) ^ 2) * Real.sin θ =
        -((3 / 10 : ℝ) * Real.sin θ * (T : ℝ)) + 3 * (T : ℝ) * Real.sin θ * (T : ℝ) by ring,
      show (-(1 - Real.cos θ) + 3 * (T : ℝ) * Real.sin θ) * (T : ℝ) =
        -((1 - Real.cos θ) * (T : ℝ)) + 3 * (T : ℝ) * Real.sin θ * (T : ℝ) by ring]
  have hAim_hi : |A.im| ≤ (11 / 100 : ℝ) / (T : ℝ) * Real.sin θ := by
    rw [hAim, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hTpos]
    have h1 : 3 * (T : ℝ) ^ 2 * (1 - Real.cos θ) ≤ 3 * (T : ℝ) ^ 2 * ((3 / 10 : ℝ) * Real.sin θ) :=
      mul_le_mul_of_nonneg_left h1mc_le (by positivity)
    have hpoly : (T : ℝ) + (9 / 10 : ℝ) * (T : ℝ) ^ 2 ≤ (11 / 100 : ℝ) * (1 + 9 * (T : ℝ) ^ 2) := by
      linarith only [hT2, hT2_1]
    have hmul := mul_le_mul_of_nonneg_right hpoly hsin_pos.le
    linarith only [h1, hmul,
      show (Real.sin θ + 3 * (T : ℝ) * (1 - Real.cos θ)) * (T : ℝ) =
        Real.sin θ * (T : ℝ) + 3 * (T : ℝ) ^ 2 * (1 - Real.cos θ) by ring,
      show 3 * (T : ℝ) ^ 2 * ((3 / 10 : ℝ) * Real.sin θ) = (9 / 10 : ℝ) * (T : ℝ) ^ 2 * Real.sin θ by ring,
      show ((T : ℝ) + (9 / 10 : ℝ) * (T : ℝ) ^ 2) * Real.sin θ =
        Real.sin θ * (T : ℝ) + (9 / 10 : ℝ) * (T : ℝ) ^ 2 * Real.sin θ by ring,
      show (11 / 100 : ℝ) * (1 + 9 * (T : ℝ) ^ 2) * Real.sin θ =
        (11 / 100 : ℝ) * Real.sin θ * (1 + 9 * (T : ℝ) ^ 2) by ring]
  have hprod_re : (A * Z).re = A.re * Z.re - A.im * Z.im := Complex.mul_re A Z
  have hND_ratio : (1 / 32 : ℝ) * δ * (T : ℝ) * L ^ 2 ≤ (N : ℝ) / Δ := by
    have h1 : (N : ℝ) / Δ = ((N : ℝ) * Δ) / Δ ^ 2 := by field_simp [hΔpos.ne']
    rw [h1]
    have hΔ2 : Δ ^ 2 ≤ 16 / L ^ 2 := by
      have h2 : Δ ≤ 4 / L := by
        have : Real.pi / L ≤ 4 / L := div_le_div_of_nonneg_right Real.pi_lt_four.le (by linarith only [hL_ge])
        linarith only [hΔ_hi, this]
      have := pow_le_pow_left₀ hΔpos.le h2 2
      rw [div_pow] at this; norm_num at this; exact this
    rw [le_div_iff₀ (pow_pos hΔpos 2)]
    have hm := mul_le_mul_of_nonneg_left hΔ2 (by positivity : 0 ≤ (1 / 32 : ℝ) * δ * (T : ℝ) * L ^ 2)
    have hc : (1 / 32 : ℝ) * δ * (T : ℝ) * L ^ 2 * (16 / L ^ 2) = (1 / 2 : ℝ) * (δ * (T : ℝ)) := by
      field_simp [(by linarith only [hL_ge] : L ≠ 0)]; ring
    exact (hm.trans_eq hc).trans hND_lo
  have hAZ_ge : (2 / 100 : ℝ) / (T : ℝ) * Real.sin θ * ((N : ℝ) / Δ) ≤ (A * Z).re := by
    rw [hprod_re]
    have h1 : ((29 / 100 : ℝ) / (T : ℝ) * Real.sin θ) * ((8 / 100 : ℝ) * ((N : ℝ) / Δ)) ≤ A.re * Z.re :=
      mul_le_mul hAre_lo hZ_bd.1 (by positivity) (by
        have : 0 ≤ (29 / 100 : ℝ) / (T : ℝ) * Real.sin θ := by positivity
        linarith only [hAre_lo, this])
    have h2 : A.im * Z.im ≤ ((11 / 100 : ℝ) / (T : ℝ) * Real.sin θ) * ((16 / 1000 : ℝ) * ((N : ℝ) / Δ)) := by
      have hle1 : A.im * Z.im ≤ |A.im| * |Z.im| := by
        rw [← abs_mul]; exact le_abs_self _
      exact hle1.trans (mul_le_mul hAim_hi hZ_bd.2 (abs_nonneg _) (by positivity))
    have hnn : 0 ≤ (1 / (T : ℝ)) * Real.sin θ * ((N : ℝ) / Δ) := by positivity
    linarith only [h1, h2, hnn,
      show ((29 / 100 : ℝ) / (T : ℝ) * Real.sin θ) * ((8 / 100 : ℝ) * ((N : ℝ) / Δ)) =
        (232 / 10000 : ℝ) * ((1 / (T : ℝ)) * Real.sin θ * ((N : ℝ) / Δ)) by ring,
      show ((11 / 100 : ℝ) / (T : ℝ) * Real.sin θ) * ((16 / 1000 : ℝ) * ((N : ℝ) / Δ)) =
        (176 / 100000 : ℝ) * ((1 / (T : ℝ)) * Real.sin θ * ((N : ℝ) / Δ)) by ring,
      show (2 / 100 : ℝ) / (T : ℝ) * Real.sin θ * ((N : ℝ) / Δ) =
        (200 / 10000 : ℝ) * ((1 / (T : ℝ)) * Real.sin θ * ((N : ℝ) / Δ)) by ring]
  have hm1 := mul_le_mul_of_nonneg_left hsin_lo (by positivity : 0 ≤ (2 / 100 : ℝ) / (T : ℝ))
  have hm2 := mul_le_mul hm1 hND_ratio (by positivity) (by positivity)
  have hc : (2 / 100 : ℝ) / (T : ℝ) * ((1 / 10 : ℝ) * h * L) * ((1 / 32 : ℝ) * δ * (T : ℝ) * L ^ 2) =
      (625 / 10 ^ 7 : ℝ) * δ * h * L ^ 3 := by
    field_simp [hTpos.ne']; ring
  have hcoeff : (6 / 10 ^ 18 : ℝ) ≤ (625 / 10 ^ 7 : ℝ) * δ := by
    rw [hδ_def]; norm_num
  have hfin := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ h * L ^ 3)
  linarith only [hAZ_ge, hm2, hc, hfin,
            show (625 / 10 ^ 7 : ℝ) * δ * (h * L ^ 3) = (625 / 10 ^ 7 : ℝ) * δ * h * L ^ 3 by ring,
            show (6 / 10 ^ 18 : ℝ) * (h * L ^ 3) = (6 / 10 ^ 18 : ℝ) * h * L ^ 3 by ring]

lemma mbr04_lower {T : ℕ} (hT : 2 ^ 150 ≤ T) {h : ℝ}
    (hh : 0 < h) (hhL : h ≤ 1 / Real.log (T : ℝ)) :
    ∃ (N : ℕ) (X Y : Fin N → ℝ),
      (Monotone X ∧ (∀ j, X j ∈ Set.Ico (T : ℝ) (2 * T)) ∧
        ∀ a : ℝ, ((Finset.univ.filter fun j => X j ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T) ∧
      (Monotone Y ∧ (∀ j, Y j ∈ Set.Ico (T : ℝ) (2 * T)) ∧
        ∀ a : ℝ, ((Finset.univ.filter fun j => Y j ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T) ∧
      (∀ j, |X j - Y j| ≤ h) ∧
      (1 / 10 ^ 18 : ℝ) * h * Real.log (T : ℝ) ^ 3 ≤ |G T N X - G T N Y| := by
  have hT100 : 100 ≤ T := by
    have : 100 ≤ 2 ^ 150 := by norm_num
    omega
  have hT_r : (2 : ℝ) ^ 150 ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_big : (10 : ℝ) ^ 45 ≤ (T : ℝ) := by
    have h210 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 3) h210 15
    rw [← pow_mul, ← pow_mul] at hpow
    linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  set L : ℝ := Real.log (T : ℝ)
  have hL_ge : (65 : ℝ) ≤ L := by
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have he65 : Real.exp 65 ≤ (2 : ℝ) ^ 150 := by
      have h1 : Real.exp 65 = (Real.exp 1) ^ 65 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 65
      have h3 : (4 : ℝ) ^ 65 ≤ (2 : ℝ) ^ 150 := by norm_num
      linarith
    calc (65 : ℝ) = Real.log (Real.exp 65) := (Real.log_exp 65).symm
      _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos 65) (he65.trans hT_r)
  clear hT hT_r
  have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set ω : ℝ := 3 * L - Real.log 2
  have hω_lo : 2 * L ≤ ω := by dsimp only [ω]; linarith only [hL_ge, hlog2]
  have hω_hi : ω ≤ 3 * L := by dsimp only [ω]; linarith only [hlog2_nn]
  have hω_pos : 0 < ω := by linarith only [hL_ge, hω_lo]
  set Δ : ℝ := 2 * Real.pi / ω
  have hΔpos : 0 < Δ := by positivity
  have hΔ_lo : 2 * Real.pi / (3 * L) ≤ Δ := div_le_div_of_nonneg_left (by positivity) hω_pos hω_hi
  have hΔ_hi : Δ ≤ Real.pi / L := by
    dsimp only [Δ]; rw [div_le_div_iff₀ hω_pos (by linarith only [hL_ge])]; nlinarith only [hω_lo, Real.pi_pos]
  have hΔle16 : Δ ≤ 1 / 16 := by
    have : Real.pi / L ≤ 4 / 65 := by
      rw [div_le_div_iff₀ (by linarith only [hL_ge]) (by norm_num)]; nlinarith only [Real.pi_lt_four, hL_ge]
    linarith only [hΔ_hi, this]
  set δ : ℝ := (1 : ℝ) / 10 ^ 12
  have hδpos : 0 < δ := by positivity
  have hδT_big : (10 : ℝ) ^ 33 ≤ δ * (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hT_big hδpos.le
    have hnum : δ * (10 : ℝ) ^ 45 = (10 : ℝ) ^ 33 := by dsimp only [δ]; norm_num
    linarith only [hmul, hnum]
  set m₀ : ℕ := Nat.ceil (((3 / 2 : ℝ) - δ) * (T : ℝ) / Δ)
  set x₀ : ℝ := (m₀ : ℝ) * Δ
  set N : ℕ := Nat.floor (δ * (T : ℝ) / Δ)
  have hδT_div_Δ : (10 : ℝ) ^ 33 ≤ δ * (T : ℝ) / Δ := by
    rw [le_div_iff₀ hΔpos]
    have h1 := mul_le_mul_of_nonneg_left hΔle16 (by positivity : 0 ≤ (10 : ℝ) ^ 33)
    linarith only [h1, hδT_big]
  have hN_fl1 : δ * (T : ℝ) / Δ - 1 ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one (δ * (T : ℝ) / Δ)
    change δ * (T : ℝ) / Δ < (N : ℝ) + 1 at this
    linarith only [this]
  have hN_fl2 : (N : ℝ) ≤ δ * (T : ℝ) / Δ := Nat.floor_le (by positivity)
  have h10_33 : (1000 : ℝ) ≤ (10 : ℝ) ^ 33 := by norm_num
  have hND_lo : (1 / 2 : ℝ) * (δ * (T : ℝ)) ≤ (N : ℝ) * Δ := by
    have h1 : (1 / 2 : ℝ) * (δ * (T : ℝ) / Δ) ≤ (N : ℝ) := by linarith only [hN_fl1, hδT_div_Δ, h10_33]
    have hm := mul_le_mul_of_nonneg_right h1 hΔpos.le
    have hcancel : (1 / 2 : ℝ) * (δ * (T : ℝ) / Δ) * Δ = (1 / 2 : ℝ) * (δ * (T : ℝ)) := by
      field_simp [hΔpos.ne']
    exact hcancel.symm.le.trans hm
  have hND_hi : (N : ℝ) * Δ ≤ δ * (T : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hN_fl2 hΔpos.le
    have hcancel : δ * (T : ℝ) / Δ * Δ = δ * (T : ℝ) := by field_simp [hΔpos.ne']
    exact hm.trans_eq hcancel
  have hN_le_δTL : (N : ℝ) ≤ δ * (T : ℝ) * L := by
    have h1 : δ * (T : ℝ) / Δ ≤ δ * (T : ℝ) * (3 * L / (2 * Real.pi)) := by
      rw [div_le_iff₀ hΔpos]
      have hm := mul_le_mul_of_nonneg_left hΔ_lo (by positivity : 0 ≤ δ * (T : ℝ) * (3 * L / (2 * Real.pi)))
      have hc : δ * (T : ℝ) * (3 * L / (2 * Real.pi)) * (2 * Real.pi / (3 * L)) = δ * (T : ℝ) := by
        field_simp [Real.pi_pos.ne', (by linarith only [hL_ge] : L ≠ 0)]
      exact hc.symm.le.trans hm
    have h2 : 3 * L / (2 * Real.pi) ≤ L := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [Real.pi_gt_three, hL_ge]
    have h3 : δ * (T : ℝ) * (3 * L / (2 * Real.pi)) ≤ δ * (T : ℝ) * L :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    exact hN_fl2.trans (h1.trans h3)
  have hx₀_ge : ((3 / 2 : ℝ) - δ) * (T : ℝ) ≤ x₀ := by
    have hc : ((3 / 2 : ℝ) - δ) * (T : ℝ) / Δ ≤ (m₀ : ℝ) := Nat.le_ceil _
    have hm := mul_le_mul_of_nonneg_right hc hΔpos.le
    have hcancel : ((3 / 2 : ℝ) - δ) * (T : ℝ) / Δ * Δ = ((3 / 2 : ℝ) - δ) * (T : ℝ) := by
      field_simp [hΔpos.ne']
    dsimp only [x₀]; exact hcancel.symm.le.trans hm
  have hx₀_le : x₀ ≤ ((3 / 2 : ℝ) - δ) * (T : ℝ) + Δ := by
    have hc : (m₀ : ℝ) < ((3 / 2 : ℝ) - δ) * (T : ℝ) / Δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hm := mul_le_mul_of_nonneg_right hc.le hΔpos.le
    have hcancel : (((3 / 2 : ℝ) - δ) * (T : ℝ) / Δ + 1) * Δ = ((3 / 2 : ℝ) - δ) * (T : ℝ) + Δ := by
      field_simp [hΔpos.ne']
    dsimp only [x₀]; exact hm.trans_eq hcancel
  set h' : ℝ := h / 20
  have hh'pos : 0 < h' := by positivity
  have hh'le1 : h' ≤ 1 := by
    have : 1 / L ≤ 1 := by rw [div_le_one (by linarith only [hL_ge])]; linarith only [hL_ge]
    dsimp only [h']; linarith only [hhL, this]
  let X : Fin N → ℝ := fun k => x₀ + (k.val : ℝ) * Δ
  let Y : Fin N → ℝ := fun k => X k + h'
  have hdist_δ : ((3 / 2 : ℝ) - δ) * (T : ℝ) = (3 / 2 : ℝ) * (T : ℝ) - δ * (T : ℝ) := by ring
  rw [hdist_δ] at hx₀_ge hx₀_le
  have hX_rad : ∀ j : Fin N, |X j - (3 / 2 : ℝ) * (T : ℝ)| ≤ δ * (T : ℝ) := by
    intro j
    dsimp only [X]
    have hj : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt.le
    have h1 : (j.val : ℝ) * Δ ≤ δ * (T : ℝ) := le_trans (mul_le_mul_of_nonneg_right hj hΔpos.le) hND_hi
    have h2 : Δ ≤ δ * (T : ℝ) := by linarith only [hΔle16, hδT_big, h10_33]
    rw [abs_le]; constructor
    · linarith only [hx₀_ge, mul_nonneg (Nat.cast_nonneg j.val) hΔpos.le]
    · calc x₀ + (j.val : ℝ) * Δ - (3 / 2 : ℝ) * (T : ℝ)
          ≤ ((3 / 2 : ℝ) * (T : ℝ) - δ * (T : ℝ) + Δ) + δ * (T : ℝ) - (3 / 2 : ℝ) * (T : ℝ) :=
            sub_le_sub_right (add_le_add hx₀_le h1) _
        _ = Δ := by ring
        _ ≤ δ * (T : ℝ) := h2
  have hY_rad : ∀ j : Fin N, |Y j - (3 / 2 : ℝ) * (T : ℝ)| ≤ δ * (T : ℝ) := by
    intro j
    dsimp only [Y, X]
    have hj : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt.le
    have h1 : (j.val : ℝ) * Δ ≤ δ * (T : ℝ) := le_trans (mul_le_mul_of_nonneg_right hj hΔpos.le) hND_hi
    have h2 : Δ + h' ≤ δ * (T : ℝ) := by linarith only [hΔle16, hh'le1, hδT_big, h10_33]
    rw [abs_le]; constructor
    · linarith only [hx₀_ge, hh'pos, mul_nonneg (Nat.cast_nonneg j.val) hΔpos.le]
    · calc x₀ + (j.val : ℝ) * Δ + h' - (3 / 2 : ℝ) * (T : ℝ)
          ≤ (((3 / 2 : ℝ) * (T : ℝ) - δ * (T : ℝ) + Δ) + δ * (T : ℝ)) + h' - (3 / 2 : ℝ) * (T : ℝ) :=
            sub_le_sub_right (add_le_add (add_le_add hx₀_le h1) le_rfl) _
        _ = Δ + h' := by ring
        _ ≤ δ * (T : ℝ) := h2
  have hX_mem : ∀ j : Fin N, X j ∈ Set.Ico (T : ℝ) (2 * T) := fun j => by
    have hr := abs_le.mp (hX_rad j)
    dsimp only [δ] at hr
    exact ⟨by linarith only [hr.1, hTpos], by linarith only [hr.2, hTpos]⟩
  have hY_mem : ∀ j : Fin N, Y j ∈ Set.Ico (T : ℝ) (2 * T) := fun j => by
    have hr := abs_le.mp (hY_rad j)
    dsimp only [δ] at hr
    exact ⟨by linarith only [hr.1, hTpos], by linarith only [hr.2, hTpos]⟩
  have h_ap_den : ∀ (shift : ℝ) (a : ℝ),
      ((Finset.univ.filter fun j : Fin N => (X j + shift) ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * L := by
    intro shift a
    set Sset := Finset.univ.filter fun j : Fin N => (X j + shift) ∈ Set.Ico a (a + 1)
    by_cases hemp : Sset = ∅
    · rw [hemp, Finset.card_empty, Nat.cast_zero]; linarith
    · have hne : Sset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let j₀ : Fin N := Sset.min' hne
      have hj₀_mem : j₀ ∈ Sset := Finset.min'_mem Sset hne
      have hj₀_I : X j₀ + shift ∈ Set.Ico a (a + 1) := (Finset.mem_filter.mp hj₀_mem).2
      let K : ℕ := Nat.floor (1 / Δ) + 1
      have hsub : Sset.image Fin.val ⊆ Finset.Ico j₀.val (j₀.val + K) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
        have hle : j₀ ≤ j := Finset.min'_le Sset j hj
        have hj_I : X j + shift ∈ Set.Ico a (a + 1) := (Finset.mem_filter.mp hj).2
        have hdiff : ((j.val : ℝ) - (j₀.val : ℝ)) * Δ < 1 := by
          have : X j - X j₀ = ((j.val : ℝ) - (j₀.val : ℝ)) * Δ := by dsimp only [X]; ring
          linarith [hj_I.2, hj₀_I.1]
        have hlt_inv : ((j.val - j₀.val : ℕ) : ℝ) < 1 / Δ := by
          rw [Nat.cast_sub hle, lt_div_iff₀ hΔpos]; exact hdiff
        have hlt_K : j.val - j₀.val < K := by
          dsimp only [K]
          have : j.val - j₀.val ≤ Nat.floor (1 / Δ) := Nat.le_floor hlt_inv.le
          omega
        exact Finset.mem_Ico.mpr ⟨hle, by omega⟩
      have hcard_le : Sset.card ≤ K := by
        have h1 : Sset.card = (Sset.image Fin.val).card :=
          (Finset.card_image_of_injective Sset Fin.val_injective).symm
        have h2 := Finset.card_le_card hsub
        rw [Nat.card_Ico] at h2
        omega
      have hK_le : (K : ℝ) ≤ 10 * L := by
        dsimp only [K]
        push_cast
        have hfl : (Nat.floor (1 / Δ) : ℝ) ≤ 1 / Δ := Nat.floor_le (by positivity)
        have hinv : 1 / Δ ≤ L := by
          rw [div_le_iff₀ hΔpos]
          have h1 : 1 ≤ L * (2 * Real.pi / (3 * L)) := by
            have hc : L * (2 * Real.pi / (3 * L)) = 2 * Real.pi / 3 := by
              field_simp [(by linarith only [hL_ge] : L ≠ 0)]
            rw [hc]; linarith only [Real.pi_gt_three]
          exact h1.trans (mul_le_mul_of_nonneg_left hΔ_lo (by linarith only [hL_ge]))
        linarith only [hfl, hinv, hL_ge]
      exact le_trans (by exact_mod_cast hcard_le) hK_le
  have hX_den : ∀ a : ℝ, ((Finset.univ.filter fun j => X j ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * L := fun a => by
    simpa using h_ap_den 0 a
  have hY_den : ∀ a : ℝ, ((Finset.univ.filter fun j => Y j ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * L := fun a => by
    exact h_ap_den h' a
  have hX_mono : Monotone X := fun i j hij => by
    dsimp only [X]; have hle : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
    have hm := mul_le_mul_of_nonneg_right hle hΔpos.le
    linarith only [hm]
  have hY_mono : Monotone Y := fun i j hij => by
    dsimp only [Y]; linarith only [hX_mono hij]
  have hXY : ∀ j : Fin N, |X j - Y j| ≤ h := fun j => by
    dsimp only [Y]; rw [show X j - (X j + h') = -h' by ring, abs_neg, abs_of_pos hh'pos]
    dsimp only [h']; linarith only [hh]
  refine ⟨N, X, Y, ⟨hX_mono, hX_mem, hX_den⟩, ⟨hY_mono, hY_mem, hY_den⟩, hXY, ?_⟩
  -- Now lower-bound |G T N X - G T N Y| = 2 * |(∑ K(Y) - ∑ K(X)).re|
  let S : ℝ → ℂ := fun t => ∑ k : Fin N, E ((x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t))
  let Z : ℂ := ∫ t in (-3 / 8 : ℝ)..(3 / 8),
    ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * S t * S (-t)
  have h10_45 : (1000 : ℝ) ≤ (10 : ℝ) ^ 45 := by norm_num
  have hND_pos : 0 < (N : ℝ) * Δ := by
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) * (10 : ℝ) ^ 33 := by positivity
    have h2 : (1 / 2 : ℝ) * (10 : ℝ) ^ 33 ≤ (1 / 2 : ℝ) * (δ * (T : ℝ)) :=
      mul_le_mul_of_nonneg_left hδT_big (by norm_num)
    exact lt_of_lt_of_le h1 (h2.trans hND_lo)
  have hZ_bd := ap_main_integral_bounds (T := T) (N := N) (x₀ := x₀) (Δ := Δ)
    hT_big hΔpos hΔle16 hND_lo hND_hi
    (by
      have h0 : 0 < N := by
        by_contra h0; push Not at h0; have hN0 : N = 0 := by omega
        rw [hN0, Nat.cast_zero, zero_mul] at hND_pos
        exact lt_irrefl 0 hND_pos
      have hm := (hX_mem ⟨0, h0⟩).1
      dsimp only [X] at hm; simp only [Nat.cast_zero, zero_mul, add_zero] at hm; exact hm)
    (by
      calc x₀ + (N : ℝ) * Δ
          ≤ ((3 / 2 : ℝ) * (T : ℝ) - δ * (T : ℝ) + Δ) + δ * (T : ℝ) := add_le_add hx₀_le hND_hi
        _ = (3 / 2 : ℝ) * (T : ℝ) + Δ := by ring
        _ ≤ 2 * (T : ℝ) := by linarith only [hΔle16, hT_big, h10_45])
  -- Relate S_r T 0 X (1/2 + t) to S t, and S_r T 0 Y (1/2 + t) to E(h' * (ω + log(1+2t))) * S t
  have hSX_eq : ∀ t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8), S_r T 0 X (1 / 2 + t) = S t := by
    intro t ht
    unfold S_r
    dsimp only [S]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_zero, one_mul]
    have hlog : 3 * L + Real.log (1 / 2 + t) = ω + Real.log (1 + 2 * t) := by
      have h1 : 1 / 2 + t = (1 + 2 * t) / 2 := by ring
      rw [h1, Real.log_div (by linarith [ht.1]) (by norm_num)]
      dsimp only [ω]; ring
    rw [show Real.log (T : ℝ) = L from rfl, hlog]
    have hX_split : X k * (ω + Real.log (1 + 2 * t)) =
        (((m₀ + k.val : ℕ) : ℤ) : ℝ) * (2 * Real.pi) + (x₀ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t) := by
      dsimp only [X, x₀]
      push_cast
      have hΔω : Δ * ω = 2 * Real.pi := by dsimp only [Δ]; field_simp [hω_pos.ne']
      calc
        ((m₀ : ℝ) * Δ + (k.val : ℝ) * Δ) * (ω + Real.log (1 + 2 * t))
          = ((m₀ : ℝ) + (k.val : ℝ)) * (Δ * ω) + ((m₀ : ℝ) * Δ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t) := by ring
        _ = ((m₀ : ℝ) + (k.val : ℝ)) * (2 * Real.pi) + ((m₀ : ℝ) * Δ + (k.val : ℝ) * Δ) * Real.log (1 + 2 * t) := by rw [hΔω]
    rw [hX_split, E_add, E_two_pi_mul_int, one_mul]
  have hSY_prod : ∀ t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8),
      S_r T 0 Y (1 / 2 + t) * S_r T 0 Y (1 / 2 - t) =
        E (2 * h' * ω) * E (h' * Real.log (1 - 4 * t ^ 2)) * (S t * S (-t)) := by
    intro t ht
    have h1 : ∀ s ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8),
        S_r T 0 Y (1 / 2 + s) = E (h' * (ω + Real.log (1 + 2 * s))) * S s := by
      intro s hs
      have hlog : 3 * L + Real.log (1 / 2 + s) = ω + Real.log (1 + 2 * s) := by
        have : 1 / 2 + s = (1 + 2 * s) / 2 := by ring
        rw [this, Real.log_div (by linarith [hs.1]) (by norm_num)]
        dsimp only [ω]; ring
      rw [← hSX_eq s hs]
      unfold S_r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_zero, one_mul, pow_zero, one_mul, ← E_add]
      congr 1; dsimp only [Y]; rw [show Real.log (T : ℝ) = L from rfl, hlog]; ring
    have hmt : -t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hp := h1 t ht
    have hm := h1 (-t) hmt
    rw [show 1 / 2 + -t = 1 / 2 - t by ring] at hm
    rw [hp, hm]
    have hlog_prod : Real.log (1 + 2 * t) + Real.log (1 + 2 * (-t)) = Real.log (1 - 4 * t ^ 2) := by
      rw [← Real.log_mul (by linarith [ht.1]) (by linarith [ht.2])]
      congr 1; ring
    have hE_comb : E (h' * (ω + Real.log (1 + 2 * t))) * E (h' * (ω + Real.log (1 + 2 * (-t)))) =
        E (2 * h' * ω) * E (h' * Real.log (1 - 4 * t ^ 2)) := by
      rw [← E_add, ← E_add]
      congr 1
      calc
        h' * (ω + Real.log (1 + 2 * t)) + h' * (ω + Real.log (1 + 2 * (-t)))
          = 2 * h' * ω + h' * (Real.log (1 + 2 * t) + Real.log (1 + 2 * (-t))) := by ring
        _ = 2 * h' * ω + h' * Real.log (1 - 4 * t ^ 2) := by rw [hlog_prod]
    calc
      E (h' * (ω + Real.log (1 + 2 * t))) * S t * (E (h' * (ω + Real.log (1 + 2 * (-t)))) * S (-t))
        = (E (h' * (ω + Real.log (1 + 2 * t))) * E (h' * (ω + Real.log (1 + 2 * (-t))))) * (S t * S (-t)) := by ring
      _ = E (2 * h' * ω) * E (h' * Real.log (1 - 4 * t ^ 2)) * (S t * S (-t)) := by rw [hE_comb]
  -- Rewrite midTerm T 0 Y - midTerm T 0 X via substitution u = 1/2 + t
  set D0 : ℂ := 1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I
  set θ : ℝ := 2 * h' * ω
  have hm0_diff : midTerm T 0 Y - midTerm T 0 X =
      ((E θ - 1) / D0) * Z +
      (E θ / D0) * ∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
          (E (h' * Real.log (1 - 4 * t ^ 2)) - 1) * (S t * S (-t)) := by
    have hm0_sub : ∀ (W : Fin N → ℝ), midTerm T 0 W = (1 / D0) *
        ∫ t in (-3 / 8 : ℝ)..(3 / 8),
          ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
            (S_r T 0 W (1 / 2 + t) * S_r T 0 W (1 / 2 - t)) := by
      intro W
      unfold midTerm
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
      congr 1
      have hsub := intervalIntegral.integral_comp_add_left
        (fun u : ℝ => ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T 0 W u * S_r T 0 W (1 - u))
        (1 / 2 : ℝ) (a := -3 / 8) (b := 3 / 8)
      have ha : (1 / 2 : ℝ) + -3 / 8 = 1 / 8 := by norm_num
      have hb : (1 / 2 : ℝ) + 3 / 8 = 7 / 8 := by norm_num
      rw [ha, hb] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [show (1 : ℝ) - (1 / 2 + t) = 1 / 2 - t by ring]; ring
    rw [hm0_sub Y, hm0_sub X]
    have hX_int : (∫ t in (-3 / 8 : ℝ)..(3 / 8),
          ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
            (S_r T 0 X (1 / 2 + t) * S_r T 0 X (1 / 2 - t))) = Z := by
      dsimp only [Z]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)] at ht
      have hmt : -t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [hSX_eq t ht, show 1 / 2 - t = 1 / 2 + (-t) by ring, hSX_eq (-t) hmt]; ring
    have hY_int : (∫ t in (-3 / 8 : ℝ)..(3 / 8),
          ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
            (S_r T 0 Y (1 / 2 + t) * S_r T 0 Y (1 / 2 - t))) =
        E θ * Z + E θ * ∫ t in (-3 / 8 : ℝ)..(3 / 8),
          ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
            (E (h' * Real.log (1 - 4 * t ^ 2)) - 1) * (S t * S (-t)) := by
      have hlogp : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
        Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun t ht => ne_of_gt (by linarith only [ht.1])
      have hlogm : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * (-t))) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
        Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_neg)).continuousOn
          fun t ht => ne_of_gt (by linarith only [ht.2])
      have hSp : ContinuousOn S (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
        continuousOn_finset_sum' Finset.univ fun k _ => by
          unfold E; exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogp)))
      have hSm : ContinuousOn (fun t => S (-t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
        continuousOn_finset_sum' Finset.univ fun k _ => by
          unfold E; exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogm)))
      have hwt : ContinuousOn (fun t : ℝ => ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ))
          (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
        Complex.continuous_ofReal.comp_continuousOn
          ((continuous_χ.comp (continuous_const.add continuous_id)).continuousOn.div
            (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul
              (continuous_const.sub continuous_id))).continuousOn
            fun t ht => (Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1]) (by linarith only [ht.2]))).ne')
      have hph : ContinuousOn (fun t : ℝ => E (h' * Real.log (1 - 4 * t ^ 2)) - 1)
          (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
        unfold E
        refine (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)))).sub continuousOn_const
        exact Real.continuousOn_log.comp (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn
          fun t ht => ne_of_gt (by nlinarith only [ht.1, ht.2])
      have hint1 : IntervalIntegrable (fun t =>
          ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * S t * S (-t))
          volume (-3 / 8) (3 / 8) :=
        ((hwt.mul hSp).mul hSm).intervalIntegrable_of_Icc (by norm_num)
      have hint2 : IntervalIntegrable (fun t =>
          ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
            (E (h' * Real.log (1 - 4 * t ^ 2)) - 1) * (S t * S (-t)))
          volume (-3 / 8) (3 / 8) :=
        (((hwt.mul hph).mul (hSp.mul hSm))).intervalIntegrable_of_Icc (by norm_num)
      rw [← mul_add, ← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)] at ht
      rw [hSY_prod t ht]; ring
    rw [hX_int, hY_int]; ring
  -- Bound the residual phase error term in hm0_diff
  have hres_bd : ‖(E θ / D0) * ∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
          (E (h' * Real.log (1 - 4 * t ^ 2)) - 1) * (S t * S (-t))‖ ≤
      (1 / 10 ^ 25 : ℝ) * h * L ^ 3 :=
    mbr04_lower_res (T := T) (N := N) (x₀ := x₀) (Δ := Δ) (h := h) (h' := h') (θ := θ)
      hT_big hL_ge hh rfl hΔpos hΔle16 hΔ_lo hND_pos
  -- Lower bound Re(((E θ - 1) / D0) * Z)
  have hlead_re : (6 / 10 ^ 18 : ℝ) * h * L ^ 3 ≤ (((E θ - 1) / D0) * Z).re :=
    mbr04_lower_lead (T := T) (N := N) (Δ := Δ) (δ := δ) (h := h) (ω := ω) (Z := Z)
      hT100 hL_ge hh hhL hω_lo hω_hi hΔpos hΔ_hi rfl hND_lo hZ_bd
  -- Combine with m >= 1 mid error and tail error!
  have htail := sum_K_tail_diff_le hT100 hh.le hX_mem hX_den hY_mem hXY
  have hmge1 := sum_K_mid_mge1_diff_le hT100 (R := δ)
    (by rw [div_le_iff₀ hTpos]; linarith only [hδT_big, h10_33])
    (by dsimp only [δ]; norm_num)
    hh hhL hX_mem hY_mem hX_rad hY_rad hX_den hY_den hXY hN_le_δTL
  have hG_diff : G T N Y - G T N X =
      2 * (midTerm T 0 Y - midTerm T 0 X).re +
      2 * (((∑ i : Fin N, ∑ j : Fin N, K_mid T (Y i) (Y j)) - midTerm T 0 Y) -
            ((∑ i : Fin N, ∑ j : Fin N, K_mid T (X i) (X j)) - midTerm T 0 X)).re +
      2 * (∑ i : Fin N, ∑ j : Fin N, (K_tail T (Y i) (Y j) - K_tail T (X i) (X j))).re := by
    unfold G
    have h1 : (∑ i : Fin N, ∑ j : Fin N, K ((T : ℝ) ^ 3) (Y i) (Y j)) -
        (∑ i : Fin N, ∑ j : Fin N, K ((T : ℝ) ^ 3) (X i) (X j)) =
        (midTerm T 0 Y - midTerm T 0 X) +
        (((∑ i : Fin N, ∑ j : Fin N, K_mid T (Y i) (Y j)) - midTerm T 0 Y) -
          ((∑ i : Fin N, ∑ j : Fin N, K_mid T (X i) (X j)) - midTerm T 0 X)) +
        (∑ i : Fin N, ∑ j : Fin N, (K_tail T (Y i) (Y j) - K_tail T (X i) (X j))) := by
      simp_rw [K_eq_tail_add_mid hT100, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have hre := congrArg Complex.re h1
    simp only [Complex.sub_re, Complex.add_re] at hre ⊢
    linarith only [hre]
  have hm0_re : (5 / 10 ^ 18 : ℝ) * h * L ^ 3 ≤ (midTerm T 0 Y - midTerm T 0 X).re := by
    rw [hm0_diff, Complex.add_re]
    have h1 := Complex.abs_re_le_norm ((E θ / D0) * ∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
          (E (h' * Real.log (1 - 4 * t ^ 2)) - 1) * (S t * S (-t)))
    have h2 : -(1 / 10 ^ 25 : ℝ) * h * L ^ 3 ≤ ((E θ / D0) * ∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
          (E (h' * Real.log (1 - 4 * t ^ 2)) - 1) * (S t * S (-t))).re := by
      linarith only [(abs_le.mp (h1.trans hres_bd)).1]
    have hnn : 0 ≤ h * L ^ 3 := by positivity
    linarith only [hlead_re, h2, hnn]
  have hmge1_re : -(1 / 10 ^ 18 : ℝ) * h * L ^ 3 ≤
      (((∑ i : Fin N, ∑ j : Fin N, K_mid T (Y i) (Y j)) - midTerm T 0 Y) -
        ((∑ i : Fin N, ∑ j : Fin N, K_mid T (X i) (X j)) - midTerm T 0 X)).re := by
    have h1 := Complex.abs_re_le_norm (((∑ i : Fin N, ∑ j : Fin N, K_mid T (Y i) (Y j)) - midTerm T 0 Y) -
      ((∑ i : Fin N, ∑ j : Fin N, K_mid T (X i) (X j)) - midTerm T 0 X))
    rw [norm_sub_rev] at h1
    have hle : |(((∑ i : Fin N, ∑ j : Fin N, K_mid T (Y i) (Y j)) - midTerm T 0 Y) -
        ((∑ i : Fin N, ∑ j : Fin N, K_mid T (X i) (X j)) - midTerm T 0 X)).re| ≤
        70000 * δ ^ 2 * h * L ^ 3 := h1.trans hmge1
    have hc : 70000 * δ ^ 2 ≤ 1 / 10 ^ 18 := by dsimp only [δ]; norm_num
    have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ h * L ^ 3)
    have hle' : |(((∑ i : Fin N, ∑ j : Fin N, K_mid T (Y i) (Y j)) - midTerm T 0 Y) -
        ((∑ i : Fin N, ∑ j : Fin N, K_mid T (X i) (X j)) - midTerm T 0 X)).re| ≤
        (1 / 10 ^ 18 : ℝ) * h * L ^ 3 :=
      hle.trans (by
        calc 70000 * δ ^ 2 * h * L ^ 3 = 70000 * δ ^ 2 * (h * L ^ 3) := by ring
        _ ≤ (1 / 10 ^ 18 : ℝ) * (h * L ^ 3) := hm
        _ = (1 / 10 ^ 18 : ℝ) * h * L ^ 3 := by ring)
    have hlow := (abs_le.mp hle').1
    rw [show -((1 / 10 ^ 18 : ℝ) * h * L ^ 3) = -(1 / 10 ^ 18 : ℝ) * h * L ^ 3 by ring] at hlow
    exact hlow
  have htail_re : -(1 / 10 ^ 18 : ℝ) * h * L ^ 3 ≤
      (∑ i : Fin N, ∑ j : Fin N, (K_tail T (Y i) (Y j) - K_tail T (X i) (X j))).re := by
    have hneg : (∑ i : Fin N, ∑ j : Fin N, (K_tail T (Y i) (Y j) - K_tail T (X i) (X j))) =
        -(∑ i : Fin N, ∑ j : Fin N, (K_tail T (X i) (X j) - K_tail T (Y i) (Y j))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h1 := Complex.abs_re_le_norm (∑ i : Fin N, ∑ j : Fin N, (K_tail T (Y i) (Y j) - K_tail T (X i) (X j)))
    have hnorm_eq : ‖∑ i : Fin N, ∑ j : Fin N, (K_tail T (Y i) (Y j) - K_tail T (X i) (X j))‖ =
        ‖∑ i : Fin N, ∑ j : Fin N, (K_tail T (X i) (X j) - K_tail T (Y i) (Y j))‖ := by
      rw [hneg, norm_neg]
    have hle : |(∑ i : Fin N, ∑ j : Fin N, (K_tail T (Y i) (Y j) - K_tail T (X i) (X j))).re| ≤
        70000000 * h * L ^ 3 / (T : ℝ) := (h1.trans_eq hnorm_eq).trans htail
    have hc : 70000000 / (T : ℝ) ≤ 1 / 10 ^ 18 := by
      rw [div_le_iff₀ hTpos]
      have hnum : (70000000 : ℝ) ≤ (1 / 10 ^ 18 : ℝ) * (10 : ℝ) ^ 45 := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hT_big (by positivity : 0 ≤ (1 / 10 ^ 18 : ℝ))
      linarith only [hnum, hmul]
    have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ h * L ^ 3)
    have hle' : |(∑ i : Fin N, ∑ j : Fin N, (K_tail T (Y i) (Y j) - K_tail T (X i) (X j))).re| ≤
        (1 / 10 ^ 18 : ℝ) * h * L ^ 3 :=
      hle.trans (by
        calc 70000000 * h * L ^ 3 / (T : ℝ) = 70000000 / (T : ℝ) * (h * L ^ 3) := by ring
        _ ≤ (1 / 10 ^ 18 : ℝ) * (h * L ^ 3) := hm
        _ = (1 / 10 ^ 18 : ℝ) * h * L ^ 3 := by ring)
    have hlow := (abs_le.mp hle').1
    rw [show -((1 / 10 ^ 18 : ℝ) * h * L ^ 3) = -(1 / 10 ^ 18 : ℝ) * h * L ^ 3 by ring] at hlow
    exact hlow
  have hG_ge : (1 / 10 ^ 18 : ℝ) * h * L ^ 3 ≤ G T N Y - G T N X := by
    have hnn : 0 ≤ h * L ^ 3 := by positivity
    linarith only [hG_diff, hm0_re, hmge1_re, htail_re, hnn]
  rw [abs_sub_comm]
  exact hG_ge.trans (le_abs_self _)

lemma mbr04_main :
    let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
    let E := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
    let K := fun (N y v : ℝ) => Complex.Gamma (ρ y) * Complex.Gamma (ρ v) *
     E ((y+v)*Real.log N) / Complex.Gamma (1+ρ y+ρ v)
    let G := fun (T : ℕ) (n : ℕ) (X : Fin n → ℝ) =>
     2*(∑ i, ∑ j, K ((T:ℝ)^3) (X i) (X j)).re
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ t : ℕ, 100 ≤ t ∧ ∀ T : ℕ, t ≤ T →
    let L := Real.log T
    ∀ h : ℝ, 0 < h → h ≤ 1/L →
    let good := fun (n : ℕ) (X : Fin n → ℝ) => Monotone X ∧
     (∀ j, X j ∈ Set.Ico (T:ℝ) (2*T)) ∧
     ∀ a : ℝ, ((Finset.univ.filter fun j => X j ∈ Set.Ico a (a+1)).card : ℝ) ≤ 10*L
    let ok := fun (n : ℕ) (X Y : Fin n → ℝ) => good n X ∧ good n Y ∧ ∀ j, |X j-Y j| ≤ h
    (∀ n X Y, ok n X Y → |G T n X-G T n Y| ≤ C*h*L^3) ∧
    ∃ n X Y, ok n X Y ∧ c*h*L^3 ≤ |G T n X-G T n Y| := by
  refine ⟨1 / 10 ^ 18, 4000000, by norm_num, by norm_num, 2 ^ 150, by norm_num, ?_⟩
  intro T hT L h hh hhL good ok
  have hT100 : 100 ≤ T := by
    have : 100 ≤ 2 ^ 150 := by norm_num
    omega
  constructor
  · intro n X Y hok
    exact mbr04_upper hT100 hh hhL hok.1.2.1 hok.2.1.2.1 hok.1.2.2 hok.2.1.2.2 hok.2.2
  · obtain ⟨N, X, Y, hgX, hgY, hXY, hlo⟩ := mbr04_lower hT hh hhL
    exact ⟨N, X, Y, ⟨hgX, hgY, hXY⟩, hlo⟩

end

end Conjectures.TriangleLogSaving.Mbr04Proof

theorem Conjectures.TriangleLogSaving.Mbr04 : (open scoped Classical in
let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let E := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
let K := fun (N y v : ℝ) => Complex.Gamma (ρ y) * Complex.Gamma (ρ v) *
 E ((y+v)*Real.log N) / Complex.Gamma (1+ρ y+ρ v)
let G := fun (T : ℕ) (n : ℕ) (X : Fin n → ℝ) =>
 2*(∑ i, ∑ j, K ((T:ℝ)^3) (X i) (X j)).re
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ t : ℕ, 100 ≤ t ∧ ∀ T : ℕ, t ≤ T →
let L := Real.log T
∀ h : ℝ, 0 < h → h ≤ 1/L →
let good := fun (n : ℕ) (X : Fin n → ℝ) => Monotone X ∧
 (∀ j, X j ∈ Set.Ico (T:ℝ) (2*T)) ∧
 ∀ a : ℝ, ((Finset.univ.filter fun j => X j ∈ Set.Ico a (a+1)).card : ℝ) ≤ 10*L
let ok := fun (n : ℕ) (X Y : Fin n → ℝ) => good n X ∧ good n Y ∧ ∀ j, |X j-Y j| ≤ h
(∀ n X Y, ok n X Y → |G T n X-G T n Y| ≤ C*h*L^3) ∧
∃ n X Y, ok n X Y ∧ c*h*L^3 ≤ |G T n X-G T n Y|) :=
  Conjectures.TriangleLogSaving.Mbr04Proof.mbr04_main
