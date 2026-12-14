import Mathlib
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.Basic

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate

namespace Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares

open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Fejér Kernel and Trigonometric Identities -/

/-- Fejér kernel of order `m`: `K_m(x) = (1/m) * |∑_{j=0}^{m-1} e(j x)|²`. -/
def fejerK (m : ℕ) (x : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ‖∑ j ∈ range m, ePhase ((j : ℝ) * x)‖ ^ 2

lemma fejerK_nonneg (m : ℕ) (x : ℝ) : 0 ≤ fejerK m x := by
  unfold fejerK; positivity

lemma fejerK_periodic (m : ℕ) (x : ℝ) : fejerK m (x + 1) = fejerK m x := by
  unfold fejerK
  have h : ∑ j ∈ range m, ePhase ((j : ℝ) * (x + 1)) = ∑ j ∈ range m, ePhase ((j : ℝ) * x) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, mul_one, ePhase_add, ePhase_nat, mul_one]
  rw [h]

lemma fejerK_add_int (m : ℕ) (x : ℝ) (k : ℤ) : fejerK m (x + (k : ℝ)) = fejerK m x := by
  unfold fejerK
  have h : ∑ j ∈ range m, ePhase ((j : ℝ) * (x + (k : ℝ))) = ∑ j ∈ range m, ePhase ((j : ℝ) * x) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (j : ℝ) * (x + (k : ℝ)) = (j : ℝ) * x + (((j : ℤ) * k : ℤ) : ℝ) := by
      push_cast; ring
    rw [heq, ePhase_add_int]
  rw [h]

lemma fejerK_even (m : ℕ) (x : ℝ) : fejerK m (-x) = fejerK m x := by
  unfold fejerK
  have h : ∑ j ∈ range m, ePhase ((j : ℝ) * (-x)) =
      conj (∑ j ∈ range m, ePhase ((j : ℝ) * x)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_ePhase]
    congr 1; ring
  rw [h, Complex.norm_conj]

lemma fejerK_zero {m : ℕ} (hm : 1 ≤ m) : fejerK m 0 = (m : ℝ) := by
  unfold fejerK
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  simp only [mul_zero, ePhase_zero, Finset.sum_const, card_range, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]
  field_simp [hm_pos.ne']

lemma norm_ePhase_sub_one_eq_two_abs_sin (t : ℝ) :
    ‖ePhase t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hf : ePhase t - 1 = ePhase (t / 2) * (ePhase (t / 2) - ePhase (-(t / 2))) := by
    rw [mul_sub, ← ePhase_add, ← ePhase_add]
    have h1 : t / 2 + t / 2 = t := by ring
    have h2 : t / 2 + -(t / 2) = 0 := by ring
    rw [h1, h2, ePhase_zero]
  rw [hf, norm_mul, norm_ePhase, one_mul]
  have hdiff : ePhase (t / 2) - ePhase (-(t / 2)) =
      (2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    unfold ePhase
    have ha : 2 * (Real.pi : ℂ) * Complex.I * ((t / 2 : ℝ) : ℂ) =
        ((Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hb : 2 * (Real.pi : ℂ) * Complex.I * ((-(t / 2) : ℝ) : ℂ) =
        ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    rw [← Complex.ofReal_sin]
    ring
  rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

lemma fejerK_eq_sin_sq {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hsin : Real.sin (Real.pi * x) ≠ 0) :
    fejerK m x = (1 / (m : ℝ)) * (Real.sin (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * x)) ^ 2 := by
  unfold fejerK
  have hz1 : ePhase x - 1 ≠ 0 := by
    intro h
    have hn := norm_ePhase_sub_one_eq_two_abs_sin x
    rw [h, norm_zero] at hn
    exact hsin (abs_eq_zero.mp (by linarith))
  have hpow : ∀ j : ℕ, ePhase ((j : ℝ) * x) = ePhase x ^ j := by
    intro j
    induction j with
    | zero => simp [ePhase_zero]
    | succ j ih =>
      rw [pow_succ, ← ih, ← ePhase_add]
      congr 1; push_cast; ring
  have hgeom : (∑ j ∈ range m, ePhase ((j : ℝ) * x)) * (ePhase x - 1) = ePhase ((m : ℝ) * x) - 1 := by
    simp_rw [hpow]
    rw [geom_sum_mul (ePhase x) m, ← hpow m]
  have hnorm : ‖∑ j ∈ range m, ePhase ((j : ℝ) * x)‖ =
      |Real.sin (Real.pi * (m : ℝ) * x)| / |Real.sin (Real.pi * x)| := by
    have hmul := congrArg norm hgeom
    rw [norm_mul, norm_ePhase_sub_one_eq_two_abs_sin, norm_ePhase_sub_one_eq_two_abs_sin] at hmul
    have hsin_pos : 0 < |Real.sin (Real.pi * x)| := abs_pos.mpr hsin
    rw [eq_div_iff hsin_pos.ne']
    have hmul' : Real.pi * ((m : ℝ) * x) = Real.pi * (m : ℝ) * x := by ring
    rw [hmul'] at hmul
    linarith
  rw [hnorm, div_pow, sq_abs, sq_abs, ← div_pow]

/-- Exact Fourier expansion of the Fejér kernel `K_m`. -/
lemma fejerK_eq_fourier {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (fejerK m x : ℂ) =
      ∑ h ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
        ((1 - |(h : ℝ)| / (m : ℝ) : ℝ) : ℂ) * ePhase ((h : ℝ) * x) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold fejerK
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  have hprod : (∑ j ∈ range m, ePhase ((j : ℝ) * x)) *
      (∑ k ∈ range m, conj (ePhase ((k : ℝ) * x))) =
      ∑ p ∈ range m ×ˢ range m, ePhase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) := by
    rw [Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_ePhase, ← ePhase_add]; congr 1; push_cast; ring
  rw [hprod]
  -- Group pairs `(j, k)` by `h = j - k ∈ [-(m-1), m-1]`
  have hmaps : ∀ p ∈ range m ×ˢ range m,
      ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1) := by
    intro p hp
    have h1 := mem_range.mp (mem_product.mp hp).1
    have h2 := mem_range.mp (mem_product.mp hp).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh_bd := mem_Icc.mp hh
  have hfiber :
      ∑ p ∈ (range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
        ePhase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) =
      ((((range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℕ) : ℂ) *
        ePhase ((h : ℝ) * x) := by
    have hcongr : ∀ p ∈ (range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
        ePhase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) = ePhase ((h : ℝ) * x) := by
      intro p hp; rw [(mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  -- Count of pairs `(j, k) ∈ [0, m)^2` with `j - k = h` is `m - |h|`
  have hcard :
      ((((range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℕ) : ℝ) =
      (m : ℝ) - |(h : ℝ)| := by
    by_cases h0 : 0 ≤ h
    · let a : ℕ := h.toNat
      have ha : (a : ℤ) = h := Int.toNat_of_nonneg h0
      have ham : a < m := by omega
      have hbij : ((range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
          (range (m - a)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_product, mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [mem_filter, mem_product, mem_range] at hp₁ hp₂
          ext <;> omega
        · intro k hk
          rw [mem_range] at hk
          refine ⟨(k + a, k), ?_, rfl⟩
          simp only [mem_filter, mem_product, mem_range]
          omega
      rw [hbij, card_range, Nat.cast_sub ham.le]
      have haR : (a : ℝ) = |(h : ℝ)| := by
        rw [abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast ha
      rw [haR]
    · push_neg at h0
      let a : ℕ := (-h).toNat
      have ha : (a : ℤ) = -h := Int.toNat_of_nonneg (by omega)
      have ham : a < m := by omega
      have hbij : ((range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
          (range (m - a)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_product, mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [mem_filter, mem_product, mem_range] at hp₁ hp₂
          ext <;> omega
        · intro j hj
          rw [mem_range] at hj
          refine ⟨(j, j + a), ?_, rfl⟩
          simp only [mem_filter, mem_product, mem_range]
          omega
      rw [hbij, card_range, Nat.cast_sub ham.le]
      have haR : (a : ℝ) = |(h : ℝ)| := by
        rw [abs_of_neg (by exact_mod_cast h0)]; exact_mod_cast ha
      rw [haR]
  have hcast :
      ((((range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℕ) : ℂ) =
      (((m : ℝ) - |(h : ℝ)| : ℝ) : ℂ) := by exact_mod_cast hcard
  rw [hcast, ← mul_assoc]
  congr 1
  have hdiv : (1 : ℝ) - |(h : ℝ)| / (m : ℝ) = ((m : ℝ) - |(h : ℝ)|) / (m : ℝ) := by
    field_simp [hm_pos.ne']
  rw [hdiv]
  push_cast
  field_simp [hm_ne]

lemma fejerK_continuous (m : ℕ) : Continuous (fejerK m) := by
  unfold fejerK
  have hsum : Continuous (fun x : ℝ => ∑ j ∈ range m, ePhase ((j : ℝ) * x)) := by
    induction m with
    | zero => simpa using continuous_const
    | succ k ih =>
      have heq : (fun x : ℝ => ∑ j ∈ range (k + 1), ePhase ((j : ℝ) * x)) =
          fun x => (∑ j ∈ range k, ePhase ((j : ℝ) * x)) + ePhase ((k : ℝ) * x) := by
        ext x; exact Finset.sum_range_succ _ _
      rw [heq]
      exact ih.add (continuous_ePhase.comp (continuous_const.mul continuous_id))
  exact continuous_const.mul (hsum.norm.pow 2)

lemma fejerK_ge_of_small {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| ≤ 1 / (2 * (m : ℝ))) :
    (4 / Real.pi ^ 2) * (m : ℝ) ≤ fejerK m x := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  by_cases hsin : Real.sin (Real.pi * x) = 0
  · have hx0 : x = 0 := by
      have hpi_x : |Real.pi * x| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hhalf : |x| ≤ 1 / 2 := hx.trans (by
          rw [one_div, one_div]
          exact inv_anti₀ (by norm_num) (by linarith))
        nlinarith [Real.pi_pos]
      have hmem : Real.pi * x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := abs_le.mp hpi_x
      have hinj := Real.strictMonoOn_sin.injOn
      have h0mem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hpx0 : Real.pi * x = 0 := hinj hmem h0mem (by rw [hsin, Real.sin_zero])
      exact (mul_eq_zero.mp hpx0).resolve_left Real.pi_ne_zero
    rw [hx0, fejerK_zero hm]
    have h4pi : 4 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
      nlinarith
    nlinarith
  · rw [fejerK_eq_sin_sq hm hsin]
    have hx_pos : 0 < |x| := by
      by_contra h
      push_neg at h
      have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg x))
      rw [hx0, mul_zero, Real.sin_zero] at hsin
      exact hsin rfl
    have harg : |Real.pi * (m : ℝ) * x| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos]
      have := mul_le_mul_of_nonneg_left hx (mul_nonneg Real.pi_pos.le hm_pos.le)
      have hsimp : Real.pi * (m : ℝ) * (1 / (2 * (m : ℝ))) = Real.pi / 2 := by
        field_simp [hm_pos.ne']
      linarith
    have hnum : 2 * (m : ℝ) * |x| ≤ |Real.sin (Real.pi * (m : ℝ) * x)| := by
      have hsin_abs : |Real.sin (Real.pi * (m : ℝ) * x)| = Real.sin |Real.pi * (m : ℝ) * x| := by
        rcases le_or_gt 0 (Real.pi * (m : ℝ) * x) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
            (by linarith [abs_of_nonneg h ▸ harg, Real.pi_pos]))]
        · rw [abs_of_neg h, Real.sin_neg]
          have hpos : 0 ≤ -(Real.pi * (m : ℝ) * x) := by linarith
          have hle : -(Real.pi * (m : ℝ) * x) ≤ Real.pi := by
            linarith [abs_of_neg h ▸ harg, Real.pi_pos]
          have hsn : 0 ≤ Real.sin (-(Real.pi * (m : ℝ) * x)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
          rw [Real.sin_neg] at hsn
          exact abs_of_nonpos (by linarith)
      rw [hsin_abs]
      have hml := Real.mul_le_sin (abs_nonneg (Real.pi * (m : ℝ) * x)) harg
      have hrew : 2 / Real.pi * |Real.pi * (m : ℝ) * x| = 2 * (m : ℝ) * |x| := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos]
        field_simp [Real.pi_ne_zero]
      linarith
    have hden : |Real.sin (Real.pi * x)| ≤ Real.pi * |x| := by
      have := Real.abs_sin_le_abs (x := Real.pi * x)
      rwa [abs_mul, abs_of_pos Real.pi_pos] at this
    have hden_pos : 0 < |Real.sin (Real.pi * x)| := abs_pos.mpr hsin
    have hratio : 2 * (m : ℝ) / Real.pi ≤ |Real.sin (Real.pi * (m : ℝ) * x)| / |Real.sin (Real.pi * x)| := by
      calc 2 * (m : ℝ) / Real.pi = (2 * (m : ℝ) * |x|) / (Real.pi * |x|) := by
            field_simp [Real.pi_ne_zero, hx_pos.ne']
        _ ≤ |Real.sin (Real.pi * (m : ℝ) * x)| / (Real.pi * |x|) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ |Real.sin (Real.pi * (m : ℝ) * x)| / |Real.sin (Real.pi * x)| :=
            div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden
    have hsq : (2 * (m : ℝ) / Real.pi) ^ 2 ≤
        (Real.sin (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * x)) ^ 2 := by
      rw [← sq_abs (Real.sin (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * x)), abs_div]
      exact pow_le_pow_left₀ (by positivity) hratio 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    have hsimp : (1 / (m : ℝ)) * (2 * (m : ℝ) / Real.pi) ^ 2 = (4 / Real.pi ^ 2) * (m : ℝ) := by
      field_simp [hm_pos.ne', Real.pi_ne_zero]; ring
    linarith

lemma fejerK_le_inv_sq {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < |x|) (hx : |x| ≤ 1 / 2) :
    fejerK m x ≤ 1 / (4 * (m : ℝ) * x ^ 2) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have harg : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hsin_lb : 2 * |x| ≤ |Real.sin (Real.pi * x)| := by
    have hsin_abs : |Real.sin (Real.pi * x)| = Real.sin |Real.pi * x| := by
      rcases le_or_gt 0 (Real.pi * x) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [abs_of_nonneg h ▸ harg, Real.pi_pos]))]
      · rw [abs_of_neg h, Real.sin_neg]
        have hsn : 0 ≤ Real.sin (-(Real.pi * x)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg h ▸ harg, Real.pi_pos])
        rw [Real.sin_neg] at hsn
        exact abs_of_nonpos (by linarith)
    rw [hsin_abs]
    have hml := Real.mul_le_sin (abs_nonneg (Real.pi * x)) harg
    have hrew : 2 / Real.pi * |Real.pi * x| = 2 * |x| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; field_simp [Real.pi_ne_zero]
    linarith
  have hsin_ne : Real.sin (Real.pi * x) ≠ 0 := by
    intro h; rw [h, abs_zero] at hsin_lb; linarith
  rw [fejerK_eq_sin_sq hm hsin_ne]
  have hnum : Real.sin (Real.pi * (m : ℝ) * x) ^ 2 ≤ 1 := by
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _) (n := 2)
  have hden : 4 * x ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hsin_lb 2
    rw [mul_pow, sq_abs, sq_abs] at this; linarith
  have hquot : (Real.sin (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * x)) ^ 2 ≤ 1 / (4 * x ^ 2) := by
    rw [div_pow]
    calc Real.sin (Real.pi * (m : ℝ) * x) ^ 2 / Real.sin (Real.pi * x) ^ 2
        ≤ 1 / Real.sin (Real.pi * x) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ 1 / (4 * x ^ 2) := div_le_div_of_nonneg_left zero_le_one
          (by
            have h2 : 0 < x ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hx0
            linarith) hden
  calc (1 / (m : ℝ)) * (Real.sin (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * x)) ^ 2
      ≤ (1 / (m : ℝ)) * (1 / (4 * x ^ 2)) := mul_le_mul_of_nonneg_left hquot (by positivity)
    _ = 1 / (4 * (m : ℝ) * x ^ 2) := by ring

/-- Two-shift Fejér majorant `M_m(x) = (1/m) * (K_m(x) + K_m(x + 1/(2m)))`. -/
def twoShiftFejer (m : ℕ) (x : ℝ) : ℝ :=
  (1 / (m : ℝ)) * (fejerK m x + fejerK m (x + 1 / (2 * (m : ℝ))))

lemma twoShiftFejer_nonneg (m : ℕ) (x : ℝ) : 0 ≤ twoShiftFejer m x := by
  unfold twoShiftFejer
  exact mul_nonneg (by positivity) (add_nonneg (fejerK_nonneg m x) (fejerK_nonneg m _))

lemma twoShiftFejer_lower_small {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| ≤ 1 / (4 * (m : ℝ))) :
    4 / Real.pi ^ 2 ≤ twoShiftFejer m x := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hx2 : |x| ≤ 1 / (2 * (m : ℝ)) := hx.trans (by
    rw [one_div, one_div]; exact inv_anti₀ (by positivity) (by linarith))
  have h1 := fejerK_ge_of_small hm hx2
  have h2 := fejerK_nonneg m (x + 1 / (2 * (m : ℝ)))
  unfold twoShiftFejer
  have hsum : (4 / Real.pi ^ 2) * (m : ℝ) ≤ fejerK m x + fejerK m (x + 1 / (2 * (m : ℝ))) := by linarith
  calc 4 / Real.pi ^ 2 = (1 / (m : ℝ)) * ((4 / Real.pi ^ 2) * (m : ℝ)) := by field_simp [hm_pos.ne']
    _ ≤ (1 / (m : ℝ)) * (fejerK m x + fejerK m (x + 1 / (2 * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

lemma twoShiftFejer_lower_large {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hlo : 1 / (4 * (m : ℝ)) ≤ |x|) (hhi : |x| ≤ 1 / 2) :
    1 / (9 * Real.pi ^ 2 * ((m : ℝ) * |x|) ^ 2) ≤ twoShiftFejer m x := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hx_pos : 0 < |x| := lt_of_lt_of_le (by positivity) hlo
  have hmx : 1 / 4 ≤ (m : ℝ) * |x| := by
    have := mul_le_mul_of_nonneg_left hlo hm_pos.le
    have hrew : (m : ℝ) * (1 / (4 * (m : ℝ))) = 1 / 4 := by field_simp [hm_pos.ne']
    linarith
  have h9pi : 1 ≤ 9 * Real.pi ^ 2 * ((m : ℝ) * |x|) ^ 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : (1 / 16 : ℝ) ≤ ((m : ℝ) * |x|) ^ 2 := by nlinarith
    nlinarith
  have hinv_le1 : 1 / (9 * Real.pi ^ 2 * ((m : ℝ) * |x|) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact h9pi
  unfold twoShiftFejer
  by_cases hsin1 : Real.sin (Real.pi * x) = 0
  · -- Impossible for 0 < |x| ≤ 1/2, or handle directly via `fejerK_ge_of_small` / contradiction
    exfalso
    have harg : |Real.pi * x| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have hinj : Real.pi * x = 0 := Real.strictMonoOn_sin.injOn (abs_le.mp harg)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by rw [hsin1, Real.sin_zero])
    have hx0 : x = 0 := (mul_eq_zero.mp hinj).resolve_left Real.pi_ne_zero
    rw [hx0, abs_zero] at hx_pos
    exact lt_irrefl _ hx_pos
  · by_cases hsin2 : Real.sin (Real.pi * (x + 1 / (2 * (m : ℝ)))) = 0
    · -- Then `x + 1/(2m)` is an integer, so `fejerK m (x + 1/(2m)) = m`!
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin2
      have hk_eq : x + 1 / (2 * (m : ℝ)) = (k : ℝ) := by
        apply mul_left_cancel₀ Real.pi_ne_zero
        linarith
      have hfk : fejerK m (x + 1 / (2 * (m : ℝ))) = (m : ℝ) := by
        rw [hk_eq, show (k : ℝ) = 0 + (k : ℝ) by ring, fejerK_add_int, fejerK_zero hm]
      have h1 : (1 : ℝ) ≤ (1 / (m : ℝ)) * (fejerK m x + fejerK m (x + 1 / (2 * (m : ℝ)))) := by
        rw [hfk]
        have hnn := fejerK_nonneg m x
        calc (1 : ℝ) = (1 / (m : ℝ)) * (m : ℝ) := by field_simp [hm_pos.ne']
          _ ≤ (1 / (m : ℝ)) * (fejerK m x + (m : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact hinv_le1.trans h1
    · rw [fejerK_eq_sin_sq hm hsin1, fejerK_eq_sin_sq hm hsin2]
      have hshift : Real.sin (Real.pi * (m : ℝ) * (x + 1 / (2 * (m : ℝ)))) =
          Real.cos (Real.pi * (m : ℝ) * x) := by
        have harg : Real.pi * (m : ℝ) * (x + 1 / (2 * (m : ℝ))) =
            Real.pi * (m : ℝ) * x + Real.pi / 2 := by
          field_simp [hm_pos.ne']
        rw [harg, Real.sin_add_pi_div_two]
      rw [hshift]
      have hd1 : Real.sin (Real.pi * x) ^ 2 ≤ (3 * Real.pi * |x|) ^ 2 := by
        have h1 : |Real.sin (Real.pi * x)| ≤ Real.pi * |x| := by
          have := Real.abs_sin_le_abs (x := Real.pi * x)
          rwa [abs_mul, abs_of_pos Real.pi_pos] at this
        have h2 : |Real.sin (Real.pi * x)| ≤ 3 * Real.pi * |x| := by nlinarith [Real.pi_pos]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hd2 : Real.sin (Real.pi * (x + 1 / (2 * (m : ℝ)))) ^ 2 ≤ (3 * Real.pi * |x|) ^ 2 := by
        have h1 : |Real.sin (Real.pi * (x + 1 / (2 * (m : ℝ))))| ≤
            Real.pi * |x + 1 / (2 * (m : ℝ))| := by
          have := Real.abs_sin_le_abs (x := Real.pi * (x + 1 / (2 * (m : ℝ))))
          rwa [abs_mul, abs_of_pos Real.pi_pos] at this
        have h2 : |x + 1 / (2 * (m : ℝ))| ≤ 3 * |x| := by
          have htri := abs_add_le x (1 / (2 * (m : ℝ)))
          rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (m : ℝ)))] at htri
          have h2m : 1 / (2 * (m : ℝ)) ≤ 2 * |x| := by
            have : 1 / (2 * (m : ℝ)) = 2 * (1 / (4 * (m : ℝ))) := by ring
            linarith
          linarith
        have h3 : |Real.sin (Real.pi * (x + 1 / (2 * (m : ℝ))))| ≤ 3 * Real.pi * |x| := by
          nlinarith [Real.pi_pos]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h3 2
      have hden_pos1 : 0 < Real.sin (Real.pi * x) ^ 2 := sq_pos_of_ne_zero hsin1
      have hden_pos2 : 0 < Real.sin (Real.pi * (x + 1 / (2 * (m : ℝ)))) ^ 2 := sq_pos_of_ne_zero hsin2
      have hbig_pos : 0 < (3 * Real.pi * |x|) ^ 2 := by positivity
      have hq1 : Real.sin (Real.pi * (m : ℝ) * x) ^ 2 / (3 * Real.pi * |x|) ^ 2 ≤
          (Real.sin (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * x)) ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos1 hd1
      have hq2 : Real.cos (Real.pi * (m : ℝ) * x) ^ 2 / (3 * Real.pi * |x|) ^ 2 ≤
          (Real.cos (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * (x + 1 / (2 * (m : ℝ))))) ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos2 hd2
      have hpyth : Real.sin (Real.pi * (m : ℝ) * x) ^ 2 / (3 * Real.pi * |x|) ^ 2 +
          Real.cos (Real.pi * (m : ℝ) * x) ^ 2 / (3 * Real.pi * |x|) ^ 2 =
          1 / (9 * Real.pi ^ 2 * |x| ^ 2) := by
        rw [← add_div, Real.sin_sq_add_cos_sq]
        ring
      have hcomb : 1 / (9 * Real.pi ^ 2 * |x| ^ 2) ≤
          (Real.sin (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * x)) ^ 2 +
          (Real.cos (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * (x + 1 / (2 * (m : ℝ))))) ^ 2 := by
        linarith
      calc 1 / (9 * Real.pi ^ 2 * ((m : ℝ) * |x|) ^ 2)
          = (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (1 / (9 * Real.pi ^ 2 * |x| ^ 2))) := by
            field_simp [hm_pos.ne', Real.pi_ne_zero, hx_pos.ne']
        _ ≤ (1 / (m : ℝ)) * ((1 / (m : ℝ)) *
              ((Real.sin (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * x)) ^ 2 +
               (Real.cos (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * (x + 1 / (2 * (m : ℝ))))) ^ 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb (by positivity)) (by positivity)
        _ = _ := by ring

/-! ## Jackson Kernel and Elementary Vaaler-Type Sawtooth Approximation -/

/-- `L²`-normalization constant of the Fejér kernel `K_m`. -/
def jacksonNorm (m : ℕ) : ℝ :=
  ∑ h ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), (1 - |(h : ℝ)| / (m : ℝ)) ^ 2

lemma jacksonNorm_ge {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) / 4 ≤ jacksonNorm m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let k : ℕ := m / 2
  let S := Icc (-(k : ℤ)) (k : ℤ)
  have hsub : S ⊆ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1) := by
    intro h hh
    simp only [S, mem_Icc] at hh ⊢
    omega
  have hterm : ∀ h ∈ S, (1 / 4 : ℝ) ≤ (1 - |(h : ℝ)| / (m : ℝ)) ^ 2 := by
    intro h hh
    have hbd := mem_Icc.mp hh
    have habs : |(h : ℝ)| ≤ (m : ℝ) / 2 := by
      have hk : (k : ℝ) ≤ (m : ℝ) / 2 := by
        have : 2 * k ≤ m := Nat.mul_div_le m 2
        have : (2 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_le]
      have h1 : -((k : ℝ)) ≤ (h : ℝ) := by exact_mod_cast hbd.1
      have h2 : (h : ℝ) ≤ (k : ℝ) := by exact_mod_cast hbd.2
      constructor <;> linarith
    have hdiv : |(h : ℝ)| / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hm_pos]; linarith
    nlinarith
  have hcard : (m : ℝ) ≤ (S.card : ℝ) := by
    have hc : S.card = 2 * k + 1 := by
      dsimp only [S]
      rw [Int.card_Icc]
      omega
    rw [hc]
    have : m ≤ 2 * k + 1 := by omega
    exact_mod_cast this
  calc (m : ℝ) / 4 = (m : ℝ) * (1 / 4) := by ring
    _ ≤ (S.card : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_right hcard (by norm_num)
    _ = ∑ _h ∈ S, (1 / 4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ h ∈ S, (1 - |(h : ℝ)| / (m : ℝ)) ^ 2 := sum_le_sum hterm
    _ ≤ jacksonNorm m := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

/-- Normalized Jackson kernel `J_m(x) = K_m(x)² / jacksonNorm(m)`. -/
def jacksonJ (m : ℕ) (x : ℝ) : ℝ :=
  fejerK m x ^ 2 / jacksonNorm m

lemma jacksonJ_nonneg {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : 0 ≤ jacksonJ m x := by
  unfold jacksonJ
  have hpos : 0 < jacksonNorm m := lt_of_lt_of_le (by positivity) (jacksonNorm_ge hm)
  exact div_nonneg (sq_nonneg _) hpos.le

lemma jacksonJ_even (m : ℕ) (x : ℝ) : jacksonJ m (-x) = jacksonJ m x := by
  unfold jacksonJ; rw [fejerK_even]

lemma jacksonJ_periodic (m : ℕ) (x : ℝ) : jacksonJ m (x + 1) = jacksonJ m x := by
  unfold jacksonJ; rw [fejerK_periodic]

lemma jacksonJ_continuous (m : ℕ) : Continuous (jacksonJ m) :=
  ((fejerK_continuous m).pow 2).div_const _

lemma jacksonJ_le_inv_pow4 {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < |x|) (hx : |x| ≤ 1 / 2) :
    jacksonJ m x ≤ 1 / (4 * (m : ℝ) ^ 3 * x ^ 4) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hK := fejerK_le_inv_sq hm hx0 hx
  have hKsq : fejerK m x ^ 2 ≤ (1 / (4 * (m : ℝ) * x ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (fejerK_nonneg m x) hK 2
  have hN := jacksonNorm_ge hm
  unfold jacksonJ
  calc fejerK m x ^ 2 / jacksonNorm m
      ≤ (1 / (4 * (m : ℝ) * x ^ 2)) ^ 2 / ((m : ℝ) / 4) :=
        div_le_div₀ (by positivity) hKsq (by positivity) hN
    _ = 1 / (4 * (m : ℝ) ^ 3 * x ^ 4) := by
        have hx_ne : x ≠ 0 := abs_pos.mp hx0
        field_simp [hm_pos.ne', hx_ne]

/-- Fourier coefficients of the Jackson kernel `J_m`. -/
def jacksonCoeff (m : ℕ) (h : ℤ) : ℝ :=
  (∑ j ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
    if -(m : ℤ) + 1 ≤ h - j ∧ h - j ≤ (m : ℤ) - 1 then
      (1 - |(j : ℝ)| / (m : ℝ)) * (1 - |((h - j : ℤ) : ℝ)| / (m : ℝ))
    else 0) / jacksonNorm m

lemma jacksonJ_eq_fourier {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (jacksonJ m x : ℂ) =
      ∑ h ∈ Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2),
        (jacksonCoeff m h : ℂ) * ePhase ((h : ℝ) * x) := by
  let S := Icc (-(m : ℤ) + 1) ((m : ℤ) - 1)
  let c : ℤ → ℝ := fun j => 1 - |(j : ℝ)| / (m : ℝ)
  have hKsq : ((fejerK m x ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S ×ˢ S, ((c p.1 * c p.2 : ℝ) : ℂ) * ePhase ((((p.1 + p.2 : ℤ) : ℝ)) * x) := by
    rw [Complex.ofReal_pow, sq, fejerK_eq_fourier hm, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hph : ePhase ((j : ℝ) * x) * ePhase ((k : ℝ) * x) =
        ePhase ((((j + k : ℤ) : ℝ)) * x) := by
      rw [← ePhase_add]; congr 1; push_cast; ring
    calc ((c j : ℝ) : ℂ) * ePhase ((j : ℝ) * x) * (((c k : ℝ) : ℂ) * ePhase ((k : ℝ) * x))
        = ((c j * c k : ℝ) : ℂ) * (ePhase ((j : ℝ) * x) * ePhase ((k : ℝ) * x)) := by push_cast; ring
      _ = ((c j * c k : ℝ) : ℂ) * ePhase ((((j + k : ℤ) : ℝ)) * x) := by rw [hph]
  have hmaps : ∀ p ∈ S ×ˢ S, p.1 + p.2 ∈ Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2) := by
    intro p hp
    have h1 := mem_Icc.mp (mem_product.mp hp).1
    have h2 := mem_Icc.mp (mem_product.mp hp).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hKsq
  unfold jacksonJ
  rw [Complex.ofReal_div, hKsq, Finset.sum_div]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hfiber :
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = h),
        ((c p.1 * c p.2 : ℝ) : ℂ) * ePhase ((((p.1 + p.2 : ℤ) : ℝ)) * x) =
      ((∑ j ∈ S, if -(m : ℤ) + 1 ≤ h - j ∧ h - j ≤ (m : ℤ) - 1 then
          c j * c (h - j) else 0 : ℝ) : ℂ) * ePhase ((h : ℝ) * x) := by
    have h1 : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = h),
        ((c p.1 * c p.2 : ℝ) : ℂ) * ePhase ((((p.1 + p.2 : ℤ) : ℝ)) * x) =
        ((c p.1 * c p.2 : ℝ) : ℂ) * ePhase ((h : ℝ) * x) := by
      intro p hp; rw [(mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 2
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, S, mem_Icc] at hp ⊢
      refine ⟨hp.1.1, by omega, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [mem_filter] at hp₁ hp₂
      ext
      · exact heq
      · omega
    · intro j hj
      simp only [mem_filter, S, mem_Icc] at hj
      refine ⟨(j, h - j), ?_, rfl⟩
      simp only [mem_filter, mem_product, S, mem_Icc]
      exact ⟨⟨hj.1, hj.2⟩, by omega⟩
    · intro p hp
      have heq := (mem_filter.mp hp).2
      have hp2 : p.2 = h - p.1 := by omega
      rw [hp2]
  rw [hfiber, mul_div_right_comm, ← Complex.ofReal_div]
  rfl

lemma jacksonCoeff_zero {m : ℕ} (hm : 1 ≤ m) : jacksonCoeff m 0 = 1 := by
  unfold jacksonCoeff jacksonNorm
  have hpos : 0 < ∑ h ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), (1 - |(h : ℝ)| / (m : ℝ)) ^ 2 :=
    lt_of_lt_of_le (by positivity) (jacksonNorm_ge hm)
  have hnum : (∑ j ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
      if -(m : ℤ) + 1 ≤ 0 - j ∧ 0 - j ≤ (m : ℤ) - 1 then
        (1 - |(j : ℝ)| / (m : ℝ)) * (1 - |((0 - j : ℤ) : ℝ)| / (m : ℝ))
      else 0) =
      ∑ j ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), (1 - |(j : ℝ)| / (m : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hbd := mem_Icc.mp hj
    rw [if_pos ⟨by omega, by omega⟩]
    have habs : |((0 - j : ℤ) : ℝ)| = |(j : ℝ)| := by push_cast; simp [abs_neg]
    rw [habs, sq]
  rw [hnum, div_self hpos.ne']

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
  | insert i s hi ih =>
    have heq : (fun u => ∑ j ∈ insert i s, f j u) = fun u => f i u + ∑ j ∈ s, f j u := by
      ext u; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (mem_insert_self i s)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (mem_insert_self i s)
    have hfs : IntervalIntegrable (fun u => ∑ j ∈ s, f j u) volume a b :=
      intervalIntegrable_sum_finset s f a b (fun j hj => hf j (mem_insert_of_mem hj))
    have heq : (fun u => ∑ j ∈ insert i s, f j u) = fun u => f i u + ∑ j ∈ s, f j u := by
      ext u; exact Finset.sum_insert hi
    rw [heq, intervalIntegral.integral_add hfi hfs, Finset.sum_insert hi,
      ih (fun j hj => hf j (mem_insert_of_mem hj))]

lemma integral_jacksonJ_eq_one {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), jacksonJ m u = 1 := by
  have hC : ((∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), jacksonJ m u : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    have hrew : (∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), (jacksonJ m u : ℂ)) =
        ∫ u in (-(1 / 2) : ℝ)..(-(1 / 2) + 1 : ℝ),
          ∑ h ∈ Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2),
            (jacksonCoeff m h : ℂ) * ePhase ((h : ℝ) * u) := by
      have h12 : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by ring
      rw [h12]
      exact intervalIntegral.integral_congr fun u _ => jacksonJ_eq_fourier hm u
    rw [hrew, intervalIntegral_sum_finset]
    · simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_ePhase_int]
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp [jacksonCoeff_zero hm]
      · intro h _ hne; simp [hne]
      · intro h0
        exfalso; apply h0
        exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro h _
      exact (continuous_const.mul (continuous_ePhase.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  exact_mod_cast hC

lemma abs_jacksonCoeff_le_one {m : ℕ} (hm : 1 ≤ m) (h : ℤ) :
    |jacksonCoeff m h| ≤ 1 := by
  by_cases hh : h ∈ Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2)
  · have hint : (jacksonCoeff m h : ℂ) =
        ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), (jacksonJ m u : ℂ) * ePhase (-(h : ℝ) * u) := by
      have hrew : (∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), (jacksonJ m u : ℂ) * ePhase (-(h : ℝ) * u)) =
          ∫ u in (-(1 / 2) : ℝ)..(-(1 / 2) + 1 : ℝ),
            ∑ k ∈ Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2),
              (jacksonCoeff m k : ℂ) * ePhase (((k - h : ℤ) : ℝ) * u) := by
        have h12 : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by ring
        rw [h12]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [jacksonJ_eq_fourier hm u, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, ← ePhase_add]
        congr 2; push_cast; ring
      rw [hrew, intervalIntegral_sum_finset]
      · simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_ePhase_int]
        symm
        rw [Finset.sum_eq_single h]
        · simp
        · intro k _ hne
          have hsub : k - h ≠ 0 := sub_ne_zero.mpr hne
          simp [hsub]
        · intro habs; exact absurd hh habs
      · intro k _
        exact (continuous_const.mul (continuous_ePhase.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hnorm := congrArg norm hint
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [hnorm]
    calc ‖∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), (jacksonJ m u : ℂ) * ePhase (-(h : ℝ) * u)‖
        ≤ ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), ‖(jacksonJ m u : ℂ) * ePhase (-(h : ℝ) * u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), jacksonJ m u := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (jacksonJ_nonneg hm u),
            norm_ePhase, mul_one]
      _ = 1 := integral_jacksonJ_eq_one hm
  · unfold jacksonCoeff
    have h0 : (∑ j ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
        if -(m : ℤ) + 1 ≤ h - j ∧ h - j ≤ (m : ℤ) - 1 then
          (1 - |(j : ℝ)| / (m : ℝ)) * (1 - |((h - j : ℤ) : ℝ)| / (m : ℝ))
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjbd := mem_Icc.mp hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hh (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [h0, zero_div, abs_zero]; exact zero_le_one

/-- Fourier integral of the sawtooth function against `e(h u)` for `h ≠ 0`. -/
lemma integral_saw_ePhase (x : ℝ) (h : ℤ) :
    ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), (saw (x - u) : ℂ) * ePhase ((h : ℝ) * u) =
      if h = 0 then 0 else (Complex.I / (2 * (Real.pi : ℂ) * (h : ℂ))) * ePhase ((h : ℝ) * x) := by
  -- Change variable v = x - u, use periodicity of saw(v) * e(-h v) to shift to [0, 1]
  have hper : Function.Periodic (fun v : ℝ => (saw v : ℂ) * ePhase (-(h : ℝ) * v)) 1 := by
    intro v
    have hsaw : saw (v + 1) = saw v := by
      unfold saw
      rw [Int.floor_add_one]
      push_cast; ring
    have heph : ePhase (-(h : ℝ) * (v + 1)) = ePhase (-(h : ℝ) * v) := by
      have : -(h : ℝ) * (v + 1) = -(h : ℝ) * v + ((-h : ℤ) : ℝ) := by push_cast; ring
      rw [this, ePhase_add_int]
    dsimp only
    rw [hsaw, heph]
  have hshift' :
      (∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), (saw (x - u) : ℂ) * ePhase ((h : ℝ) * u)) =
      ePhase ((h : ℝ) * x) * ∫ v in (0 : ℝ)..(1 : ℝ), ((v - 1 / 2 : ℝ) : ℂ) * ePhase (-(h : ℝ) * v) := by
    have hcomp :
        (∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), (saw (x - u) : ℂ) * ePhase ((h : ℝ) * u)) =
        ePhase ((h : ℝ) * x) * ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
          (saw (x - u) : ℂ) * ePhase (-(h : ℝ) * (x - u)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hph : ePhase ((h : ℝ) * x) * ePhase (-(h : ℝ) * (x - u)) = ePhase ((h : ℝ) * u) := by
        rw [← ePhase_add]; congr 1; ring
      rw [← hph]; ring
    rw [hcomp]
    apply congrArg (ePhase ((h : ℝ) * x) * ·)
    rw [intervalIntegral.integral_comp_sub_left (fun v => (saw v : ℂ) * ePhase (-(h : ℝ) * v)) x]
    have hper_int := hper.intervalIntegral_add_eq (x - 1 / 2) 0
    have h1 : x - 1 / 2 + 1 = x + 1 / 2 := by ring
    have h2 : (0 : ℝ) + 1 = 1 := by ring
    have hsub : x - -(1 / 2 : ℝ) = x + 1 / 2 := by ring
    rw [h1, h2] at hper_int
    rw [hsub, hper_int]
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ v : ℝ ∂volume, v ≠ (1 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp [MeasureTheory.measure_singleton]
    filter_upwards [hne1] with v hv1 hmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
    have hv_lt : v < 1 := lt_of_le_of_ne hmem.2 hv1
    have hfl : ⌊v⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hmem.1], by norm_num; linarith⟩
    unfold saw
    rw [hfl]
    simp
  rw [hshift']
  by_cases hh : h = 0
  · subst hh
    simp only [Int.cast_zero, neg_zero, zero_mul, ePhase_zero, mul_one, ite_true]
    have h0 : ∫ v in (0 : ℝ)..(1 : ℝ), ((v - 1 / 2 : ℝ) : ℂ) = 0 := by
      rw [intervalIntegral.integral_ofReal]
      have : ∫ v in (0 : ℝ)..(1 : ℝ), (v - 1 / 2 : ℝ) = 0 := by
        rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
          integral_id, intervalIntegral.integral_const]
        norm_num
      rw [this, Complex.ofReal_zero]
    rw [h0, mul_zero]
  · rw [if_neg hh]
    let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (h : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hh
    have hrew : ∀ v : ℝ, ((v - 1 / 2 : ℝ) : ℂ) * ePhase (-(h : ℝ) * v) =
        ((v : ℂ) - 1 / 2) * Complex.exp (c * (v : ℂ)) := by
      intro v
      unfold ePhase
      push_cast
      congr 2
      dsimp only [c]; ring
    simp_rw [hrew]
    -- Integration by parts: u(v) = v - 1/2, v'(v) = exp(c v), v(v) = exp(c v) / c
    let u : ℝ → ℂ := fun v => (v : ℂ) - 1 / 2
    let u' : ℝ → ℂ := fun _ => 1
    let g : ℝ → ℂ := fun v => Complex.exp (c * (v : ℂ)) / c
    let g' : ℝ → ℂ := fun v => Complex.exp (c * (v : ℂ))
    have hu : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' v) v := fun v _ => by
      simpa only [u, u', Complex.ofRealCLM_apply, Complex.ofReal_one] using
        (Complex.ofRealCLM.hasDerivAt (x := v)).sub_const ((1 / 2 : ℂ))
    have hg : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' v) v := fun v _ => by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c v := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul c
      have h2 := h1.cexp.div_const c
      convert h2 using 1
      dsimp only [g']
      field_simp [hc]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hg
      intervalIntegrable_const ((by fun_prop : Continuous g').intervalIntegrable 0 1)
    change ePhase ((h : ℝ) * x) * (∫ v in (0 : ℝ)..(1 : ℝ), u v * g' v) = _
    rw [hibp]
    have hexp1 : Complex.exp c = 1 := by
      dsimp only [c]
      have : -2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) =
          ((-h : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hg_int : ∫ v in (0 : ℝ)..(1 : ℝ), u' v * g v = 0 := by
      dsimp only [u', g]
      simp_rw [one_mul, intervalIntegral.integral_div]
      rw [integral_exp_mul_complex hc]
      simp [hexp1]
    rw [hg_int, sub_zero]
    dsimp only [u, g]
    rw [Complex.ofReal_one, Complex.ofReal_zero, mul_one, hexp1, mul_zero, Complex.exp_zero]
    have hcoeff : ((1 : ℂ) - 1 / 2) * (1 / c) - ((0 : ℂ) - 1 / 2) * (1 / c) =
        Complex.I / (2 * (Real.pi : ℂ) * (h : ℂ)) := by
      dsimp only [c]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
      field_simp [hpi, hh', Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rw [hcoeff, mul_comm]

/-- Smoothed sawtooth trigonometric polynomial `S_m(x) = (saw * J_m)(x)`. -/
def sawSmooth (m : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), saw (x - u) * jacksonJ m u

private lemma measurable_saw_sub (y : ℝ) : Measurable (fun u : ℝ => saw (y - u)) := by
  have hsub : Measurable (fun u : ℝ => y - u) := measurable_const.sub measurable_id
  have hfl : Measurable (fun u : ℝ => (⌊y - u⌋ : ℝ)) :=
    (measurable_from_top : Measurable (fun z : ℤ => (z : ℝ))).comp (Int.measurable_floor.comp hsub)
  exact (hsub.sub hfl).sub measurable_const

lemma sawSmooth_eq_fourier {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (sawSmooth m x : ℂ) =
      ∑ h ∈ (Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2)).filter (fun h => h ≠ 0),
        ((jacksonCoeff m h : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (h : ℂ)))) *
          ePhase ((h : ℝ) * x) := by
  unfold sawSmooth
  rw [← intervalIntegral.integral_ofReal]
  have hrew : (∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), ((saw (x - u) * jacksonJ m u : ℝ) : ℂ)) =
      ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
        ∑ h ∈ Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2),
          (jacksonCoeff m h : ℂ) * ((saw (x - u) : ℂ) * ePhase ((h : ℝ) * u)) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [Complex.ofReal_mul, jacksonJ_eq_fourier hm u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => by ring
  rw [hrew, intervalIntegral_sum_finset]
  · simp_rw [intervalIntegral.integral_const_mul, integral_saw_ePhase x]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : h = 0
    · simp [hh]
    · simp [hh]; ring
  · intro h _
    have hsaw_meas : Measurable (fun u : ℝ => (saw (x - u) : ℂ)) :=
      Complex.measurable_ofReal.comp (measurable_saw_sub x)
    have hbd : ∀ u : ℝ, ‖(jacksonCoeff m h : ℂ) * ((saw (x - u) : ℂ) * ePhase ((h : ℝ) * u))‖ ≤
        |jacksonCoeff m h| := by
      intro u
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs, norm_ePhase, mul_one]
      have hsaw_bd : |saw (x - u)| ≤ 1 / 2 := by
        unfold saw
        have h1 : (⌊x - u⌋ : ℝ) ≤ x - u := Int.floor_le _
        have h2 : x - u < (⌊x - u⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (jacksonCoeff m h)]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
      (measurable_const.mul (hsaw_meas.mul
        (continuous_ePhase.comp (continuous_const.mul continuous_id)).measurable)).aestronglyMeasurable
      |jacksonCoeff m h| (Filter.Eventually.of_forall hbd)

private lemma intervalIntegrable_saw_mul_jacksonJ (m : ℕ) (y : ℝ) :
    IntervalIntegrable (fun u => saw (y - u) * jacksonJ m u) volume (-(1 / 2)) (1 / 2) := by
  have hsaw_m : Measurable (fun u : ℝ => saw (y - u)) := measurable_saw_sub y
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (jacksonJ_continuous m).continuousOn (s := Set.Icc (-(1 / 2) : ℝ) (1 / 2))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
    (hsaw_m.mul (jacksonJ_continuous m).measurable).aestronglyMeasurable (|C| + 1) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs, abs_mul]
  have hs : |saw (y - u)| ≤ 1 := by
    unfold saw
    have h1 := Int.floor_le (y - u); have h2 := Int.lt_floor_add_one (y - u)
    rw [abs_le]; constructor <;> linarith
  have hj := hC u ⟨hu.1.le, hu.2⟩; rw [Real.norm_eq_abs] at hj
  nlinarith [abs_nonneg (jacksonJ m u), abs_nonneg C, le_abs_self C]

private lemma jacksonJ_tail_integral_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / 2) :
    ∫ u in δ..(1 / 2 : ℝ), jacksonJ m u ≤ 1 / (12 * ((m : ℝ) * δ) ^ 3) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpow4 : ∫ u in δ..(1 / 2 : ℝ), (1 / (4 * (m : ℝ) ^ 3)) * u ^ (-(4 : ℤ)) ≤
      1 / (12 * ((m : ℝ) * δ) ^ 3) := by
    rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, by
      intro h0; rw [Set.uIcc_of_le hδ_le] at h0; linarith [h0.1]⟩)]
    have hnum : (((1 / 2 : ℝ) ^ ((-4 : ℤ) + 1) - δ ^ ((-4 : ℤ) + 1)) / (((-4 : ℤ) : ℝ) + 1)) =
        1 / (3 * δ ^ 3) - 8 / 3 := by
      have h1 : ((-4 : ℤ) + 1 : ℤ) = (-3 : ℤ) := by norm_num
      rw [h1, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      norm_num
      field_simp [hδ_pos.ne']
      ring
    rw [hnum]
    have hle : 1 / (3 * δ ^ 3) - 8 / 3 ≤ 1 / (3 * δ ^ 3) := by linarith
    calc (1 / (4 * (m : ℝ) ^ 3)) * (1 / (3 * δ ^ 3) - 8 / 3)
        ≤ (1 / (4 * (m : ℝ) ^ 3)) * (1 / (3 * δ ^ 3)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / (12 * ((m : ℝ) * δ) ^ 3) := by field_simp [hm_pos.ne', hδ_pos.ne']; ring
  have hcont4 : ContinuousOn (fun u : ℝ => (1 / (4 * (m : ℝ) ^ 3)) * u ^ (-(4 : ℤ)))
      (Set.Icc δ (1 / 2)) := by
    have hbase : ContinuousOn (fun u : ℝ => (1 / (4 * (m : ℝ) ^ 3)) * (u ^ 4)⁻¹)
        (Set.Icc δ (1 / 2)) :=
      continuousOn_const.mul ((continuousOn_id.pow 4).inv₀ fun u hu =>
        pow_ne_zero 4 (lt_of_lt_of_le hδ_pos hu.1).ne')
    refine hbase.congr fun u _ => ?_
    rw [zpow_neg, zpow_ofNat]
  refine (intervalIntegral.integral_mono_on hδ_le
    ((jacksonJ_continuous m).intervalIntegrable _ _)
    (hcont4.intervalIntegrable_of_Icc hδ_le) fun u hu => ?_).trans hpow4
  have hu_pos : 0 < u := lt_of_lt_of_le hδ_pos hu.1
  have hJ := jacksonJ_le_inv_pow4 hm (by rw [abs_of_pos hu_pos]; exact hu_pos)
    (by rw [abs_of_pos hu_pos]; exact hu.2)
  refine hJ.trans_eq ?_
  rw [zpow_neg, zpow_ofNat]; field_simp [hm_pos.ne', hu_pos.ne']

lemma saw_sub_sawSmooth_le {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    |saw x - sawSmooth m x| ≤ 9 * Real.pi ^ 2 * twoShiftFejer m x := by
  let y : ℝ := Int.fract x
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  have hxy : x = y + (⌊x⌋ : ℝ) := by dsimp only [y]; rw [Int.fract]; ring
  have hsaw_eq : saw x = saw y := by
    rw [hxy]; unfold saw; rw [Int.floor_add_intCast]; push_cast; ring
  have hsm_eq : sawSmooth m x = sawSmooth m y := by
    unfold sawSmooth
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1
    have : x - u = (y - u) + (⌊x⌋ : ℝ) := by linarith
    rw [this]; unfold saw; rw [Int.floor_add_intCast]; push_cast; ring
  have hM_eq : twoShiftFejer m x = twoShiftFejer m y := by
    unfold twoShiftFejer
    rw [hxy, fejerK_add_int]
    have : y + (⌊x⌋ : ℝ) + 1 / (2 * (m : ℝ)) = (y + 1 / (2 * (m : ℝ))) + (⌊x⌋ : ℝ) := by ring
    rw [this, fejerK_add_int]
  rw [hsaw_eq, hsm_eq, hM_eq]
  let z : ℝ := if y ≤ 1 / 2 then y else y - 1
  have hz_bd : |z| ≤ 1 / 2 := by
    dsimp only [z]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hMz : twoShiftFejer m y = twoShiftFejer m z := by
    dsimp only [z]
    split_ifs
    · rfl
    · unfold twoShiftFejer
      have hy1_eq : fejerK m y = fejerK m (y - 1) := by
        have h1 : y = (y - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
        conv_lhs => rw [h1]
        exact fejerK_add_int m (y - 1) 1
      have hy2_eq : fejerK m (y + 1 / (2 * (m : ℝ))) = fejerK m (y - 1 + 1 / (2 * (m : ℝ))) := by
        have h2 : y + 1 / (2 * (m : ℝ)) = (y - 1 + 1 / (2 * (m : ℝ))) + ((1 : ℤ) : ℝ) := by push_cast; ring
        conv_lhs => rw [h2]
        exact fejerK_add_int m (y - 1 + 1 / (2 * (m : ℝ))) 1
      rw [hy1_eq, hy2_eq]
  rw [hMz]
  have hδ : |z| = min y (1 - y) := by
    dsimp only [z]; split_ifs with h
    · rw [abs_of_nonneg hy0, min_eq_left (by linarith)]
    · rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  let g : ℝ → ℝ := fun u => (saw y - saw (y - u)) * jacksonJ m u
  have hg_int_full : IntervalIntegrable g volume (-(1 / 2)) (1 / 2) := by
    have h1 : IntervalIntegrable (fun u => saw y * jacksonJ m u) volume (-(1 / 2)) (1 / 2) :=
      (continuous_const.mul (jacksonJ_continuous m)).intervalIntegrable _ _
    have h2 := intervalIntegrable_saw_mul_jacksonJ m y
    have hsub : g = fun u => saw y * jacksonJ m u - saw (y - u) * jacksonJ m u := by
      ext u; dsimp only [g]; ring
    rw [hsub]; exact h1.sub h2
  have hdiff : saw y - sawSmooth m y = ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), g u := by
    have h1 : saw y = ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), saw y * jacksonJ m u := by
      rw [intervalIntegral.integral_const_mul, integral_jacksonJ_eq_one hm, mul_one]
    have hint1 : IntervalIntegrable (fun u => saw y * jacksonJ m u) volume (-(1 / 2)) (1 / 2) :=
      (continuous_const.mul (jacksonJ_continuous m)).intervalIntegrable _ _
    rw [h1, sawSmooth, ← intervalIntegral.integral_sub hint1 (intervalIntegrable_saw_mul_jacksonJ m y)]
    refine intervalIntegral.integral_congr fun u _ => by dsimp only [g]; ring
  have htriv : |saw y - sawSmooth m y| ≤ 1 := by
    rw [hdiff]
    calc |∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), g u|
        ≤ ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), |g u| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := g) (a := -(1 / 2 : ℝ)) (b := 1 / 2) (by norm_num)
      _ ≤ ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), jacksonJ m u := by
          refine intervalIntegral.integral_mono_on (by norm_num) hg_int_full.norm
            ((jacksonJ_continuous m).intervalIntegrable _ _) fun u _ => ?_
          dsimp only [g]
          rw [abs_mul, abs_of_nonneg (jacksonJ_nonneg hm u)]
          have hs : |saw y - saw (y - u)| ≤ 1 := by
            unfold saw
            have h1 := Int.floor_le y; have h2 := Int.lt_floor_add_one y
            have h3 := Int.floor_le (y - u); have h4 := Int.lt_floor_add_one (y - u)
            rw [abs_le]; constructor <;> linarith
          nlinarith [jacksonJ_nonneg hm u]
      _ = 1 := integral_jacksonJ_eq_one hm
  by_cases hsmall : |z| ≤ 1 / (4 * (m : ℝ))
  · have hlow := twoShiftFejer_lower_small hm hsmall
    calc |saw y - sawSmooth m y| ≤ 1 := htriv
      _ ≤ 9 * Real.pi ^ 2 * (4 / Real.pi ^ 2) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]; norm_num
      _ ≤ 9 * Real.pi ^ 2 * twoShiftFejer m z :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  · push_neg at hsmall
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    let δ : ℝ := |z|
    have hδ_pos : 0 < δ := lt_trans (by positivity) hsmall
    have hδ_le : δ ≤ 1 / 2 := hz_bd
    have hδ_y : δ ≤ y ∧ δ ≤ 1 - y := by
      have : δ = min y (1 - y) := hδ
      rw [this]; exact ⟨min_le_left _ _, min_le_right _ _⟩
    have hg_int : ∀ a b : ℝ, -(1 / 2) ≤ a → a ≤ b → b ≤ 1 / 2 → IntervalIntegrable g volume a b := by
      intro a b ha hab hb
      refine hg_int_full.mono_set ?_
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
      exact Set.Icc_subset_Icc ha hb
    -- Middle integral `∫_{-δ}^δ g(u) du = 0` because `g(u) = u * J_m(u)` a.e. (odd!)
    have hmid : ∫ u in (-δ)..δ, g u = 0 := by
      have hcongr : ∫ u in (-δ)..δ, g u = ∫ u in (-δ)..δ, u * jacksonJ m u := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ u : ℝ ∂volume, u ≠ δ ∧ u ≠ -δ := by
          rw [MeasureTheory.ae_iff]
          have hsub : {u : ℝ | ¬ (u ≠ δ ∧ u ≠ -δ)} ⊆ ({δ} : Set ℝ) ∪ {-δ} := by
            intro u hu; simp only [Set.mem_setOf_eq, not_and_or, not_not] at hu
            exact hu.elim (fun h => Or.inl h) (fun h => Or.inr h)
          refine measure_mono_null hsub ?_
          rw [MeasureTheory.measure_union_null_iff]
          exact ⟨MeasureTheory.measure_singleton _, MeasureTheory.measure_singleton _⟩
        filter_upwards [hne] with u ⟨hu1, _hu2⟩ hmem
        rw [Set.uIoc_of_le (by linarith)] at hmem
        have hu_lt : u < δ := lt_of_le_of_ne hmem.2 hu1
        have hlo : 0 < y - u := by linarith [hu_lt, hδ_y.1]
        have hhi : y - u < 1 := by linarith [hmem.1, hδ_y.2]
        have hfl1 : ⌊y⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hfl2 : ⌊y - u⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        dsimp only [g]; unfold saw
        rw [hfl1, hfl2]; push_cast; ring
      rw [hcongr]
      have hodd := intervalIntegral.integral_comp_neg (fun u => u * jacksonJ m u) (a := -δ) (b := δ)
      simp only [neg_neg, neg_mul, jacksonJ_even, intervalIntegral.integral_neg] at hodd
      linarith
    have hsplit : ∫ u in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), g u =
        (∫ u in (-(1 / 2) : ℝ)..(-δ), g u) + (∫ u in δ..(1 / 2 : ℝ), g u) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int (-(1 / 2)) (-δ) le_rfl (by linarith) (by linarith))
        (hg_int (-δ) δ (by linarith) (by linarith) (by linarith))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int (-(1 / 2)) δ le_rfl (by linarith) (by linarith))
        (hg_int δ (1 / 2) (by linarith) (by linarith) le_rfl)
      linarith [h1, h2, hmid]
    -- Tail integral bound: `∫_δ^(1/2) J_m(u) du ≤ 1 / (12 * (m * δ)^3)`
    have htail : ∫ u in δ..(1 / 2 : ℝ), jacksonJ m u ≤ 1 / (12 * ((m : ℝ) * δ) ^ 3) :=
      jacksonJ_tail_integral_le hm hδ_pos hδ_le
    have htail_pos : |∫ u in δ..(1 / 2 : ℝ), g u| ≤ ∫ u in δ..(1 / 2 : ℝ), jacksonJ m u := by
      calc |∫ u in δ..(1 / 2 : ℝ), g u|
          ≤ ∫ u in δ..(1 / 2 : ℝ), |g u| := by
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := g) hδ_le
        _ ≤ ∫ u in δ..(1 / 2 : ℝ), jacksonJ m u := by
            refine intervalIntegral.integral_mono_on hδ_le
              ((hg_int δ (1 / 2) (by linarith) hδ_le le_rfl).norm)
              ((jacksonJ_continuous m).intervalIntegrable _ _) fun u _ => ?_
            dsimp only [g]
            rw [abs_mul, abs_of_nonneg (jacksonJ_nonneg hm u)]
            have hs : |saw y - saw (y - u)| ≤ 1 := by
              unfold saw
              have h1 := Int.floor_le y; have h2 := Int.lt_floor_add_one y
              have h3 := Int.floor_le (y - u); have h4 := Int.lt_floor_add_one (y - u)
              rw [abs_le]; constructor <;> linarith
            nlinarith [jacksonJ_nonneg hm u]
    have htail_neg : |∫ u in (-(1 / 2) : ℝ)..(-δ), g u| ≤ ∫ u in δ..(1 / 2 : ℝ), jacksonJ m u := by
      calc |∫ u in (-(1 / 2) : ℝ)..(-δ), g u|
          ≤ ∫ u in (-(1 / 2) : ℝ)..(-δ), |g u| := by
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := g) (by linarith)
        _ ≤ ∫ u in (-(1 / 2) : ℝ)..(-δ), jacksonJ m u := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((hg_int (-(1 / 2)) (-δ) le_rfl (by linarith) (by linarith)).norm)
              ((jacksonJ_continuous m).intervalIntegrable _ _) fun u _ => ?_
            dsimp only [g]
            rw [abs_mul, abs_of_nonneg (jacksonJ_nonneg hm u)]
            have hs : |saw y - saw (y - u)| ≤ 1 := by
              unfold saw
              have h1 := Int.floor_le y; have h2 := Int.lt_floor_add_one y
              have h3 := Int.floor_le (y - u); have h4 := Int.lt_floor_add_one (y - u)
              rw [abs_le]; constructor <;> linarith
            nlinarith [jacksonJ_nonneg hm u]
        _ = ∫ u in δ..(1 / 2 : ℝ), jacksonJ m u := by
            have h := intervalIntegral.integral_comp_neg (jacksonJ m) (a := -(1 / 2)) (b := -δ)
            simp only [neg_neg, jacksonJ_even] at h
            exact h
    have htot : |saw y - sawSmooth m y| ≤ 1 / (6 * ((m : ℝ) * δ) ^ 3) := by
      rw [hdiff, hsplit]
      calc |(∫ u in (-(1 / 2) : ℝ)..(-δ), g u) + (∫ u in δ..(1 / 2 : ℝ), g u)|
          ≤ |∫ u in (-(1 / 2) : ℝ)..(-δ), g u| + |∫ u in δ..(1 / 2 : ℝ), g u| := abs_add_le _ _
        _ ≤ 1 / (12 * ((m : ℝ) * δ) ^ 3) + 1 / (12 * ((m : ℝ) * δ) ^ 3) := by
            linarith [htail_neg, htail_pos, htail]
        _ = 1 / (6 * ((m : ℝ) * δ) ^ 3) := by ring
    have hmd : 1 / 4 ≤ (m : ℝ) * δ := by
      have := mul_le_mul_of_nonneg_left hsmall.le hm_pos.le
      have hrew : (m : ℝ) * (1 / (4 * (m : ℝ))) = 1 / 4 := by field_simp [hm_pos.ne']
      linarith
    have hcube_le_sq : 1 / (6 * ((m : ℝ) * δ) ^ 3) ≤ 1 / ((m : ℝ) * δ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hlow := twoShiftFejer_lower_large hm hsmall.le hz_bd
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 9 * Real.pi ^ 2)
    have hsimp : 9 * Real.pi ^ 2 * (1 / (9 * Real.pi ^ 2 * ((m : ℝ) * δ) ^ 2)) =
        1 / ((m : ℝ) * δ) ^ 2 := by
      field_simp [Real.pi_ne_zero, hm_pos.ne', hδ_pos.ne']
    linarith

/-! ## Complex-Weighted Vaaler Sawtooth Difference Bound -/

/-- Vaaler-type exponential sum reduction for weighted differences of sawtooth values. -/
theorem vaaler_saw_diff_bound {H : ℕ} (hH : 2 ≤ H) (s : Finset ℕ)
    (w : ℕ → ℝ) (z : ℕ → ℂ) (θ₀ θ₁ : ℕ → ℝ)
    (hw : ∀ n ∈ s, 0 ≤ w n) (hz : ∀ n ∈ s, ‖z n‖ = 1) :
    ‖∑ n ∈ s, (w n : ℂ) * z n * ((saw (θ₁ n) - saw (θ₀ n) : ℝ) : ℂ)‖ ≤
      (∑ h ∈ (Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
        (1 / (2 * Real.pi * |(h : ℝ)|)) *
          ‖∑ n ∈ s, (w n : ℂ) * z n * (ePhase ((h : ℝ) * θ₁ n) - ePhase ((h : ℝ) * θ₀ n))‖) +
      (54 * Real.pi ^ 2 / (H : ℝ)) *
        (∑ h ∈ Icc (-(H : ℤ)) H,
          (‖∑ n ∈ s, (w n : ℂ) * ePhase ((h : ℝ) * θ₁ n)‖ +
           ‖∑ n ∈ s, (w n : ℂ) * ePhase ((h : ℝ) * θ₀ n)‖)) := by
  let m : ℕ := H / 2 + 1
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hm_deg : 2 * (m : ℤ) - 2 ≤ (H : ℤ) := by dsimp only [m]; omega
  have hm_ge : (H : ℝ) / 3 ≤ (m : ℝ) := by
    have : H ≤ 3 * m := by dsimp only [m]; omega
    have : (H : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
    linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  let A := fun t : ℝ => sawSmooth m t
  let R := fun t : ℝ => saw t - A t
  have hsep :
      (∑ n ∈ s, (w n : ℂ) * z n * ((saw (θ₁ n) - saw (θ₀ n) : ℝ) : ℂ)) =
      (∑ n ∈ s, (w n : ℂ) * z n * ((A (θ₁ n) - A (θ₀ n) : ℝ) : ℂ)) +
      (∑ n ∈ s, (w n : ℂ) * z n * ((R (θ₁ n) - R (θ₀ n) : ℝ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [R]; push_cast; ring
  rw [hsep]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Main Fourier part from `A = sawSmooth m`
    let modes_m := (Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2)).filter (fun h => h ≠ 0)
    let modes_H := (Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0)
    have hsub : modes_m ⊆ modes_H := by
      intro h hh
      simp only [modes_m, modes_H, mem_filter, mem_Icc] at hh ⊢
      exact ⟨⟨by omega, by omega⟩, hh.2⟩
    have hswap :
        (∑ n ∈ s, (w n : ℂ) * z n * ((A (θ₁ n) - A (θ₀ n) : ℝ) : ℂ)) =
        ∑ h ∈ modes_m, ((jacksonCoeff m h : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (h : ℂ)))) *
          (∑ n ∈ s, (w n : ℂ) * z n * (ePhase ((h : ℝ) * θ₁ n) - ePhase ((h : ℝ) * θ₀ n))) := by
      have hterm : ∀ n ∈ s,
          (w n : ℂ) * z n * ((A (θ₁ n) - A (θ₀ n) : ℝ) : ℂ) =
          ∑ h ∈ modes_m, ((jacksonCoeff m h : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (h : ℂ)))) *
            ((w n : ℂ) * z n * (ePhase ((h : ℝ) * θ₁ n) - ePhase ((h : ℝ) * θ₀ n))) := by
        intro n _
        rw [Complex.ofReal_sub, sawSmooth_eq_fourier hm1 (θ₁ n), sawSmooth_eq_fourier hm1 (θ₀ n),
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun h hh => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity))
    rw [norm_mul, norm_mul, norm_div, Complex.norm_I, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]
    have hc := abs_jacksonCoeff_le_one hm1 h
    calc |jacksonCoeff m h| * (1 / (2 * Real.pi * |(h : ℝ)|)) * _
        ≤ 1 * (1 / (2 * Real.pi * |(h : ℝ)|)) * _ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  · -- Error part bounded by `9 π² * twoShiftFejer m`
    have htri : ‖∑ n ∈ s, (w n : ℂ) * z n * ((R (θ₁ n) - R (θ₀ n) : ℝ) : ℂ)‖ ≤
        9 * Real.pi ^ 2 * ((∑ n ∈ s, w n * twoShiftFejer m (θ₁ n)) +
          (∑ n ∈ s, w n * twoShiftFejer m (θ₀ n))) := by
      calc _ ≤ ∑ n ∈ s, ‖(w n : ℂ) * z n * ((R (θ₁ n) - R (θ₀ n) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ s, 9 * Real.pi ^ 2 * (w n * twoShiftFejer m (θ₁ n) + w n * twoShiftFejer m (θ₀ n)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw n hn),
              hz n hn, mul_one, Complex.norm_real, Real.norm_eq_abs]
            have h1 := saw_sub_sawSmooth_le hm1 (θ₁ n)
            have h2 := saw_sub_sawSmooth_le hm1 (θ₀ n)
            have hsub : |R (θ₁ n) - R (θ₀ n)| ≤ |R (θ₁ n)| + |R (θ₀ n)| := abs_sub _ _
            nlinarith [hw n hn]
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    -- Expand `∑ n ∈ s, w n * twoShiftFejer m (θ n)` into Fourier modes of `fejerK m`
    have hexp_M : ∀ θ : ℕ → ℝ,
        ∑ n ∈ s, w n * twoShiftFejer m (θ n) ≤
        (2 / (m : ℝ)) * ∑ h ∈ Icc (-(H : ℤ)) H, ‖∑ n ∈ s, (w n : ℂ) * ePhase ((h : ℝ) * θ n)‖ := by
      intro θ
      let S_m := Icc (-(m : ℤ) + 1) ((m : ℤ) - 1)
      have hsub_m : S_m ⊆ Icc (-(H : ℤ)) H := by
        intro h hh; simp only [S_m, mem_Icc] at hh ⊢; omega
      have hsum_nn : 0 ≤ ∑ n ∈ s, w n * twoShiftFejer m (θ n) :=
        sum_nonneg fun n hn => mul_nonneg (hw n hn) (twoShiftFejer_nonneg m _)
      have hC : ((∑ n ∈ s, w n * twoShiftFejer m (θ n) : ℝ) : ℂ) =
          ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ h ∈ S_m,
            (((1 - |(h : ℝ)| / (m : ℝ) : ℝ) : ℂ) * (1 + ePhase ((h : ℝ) / (2 * (m : ℝ))))) *
              (∑ n ∈ s, (w n : ℂ) * ePhase ((h : ℝ) * θ n)) := by
        rw [Complex.ofReal_sum]
        have hterm : ∀ n ∈ s, ((w n * twoShiftFejer m (θ n) : ℝ) : ℂ) =
            ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ h ∈ S_m,
              (((1 - |(h : ℝ)| / (m : ℝ) : ℝ) : ℂ) * (1 + ePhase ((h : ℝ) / (2 * (m : ℝ))))) *
                ((w n : ℂ) * ePhase ((h : ℝ) * θ n)) := by
          intro n _
          unfold twoShiftFejer
          rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_add,
            fejerK_eq_fourier hm1 (θ n), fejerK_eq_fourier hm1 (θ n + 1 / (2 * (m : ℝ))),
            ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          have hph : ePhase ((h : ℝ) * (θ n + 1 / (2 * (m : ℝ)))) =
              ePhase ((h : ℝ) * θ n) * ePhase ((h : ℝ) / (2 * (m : ℝ))) := by
            rw [← ePhase_add]; congr 1; ring
          rw [hph]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
      have hnorm := congrArg norm hC
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum_nn, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))] at hnorm
      rw [hnorm]
      have hS_le : ‖∑ h ∈ S_m,
          (((1 - |(h : ℝ)| / (m : ℝ) : ℝ) : ℂ) * (1 + ePhase ((h : ℝ) / (2 * (m : ℝ))))) *
            (∑ n ∈ s, (w n : ℂ) * ePhase ((h : ℝ) * θ n))‖ ≤
          2 * ∑ h ∈ Icc (-(H : ℤ)) H, ‖∑ n ∈ s, (w n : ℂ) * ePhase ((h : ℝ) * θ n)‖ := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun h hh => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun _ _ _ => by positivity)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hbd := mem_Icc.mp hh
        have hc1 : |1 - |(h : ℝ)| / (m : ℝ)| ≤ 1 := by
          have habs : |(h : ℝ)| ≤ (m : ℝ) := by
            rw [abs_le]
            constructor
            · exact_mod_cast (by omega : -(m : ℤ) ≤ h)
            · exact_mod_cast (by omega : h ≤ (m : ℤ))
          have hdiv : |(h : ℝ)| / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr habs
          rw [abs_of_nonneg (by linarith)]
          linarith [div_nonneg (abs_nonneg (h : ℝ)) hm_pos.le]
        have hc2 : ‖(1 : ℂ) + ePhase ((h : ℝ) / (2 * (m : ℝ)))‖ ≤ 2 := by
          calc ‖(1 : ℂ) + ePhase ((h : ℝ) / (2 * (m : ℝ)))‖
              ≤ ‖(1 : ℂ)‖ + ‖ePhase ((h : ℝ) / (2 * (m : ℝ)))‖ := norm_add_le _ _
            _ = 2 := by rw [norm_one, norm_ePhase]; norm_num
        have hprod : |1 - |(h : ℝ)| / (m : ℝ)| * ‖(1 : ℂ) + ePhase ((h : ℝ) / (2 * (m : ℝ)))‖ ≤ 2 := by
          nlinarith [abs_nonneg (1 - |(h : ℝ)| / (m : ℝ)), norm_nonneg ((1 : ℂ) + ePhase ((h : ℝ) / (2 * (m : ℝ))))]
        exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      calc (1 / (m : ℝ)) * _ ≤ (1 / (m : ℝ)) * (2 * ∑ h ∈ Icc (-(H : ℤ)) H, _) :=
            mul_le_mul_of_nonneg_left hS_le (by positivity)
        _ = (2 / (m : ℝ)) * _ := by ring
    have h1 := hexp_M θ₁
    have h0 := hexp_M θ₀
    have h2m : 9 * Real.pi ^ 2 * (2 / (m : ℝ)) ≤ 54 * Real.pi ^ 2 / (H : ℝ) := by
      have hinv : 1 / (m : ℝ) ≤ 3 / (H : ℝ) := by
        rw [div_le_div_iff₀ hm_pos hH_pos]; linarith
      calc 9 * Real.pi ^ 2 * (2 / (m : ℝ))
          = 18 * Real.pi ^ 2 * (1 / (m : ℝ)) := by ring
        _ ≤ 18 * Real.pi ^ 2 * (3 / (H : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 54 * Real.pi ^ 2 / (H : ℝ) := by ring
    calc ‖∑ n ∈ s, (w n : ℂ) * z n * ((R (θ₁ n) - R (θ₀ n) : ℝ) : ℂ)‖
        ≤ 9 * Real.pi ^ 2 * ((∑ n ∈ s, w n * twoShiftFejer m (θ₁ n)) +
            (∑ n ∈ s, w n * twoShiftFejer m (θ₀ n))) := htri
      _ ≤ 9 * Real.pi ^ 2 * ((2 / (m : ℝ)) * ∑ h ∈ Icc (-(H : ℤ)) H,
              (‖∑ n ∈ s, (w n : ℂ) * ePhase ((h : ℝ) * θ₁ n)‖ +
               ‖∑ n ∈ s, (w n : ℂ) * ePhase ((h : ℝ) * θ₀ n)‖)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Finset.sum_add_distrib, mul_add]
          exact add_le_add h1 h0
      _ = (9 * Real.pi ^ 2 * (2 / (m : ℝ))) * _ := by ring
      _ ≤ (54 * Real.pi ^ 2 / (H : ℝ)) * _ :=
          mul_le_mul_of_nonneg_right h2m (sum_nonneg fun _ _ => by positivity)

/-! ## Finite Abel Summation for Power-Shift Differences -/

/-- Finite Abel summation stripping a decreasing envelope from a family of exponential sums. -/
theorem abel_shift_phase_bound {a b : ℕ} (hab : a < b) (S : Finset ℕ) (hS : ∀ h ∈ S, 0 < h)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (coeff : ℕ → ℂ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ r ∈ Ioc a b,
      ∑ h ∈ S, ‖∑ n ∈ Ioc a r, coeff n * ePhase ((h : ℝ) * (n : ℝ) ^ γ)‖ ≤ P) :
    ∑ h ∈ S, (1 / (h : ℝ)) *
      ‖∑ n ∈ Ioc a b, coeff n * (ePhase ((h : ℝ) * ((n : ℝ) + 1) ^ γ) -
        ePhase ((h : ℝ) * (n : ℝ) ^ γ))‖ ≤
      2 * Real.pi * ((a : ℝ) + 1) ^ (γ - 1) * P := by
  let inc : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ γ - (n : ℝ) ^ γ
  have hinc_nn : ∀ n : ℕ, 0 ≤ inc n := fun n => by
    dsimp only [inc]
    exact sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) hγ.le)
  have hinc_anti : ∀ n : ℕ, inc (n + 1) ≤ inc n := fun n => by
    dsimp only [inc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_add, Real.one_rpow, Real.zero_rpow hγ.ne', sub_zero]
      have hhi := (rpow_increment_bounds hγ hγ1 (by norm_num : (0 : ℝ) < 1)).2
      simp only [Real.one_rpow, mul_one] at hhi
      push_cast
      rw [Real.one_rpow]
      linarith
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hlo := (rpow_increment_bounds hγ hγ1 hn_pos).1
      have hhi := (rpow_increment_bounds hγ hγ1 (by linarith : (0 : ℝ) < (n : ℝ) + 1)).2
      push_cast
      linarith
  have hinc_a1 : inc (a + 1) ≤ ((a : ℝ) + 1) ^ (γ - 1) := by
    have hhi := (rpow_increment_bounds hγ hγ1 (by positivity : (0 : ℝ) < (a : ℝ) + 1)).2
    have h1 : γ * ((a : ℝ) + 1) ^ (γ - 1) ≤ ((a : ℝ) + 1) ^ (γ - 1) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ1 (Real.rpow_nonneg (by positivity) _)
    dsimp only [inc]
    push_cast
    linarith
  let W : ℕ → ℕ → ℂ := fun h n => (ePhase ((h : ℝ) * inc n) - 1) / (h : ℂ)
  let Z : ℕ → ℕ → ℂ := fun h n => coeff n * ePhase ((h : ℝ) * (n : ℝ) ^ γ)
  let V : ℕ → ℝ := fun n => 2 * Real.pi * inc n
  have hW_lip : ∀ h ∈ S, ∀ u v : ℝ,
      ‖(ePhase ((h : ℝ) * u) - 1) / (h : ℂ) - (ePhase ((h : ℝ) * v) - 1) / (h : ℂ)‖ ≤
        2 * Real.pi * |u - v| := by
    intro h hh u v
    have hh_pos : (0 : ℝ) < h := by exact_mod_cast hS h hh
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ hh_pos]
    have h1 := norm_ePhase_sub_le ((h : ℝ) * u) ((h : ℝ) * v)
    rw [← mul_sub, abs_mul, abs_of_pos hh_pos] at h1
    linarith
  have hW_end : ∀ h ∈ S, ‖W h b‖ ≤ V b := by
    intro h hh
    have h0 := hW_lip h hh (inc b) 0
    simp only [mul_zero, ePhase_zero, sub_self, zero_div, sub_zero, abs_of_nonneg (hinc_nn b)] at h0
    exact h0
  have hW_diff : ∀ h ∈ S, ∀ n : ℕ, ‖W h (n + 1) - W h n‖ ≤ V n - V (n + 1) := by
    intro h hh n
    have h1 := hW_lip h hh (inc (n + 1)) (inc n)
    have hle := hinc_anti n
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at h1
    dsimp only [W, V]
    linarith
  -- Apply finite Abel summation to each `h ∈ S`
  let pref : ℕ → ℕ → ℂ := fun h r => ∑ n ∈ Ioc a r, Z h n
  have hparts : ∀ h ∈ S,
      (∑ n ∈ Ioc a b, W h n * Z h n) =
        W h b * pref h b - ∑ n ∈ Ioc a (b - 1), (W h (n + 1) - W h n) * pref h n := by
    intro h _
    let f : ℕ → ℂ := fun n => if a < n then Z h n else 0
    have hpf : ∀ r : ℕ, ∑ n ∈ range (r + 1), f n = pref h r := by
      intro r
      dsimp only [f, pref]
      rw [← Finset.sum_filter]
      congr 1; ext n; simp only [mem_filter, mem_range, mem_Ioc]; omega
    have h0 : pref h a = 0 := by simp [pref]
    calc ∑ n ∈ Ioc a b, W h n * Z h n
        = ∑ n ∈ Ioc a b, W h n * f n :=
          Finset.sum_congr rfl fun n hn => by simp [f, (mem_Ioc.mp hn).1]
      _ = _ := by
          simpa only [hpf, h0, smul_eq_mul, mul_zero, sub_zero] using
            Finset.sum_Ioc_by_parts (W h) f hab
  have htele : ∑ n ∈ Ioc a (b - 1), (V n - V (n + 1)) = V (a + 1) - V b := by
    have heq : Ioc a (b - 1) = Ico (a + 1) b := by
      ext n; simp only [mem_Ioc, mem_Ico]; omega
    rw [heq]
    simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun n => -V n) (show a + 1 ≤ b by omega)
  have hrewrite : ∀ h ∈ S,
      (1 / (h : ℝ)) * ‖∑ n ∈ Ioc a b, coeff n * (ePhase ((h : ℝ) * ((n : ℝ) + 1) ^ γ) -
        ePhase ((h : ℝ) * (n : ℝ) ^ γ))‖ =
      ‖∑ n ∈ Ioc a b, W h n * Z h n‖ := by
    intro h hh
    have hh_pos : (0 : ℝ) < h := by exact_mod_cast hS h hh
    have hterm : ∀ n : ℕ, W h n * Z h n =
        (coeff n * (ePhase ((h : ℝ) * ((n : ℝ) + 1) ^ γ) -
          ePhase ((h : ℝ) * (n : ℝ) ^ γ))) / (h : ℂ) := by
      intro n
      dsimp only [W, Z, inc]
      have hph : ePhase ((h : ℝ) * (((n : ℝ) + 1) ^ γ - (n : ℝ) ^ γ)) *
          ePhase ((h : ℝ) * (n : ℝ) ^ γ) = ePhase ((h : ℝ) * ((n : ℝ) + 1) ^ γ) := by
        rw [← ePhase_add]; congr 1; ring
      rw [div_mul_eq_mul_div]
      congr 1
      calc (ePhase ((h : ℝ) * (((n : ℝ) + 1) ^ γ - (n : ℝ) ^ γ)) - 1) *
            (coeff n * ePhase ((h : ℝ) * (n : ℝ) ^ γ))
          = coeff n * (ePhase ((h : ℝ) * (((n : ℝ) + 1) ^ γ - (n : ℝ) ^ γ)) *
              ePhase ((h : ℝ) * (n : ℝ) ^ γ) - ePhase ((h : ℝ) * (n : ℝ) ^ γ)) := by ring
        _ = coeff n * (ePhase ((h : ℝ) * ((n : ℝ) + 1) ^ γ) - ePhase ((h : ℝ) * (n : ℝ) ^ γ)) := by
            rw [hph]
    simp_rw [hterm, ← Finset.sum_div, norm_div, Complex.norm_natCast]
    ring
  rw [Finset.sum_congr rfl hrewrite]
  have hnorm_le : ∀ h ∈ S, ‖∑ n ∈ Ioc a b, W h n * Z h n‖ ≤
      V b * ‖pref h b‖ + ∑ n ∈ Ioc a (b - 1), (V n - V (n + 1)) * ‖pref h n‖ := by
    intro h hh
    rw [hparts h hh]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hW_end h hh) (norm_nonneg _)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hW_diff h hh n) (norm_nonneg _)
  calc ∑ h ∈ S, ‖∑ n ∈ Ioc a b, W h n * Z h n‖
      ≤ ∑ h ∈ S, (V b * ‖pref h b‖ + ∑ n ∈ Ioc a (b - 1), (V n - V (n + 1)) * ‖pref h n‖) :=
        Finset.sum_le_sum hnorm_le
    _ = V b * (∑ h ∈ S, ‖pref h b‖) +
        ∑ n ∈ Ioc a (b - 1), (V n - V (n + 1)) * (∑ h ∈ S, ‖pref h n‖) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ V b * P + ∑ n ∈ Ioc a (b - 1), (V n - V (n + 1)) * P := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left (hp b (mem_Ioc.mpr ⟨hab, le_rfl⟩))
            (mul_nonneg (by positivity) (hinc_nn b)))
          (Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
            (hp n (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans (Nat.sub_le _ _)⟩))
            (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hinc_anti n) (by positivity))))
    _ = V (a + 1) * P := by rw [← Finset.sum_mul, htele]; ring
    _ ≤ 2 * Real.pi * ((a : ℝ) + 1) ^ (γ - 1) * P := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinc_a1 (by positivity)) hP

end

end Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares
