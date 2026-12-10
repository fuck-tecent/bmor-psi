import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRHLogDeriv

namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

open Complex Real Set Filter MeasureTheory Metric ArithmeticFunction
open scoped BigOperators Topology Classical

noncomputable section

/-! ## Riesz-Mean Mellin Inversion and Vertical Contour Shift -/

private def rieszKernel : ℝ → ℂ :=
  (Ioc 0 1).indicator (fun t => 1 - (t : ℂ))

private lemma hasMellin_rieszKernel {s : ℂ} (hs : 0 < s.re) :
    HasMellin rieszKernel s (1 / (s * (s + 1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0 < s.re + (1 : ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2, h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1 : ℂ)) t -
      (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) = rieszKernel := by
    ext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [rieszKernel, ht]
  rw [he] at hh
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  rwa [heval] at hh

private lemma rieszKernel_eq_max {x : ℝ} (hx : 0 < x) :
    rieszKernel x = ((max (1 - x) 0 : ℝ) : ℂ) := by
  by_cases hx1 : x ≤ 1
  · simp [rieszKernel, Set.mem_Ioc, hx, hx1]
  · simp [rieszKernel, Set.mem_Ioc, hx, hx1, max_eq_right (by linarith : 1 - x ≤ (0 : ℝ))]

private lemma rieszKernel_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun y : ℝ => ((max (1 - y) 0 : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun y : ℝ => ((max (1 - y) 0 : ℝ) : ℂ)) x by fun_prop).congr he.symm

private lemma rieszDenominator_bound {s : ℂ} (hs : 1 ≤ s.re) :
    ‖1 / (s * (s + 1))‖ ≤ 2 / (1 + s.im ^ 2) := by
  have ha : 1 ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1 ≤ ‖s + 1‖ := by have h := Complex.re_le_norm (s + 1); simp at h; linarith
  have hai : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hp : 1 ≤ ‖s‖ * ‖s + 1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    simpa only [← sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div, norm_one, norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (by positivity : 0 < 1 + s.im ^ 2)).mpr
  nlinarith

private lemma rieszDenominator_bound_half {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖1 / (s * (s + 1))‖ ≤ 4 / (1 + s.im ^ 2) := by
  have ha : 1 / 2 ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1 ≤ ‖s + 1‖ := by have h := Complex.re_le_norm (s + 1); simp at h; linarith
  have hai : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hp : 1 / 2 ≤ ‖s‖ * ‖s + 1‖ := by nlinarith
  have hpi : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    simpa only [← sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div, norm_one, norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (by positivity : 0 < 1 + s.im ^ 2)).mpr
  nlinarith

private lemma rieszDenominator_verticalIntegrable {σ : ℝ} (hσ : 1 ≤ σ) :
    VerticalIntegrable (fun s : ℂ => 1 / (s * (s + 1))) σ := by
  have hne (t : ℝ) : (σ : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne1 (t : ℝ) : (σ : ℂ) + (t : ℂ) * I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hlin : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hden : Continuous (fun t : ℝ => ((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)) :=
    hlin.mul (hlin.add continuous_const)
  have hm : Continuous (fun t : ℝ => (1 : ℂ) / (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1))) := by
    have hinv : Continuous (fun t : ℝ => (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1))⁻¹) :=
      hden.inv₀ (fun t => mul_ne_zero (hne t) (hne1 t))
    simpa only [one_div] using hinv
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
  have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
  have hb := rieszDenominator_bound (s := (σ : ℂ) + (t : ℂ) * I) (by rw [hre]; exact hσ)
  rw [him, div_eq_mul_inv] at hb
  exact hb

private lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
    mellinInv σ (fun s : ℂ => 1 / (s * (s + 1))) x = rieszKernel x := by
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ + t * I) = 1 / ((σ + t * I) * (σ + t * I + 1)) :=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [← mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv, hm]

private lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n / (s * (s + 1))) y =
      if n = 0 then 0 else a n * rieszKernel ((n : ℝ) * y) := by
  by_cases hn : n = 0
  · simp [hn, mellinInv]
  rw [ite_eq_right hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [← hi]
  simp only [mellinInv, LSeries.term_of_ne_zero hn, smul_eq_mul, Complex.real_smul]
  rw [mul_left_comm (a n) ((1 / (2 * π) : ℝ) : ℂ)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast, Complex.cpow_neg]
  ring

private lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0 < y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) * (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖ =
      (y ^ (-σ) * ‖LSeries.term a (σ : ℂ) n‖) * ‖1 / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))‖ := by
  simp only [norm_mul, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero, LSeries.norm_term_eq]
  ring

private lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y : ℂ) ^ (-((σ : ℂ) + t * I)) *
        (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) *
        (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y : ℂ) ^ (-((σ : ℂ) + t * I)) *
      (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))) := by
    have hz (t : ℝ) : (σ : ℂ) + t * I ≠ 0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ : ℂ) + t * I + 1 ≠ 0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ : ℂ) + t * I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n = 0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0 : ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ : ℂ) + t * I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) *
      (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖) := by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [riesz_inverse_integrand_norm hy, integral_const_mul]
  exact (ha.norm.mul_left (y ^ (-σ))).mul_right _

private lemma mellinInv_LSeries_riesz {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    mellinInv σ (fun s => LSeries a s / (s * (s + 1))) y =
      ∑' n : ℕ, if n = 0 then 0 else a n * rieszKernel ((n : ℝ) * y) := by
  obtain ⟨hi, hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv, smul_eq_mul, Complex.real_smul]
  simp only [LSeries, ← tsum_div_const, ← tsum_mul_left]
  rw [← he, ← tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n

private lemma rieszSum_mellinInv_Icc {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    mellinInv σ (fun s => LSeries a s / (s * (s + 1))) (1 / x) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) := by
  classical
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hn0' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0 < (n : ℝ) * (1 / x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n : ℝ) * (1 / x) ≤ 1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [ite_eq_right hn0, rieszKernel,
      Set.indicator_of_mem (show (n : ℝ) * (1 / x) ∈ Ioc (0 : ℝ) 1 from ⟨hm0, hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    have hnx : x < (n : ℝ) := by
      have hnot : ¬ n ≤ ⌊x⌋₊ := by
        intro h
        exact hn (Finset.mem_Icc.mpr ⟨by omega, h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬ (n : ℝ) * (1 / x) ≤ 1 := by
      rw [mul_one_div]
      exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [ite_eq_right hn0, rieszKernel,
      Set.indicator_of_notMem (show (n : ℝ) * (1 / x) ∉ Ioc (0 : ℝ) 1 from fun h => hm1 h.2),
      mul_zero]

private lemma log_one_add_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ 2 * Real.sqrt t := by
  have h1 : 1 + Real.sqrt t ≤ Real.exp (Real.sqrt t) := by
    linarith [Real.add_one_le_exp (Real.sqrt t)]
  have h2 : 1 + t ≤ (1 + Real.sqrt t) ^ 2 := by
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
    nlinarith [Real.sqrt_nonneg t]
  have h3 : 1 + t ≤ Real.exp (2 * Real.sqrt t) := by
    calc
      1 + t ≤ (1 + Real.sqrt t) ^ 2 := h2
      _ ≤ (Real.exp (Real.sqrt t)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * Real.sqrt t) := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h3

private lemma integral_rpow_tail_abs :
    Integrable (fun u : ℝ => if 1 < |u| then 2 * |u| ^ (-(3 / 2 : ℝ)) else 0) ∧
    (∫ u : ℝ, if 1 < |u| then 2 * |u| ^ (-(3 / 2 : ℝ)) else 0) = 8 := by
  let g : ℝ → ℝ := fun u => if 1 < |u| then 2 * |u| ^ (-(3 / 2 : ℝ)) else 0
  have hpos_int : IntegrableOn (fun u : ℝ => 2 * u ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul 2
  have hpos_val : (∫ u in Ioi (1 : ℝ), 2 * u ^ (-(3 / 2 : ℝ))) = 4 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one]
    norm_num
  have hset : {u : ℝ | 1 < |u|} = Ioi (1 : ℝ) ∪ Iio (-1 : ℝ) := by
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Ioi (1 : ℝ)) (Iio (-1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    simp only [mem_Ioi, mem_Iio] at h1 h2
    linarith
  have hg_ind : g = ({u : ℝ | 1 < |u|}).indicator (fun u : ℝ => 2 * |u| ^ (-(3 / 2 : ℝ))) := by
    funext u
    by_cases hu : 1 < |u| <;> simp [g, Set.indicator, hu]
  have hpos_g : IntegrableOn (fun u : ℝ => 2 * |u| ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) :=
    hpos_int.congr_fun (fun u hu => by rw [abs_of_pos (lt_trans zero_lt_one hu)]) measurableSet_Ioi
  have hneg_g : IntegrableOn (fun u : ℝ => 2 * |u| ^ (-(3 / 2 : ℝ))) (Iio (-1 : ℝ)) := by
    have hcomp : Integrable (fun u : ℝ => (Ioi (1 : ℝ)).indicator (fun t : ℝ => 2 * |t| ^ (-(3 / 2 : ℝ))) (-u)) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hpos_g).comp_neg
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine hcomp.congr (.of_forall fun u => ?_)
    by_cases hu : u < -1
    · have h1 : u ∈ Iio (-1 : ℝ) := hu
      have h2 : -u ∈ Ioi (1 : ℝ) := by simp [mem_Ioi]; linarith
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : u ∉ Iio (-1 : ℝ) := hu
      have h2 : -u ∉ Ioi (1 : ℝ) := by simp [mem_Ioi]; linarith
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hmeas_set : MeasurableSet {u : ℝ | 1 < |u|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hint_g : Integrable g := by
    rw [hg_ind, integrable_indicator_iff hmeas_set, hset]
    exact hpos_g.union hneg_g
  refine ⟨hint_g, ?_⟩
  change (∫ u : ℝ, g u) = 8
  rw [hg_ind, integral_indicator hmeas_set, hset,
    setIntegral_union hdisj measurableSet_Iio hpos_g hneg_g]
  have hpos_eq : (∫ u in Ioi (1 : ℝ), 2 * |u| ^ (-(3 / 2 : ℝ))) = 4 := by
    rw [← hpos_val]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by
      rw [abs_of_pos (lt_trans zero_lt_one hu)]
  have hneg_eq : (∫ u in Iio (-1 : ℝ), 2 * |u| ^ (-(3 / 2 : ℝ))) = 4 := by
    rw [← hpos_eq, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ => (Iio (-1 : ℝ)).indicator (fun t : ℝ => 2 * |t| ^ (-(3 / 2 : ℝ))) u) (-1 : ℝ)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
    rw [← hcomp]
    congr 1
    ext u
    by_cases hu : 1 < u
    · have h1 : u ∈ Ioi (1 : ℝ) := hu
      have h2 : -u ∈ Iio (-1 : ℝ) := by simp [mem_Iio]; linarith
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : u ∉ Ioi (1 : ℝ) := hu
      have h2 : -u ∉ Iio (-1 : ℝ) := by simp [mem_Iio]; linarith
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  linarith

private lemma vertical_shift_holomorphic {a b : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hdiff : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → DifferentiableAt ℂ f w)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, a ≤ x → x ≤ b → 1 ≤ |y| →
      ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ K * |y| ^ (-(3 / 2 : ℝ))) :
    Integrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) ∧
    Integrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) ∧
    (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I) := by
  obtain ⟨K, hK, hbd⟩ := hbound
  have hcont_line : ∀ x : ℝ, a ≤ x → x ≤ b → Continuous (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) := by
    intro x hax hxb
    rw [continuous_iff_continuousAt]
    intro y
    have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    exact (hdiff _ (by linarith) (by linarith)).continuousAt.comp (by fun_prop)
  have hint_line : ∀ x : ℝ, a ≤ x → x ≤ b → Integrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) := by
    intro x hax hxb
    have hcont := hcont_line x hax hxb
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
    let maj : ℝ → ℝ := fun y =>
      (Icc (-1 : ℝ) 1).indicator (fun _ => max M 0) y +
        (K / 2) * (if 1 < |y| then 2 * |y| ^ (-(3 / 2 : ℝ)) else 0)
    have hmaj_int : Integrable maj := by
      have h1 : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => max M 0)) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      exact h1.add (integral_rpow_tail_abs.1.const_mul (K / 2))
    apply hmaj_int.mono' hcont.aestronglyMeasurable
    filter_upwards [] with y
    dsimp only [maj]
    by_cases hy : 1 < |y|
    · have hnot : y ∉ Icc (-1 : ℝ) 1 := by
        simp only [mem_Icc, not_and_or, not_le]
        rw [lt_abs] at hy
        rcases hy with h | h
        · right; linarith
        · left; linarith
      rw [Set.indicator_of_notMem hnot, zero_add, ite_eq_left hy]
      have hle := hbd x y hax hxb hy.le
      calc
        ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ K * |y| ^ (-(3 / 2 : ℝ)) := hle
        _ = K / 2 * (2 * |y| ^ (-(3 / 2 : ℝ))) := by ring
    · have hmem : y ∈ Icc (-1 : ℝ) 1 := by
        rw [not_lt, abs_le] at hy
        exact hy
      rw [Set.indicator_of_mem hmem, ite_eq_right hy, mul_zero, add_zero]
      exact (hM y hmem).trans (le_max_left M 0)
  have hint_a : Integrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) := hint_line a le_rfl hab.le
  have hint_b : Integrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) := hint_line b hab.le le_rfl
  refine ⟨hint_a, hint_b, ?_⟩
  have hrect : ∀ T : ℝ, 1 ≤ T →
      I • (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
      I • (∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * I)) =
      (∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
    intro T _
    let z₁ : ℂ := ⟨a, -T⟩
    let z₂ : ℂ := ⟨b, T⟩
    have hdiff_rect : DifferentiableOn ℂ f (uIcc z₁.re z₂.re ×ℂ uIcc z₁.im z₂.im) := by
      intro w hw
      have hre : w.re ∈ uIcc a b := hw.1
      rw [Set.uIcc_of_le hab.le] at hre
      exact (hdiff w hre.1 hre.2).differentiableWithinAt
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z₁ z₂ hdiff_rect
    dsimp only [z₁, z₂] at h0
    linear_combination h0
  have hhoriz : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((s * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro s hs
    have hnorm_zero : Tendsto (fun T : ℝ => (b - a) * (K * T ^ (-(3 / 2 : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => T ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)
      simpa using (h1.const_mul K).const_mul (b - a)
    refine squeeze_zero_norm' ?_ hnorm_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have habs_sT : |s * T| = T := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (lt_of_lt_of_le zero_lt_one hT)]
    have hbd_seg : ∀ x ∈ uIoc a b, ‖f ((x : ℂ) + ((s * T : ℝ) : ℂ) * I)‖ ≤ K * T ^ (-(3 / 2 : ℝ)) := by
      intro x hx
      rw [Set.uIoc_of_le hab.le] at hx
      have h1 := hbd x (s * T) hx.1.le hx.2 (by rw [habs_sT]; exact hT)
      rwa [habs_sT] at h1
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd_seg
    rwa [abs_of_pos (sub_pos.mpr hab), mul_comm (K * T ^ (-(3 / 2 : ℝ))) (b - a)] at hint_le
  have htop : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz 1 (Or.inl rfl)
  have hbot : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz (-1) (Or.inr rfl)
  have hrhs : Tendsto (fun T : ℝ =>
      (∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)))
      atTop (𝓝 0) := by
    simpa using htop.sub hbot
  have hvert_b : Tendsto (fun T : ℝ => ∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id
  have hvert_a : Tendsto (fun T : ℝ => ∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id
  have hlhs : Tendsto (fun T : ℝ =>
      I • (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
      I • (∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 (I • (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I)))) :=
    (hvert_b.const_smul I).sub (hvert_a.const_smul I)
  have hzero : I • (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
      I • (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I)) = 0 := by
    refine tendsto_nhds_unique hlhs ?_
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact (hrect T hT).symm
  have hsub0 : I * ((∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
      ∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I)) = 0 := by
    simp only [smul_eq_mul] at hzero
    linear_combination hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_left Complex.I_ne_zero)

private lemma log_two_add_abs_le (u : ℝ) :
    Real.log (2 + |u|) ≤ 1 + 2 * Real.sqrt |u| := by
  have h1 : 2 + |u| ≤ 2 * (1 + |u|) := by linarith [abs_nonneg u]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc Real.log (2 + |u|) ≤ Real.log (2 * (1 + |u|)) :=
        Real.log_le_log (by positivity) h1
    _ = Real.log 2 + Real.log (1 + |u|) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ 1 + 2 * Real.sqrt |u| := by linarith [log_one_add_le_two_sqrt (abs_nonneg u)]

private lemma integral_log_over_one_add_sq_le :
    Integrable (fun u : ℝ => (1 + 2 * Real.sqrt |u|) / (1 + u ^ 2)) ∧
    (∫ u : ℝ, (1 + 2 * Real.sqrt |u|) / (1 + u ^ 2)) ≤ 3 * Real.pi + 8 := by
  let maj : ℝ → ℝ := fun u =>
    3 * (1 + u ^ 2)⁻¹ + (if 1 < |u| then 2 * |u| ^ (-(3 / 2 : ℝ)) else 0)
  have hmaj_int : Integrable maj :=
    (integrable_inv_one_add_sq.const_mul 3).add integral_rpow_tail_abs.1
  have hcont : Continuous (fun u : ℝ => (1 + 2 * Real.sqrt |u|) / (1 + u ^ 2)) := by
    refine (continuous_const.add (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs))).div
      (continuous_const.add (continuous_pow 2)) (fun u => by positivity)
  have hle : ∀ u : ℝ, (1 + 2 * Real.sqrt |u|) / (1 + u ^ 2) ≤ maj u := by
    intro u
    dsimp only [maj]
    have hden : 0 < 1 + u ^ 2 := by positivity
    by_cases hu : 1 < |u|
    · rw [ite_eq_left hu]
      have hu0 : 0 < |u| := by linarith
      have h1 : 1 / (1 + u ^ 2) ≤ 3 * (1 + u ^ 2)⁻¹ := by
        rw [one_div]; nlinarith [inv_pos.mpr hden]
      have h2 : 2 * Real.sqrt |u| / (1 + u ^ 2) ≤ 2 * |u| ^ (-(3 / 2 : ℝ)) := by
        have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        have hle_den : |u| ^ 2 ≤ 1 + u ^ 2 := by linarith
        have hstep1 : 2 * Real.sqrt |u| / (1 + u ^ 2) ≤ 2 * Real.sqrt |u| / |u| ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hle_den
        refine hstep1.trans_eq ?_
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast |u| 2, div_eq_mul_inv,
          ← Real.rpow_neg hu0.le, mul_assoc, ← Real.rpow_add hu0]
        norm_num
      linarith [add_div (1 : ℝ) (2 * Real.sqrt |u|) (1 + u ^ 2)]
    · rw [ite_eq_right hu, add_zero]
      have hsq : Real.sqrt |u| ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact le_of_not_gt hu
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hden.le)
  have hint : Integrable (fun u : ℝ => (1 + 2 * Real.sqrt |u|) / (1 + u ^ 2)) := by
    refine hmaj_int.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle u
  refine ⟨hint, ?_⟩
  calc (∫ u : ℝ, (1 + 2 * Real.sqrt |u|) / (1 + u ^ 2))
      ≤ ∫ u : ℝ, maj u := integral_mono hint hmaj_int hle
    _ = 3 * (∫ u : ℝ, (1 + u ^ 2)⁻¹) +
          ∫ u : ℝ, (if 1 < |u| then 2 * |u| ^ (-(3 / 2 : ℝ)) else 0) := by
        dsimp only [maj]
        rw [integral_add (integrable_inv_one_add_sq.const_mul 3) integral_rpow_tail_abs.1,
          integral_const_mul]
    _ = 3 * Real.pi + 8 := by
        rw [integral_univ_inv_one_add_sq, integral_rpow_tail_abs.2]

private lemma inv_ofReal_cpow_neg {X : ℝ} (hX : 0 < X) (w : ℂ) :
    ((1 / X : ℝ) : ℂ) ^ (-w) = (X : ℂ) ^ w := by
  rw [one_div, Complex.ofReal_inv,
    Complex.inv_cpow (X : ℂ) _ (by rw [Complex.arg_ofReal_of_nonneg hX.le]; exact Real.pi_pos.ne),
    Complex.cpow_neg, inv_inv]

private lemma integral_pole_riesz (X : ℝ) (hX : 1 ≤ X) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ u : ℝ, (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) * (1 / (((2 : ℂ) + (u : ℂ) * I) - 1)) /
        (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1)) =
      ((X / 2 - 1 + 1 / (2 * X) : ℝ) : ℂ) := by
  have hXpos : 0 < X := by linarith
  have hinvX_pos : 0 < 1 / X := one_div_pos.mpr hXpos
  have hinvX_le : 1 / X ≤ 1 := (div_le_one hXpos).mpr hX
  have hR : rieszKernel (1 / X) = ((1 - 1 / X : ℝ) : ℂ) := by
    rw [rieszKernel, Set.indicator_of_mem (show 1 / X ∈ Ioc (0 : ℝ) 1 from ⟨hinvX_pos, hinvX_le⟩)]
    push_cast
    rfl
  let f1 : ℝ → ℂ := fun u =>
    (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) / (((1 : ℂ) + (u : ℂ) * I) * ((2 : ℂ) + (u : ℂ) * I))
  let f2 : ℝ → ℂ := fun u =>
    (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) / (((2 : ℂ) + (u : ℂ) * I) * ((3 : ℂ) + (u : ℂ) * I))
  have hf1_eq : ∀ u : ℝ, f1 u =
      (X : ℂ) * (((1 / X : ℝ) : ℂ) ^ (-(((1 : ℂ) + (u : ℂ) * I))) *
        (1 / (((1 : ℂ) + (u : ℂ) * I) * (((1 : ℂ) + (u : ℂ) * I) + 1)))) := by
    intro u
    dsimp only [f1]
    rw [inv_ofReal_cpow_neg hXpos]
    have hpow : (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) = (X : ℂ) * (X : ℂ) ^ ((1 : ℂ) + (u : ℂ) * I) := by
      have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hXpos.ne'
      rw [show (2 : ℂ) + (u : ℂ) * I = 1 + ((1 : ℂ) + (u : ℂ) * I) by ring,
        Complex.cpow_add _ _ hXne, Complex.cpow_one]
    rw [hpow, show ((1 : ℂ) + (u : ℂ) * I) + 1 = (2 : ℂ) + (u : ℂ) * I by ring]
    ring
  have hf2_eq : ∀ u : ℝ, f2 u =
      ((1 / X : ℝ) : ℂ) ^ (-(((2 : ℂ) + (u : ℂ) * I))) *
        (1 / (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1))) := by
    intro u
    dsimp only [f2]
    rw [inv_ofReal_cpow_neg hXpos, show ((2 : ℂ) + (u : ℂ) * I) + 1 = (3 : ℂ) + (u : ℂ) * I by ring]
    ring
  have hint1 : Integrable f1 := by
    have hcont : Continuous f1 := by
      refine ((show Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * I) by fun_prop).const_cpow
        (.inl (Complex.ofReal_ne_zero.mpr hXpos.ne'))).div
        (by fun_prop) (fun u => ?_)
      have h1 : (1 : ℂ) + (u : ℂ) * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      have h2 : (2 : ℂ) + (u : ℂ) * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      exact mul_ne_zero h1 h2
    refine (integrable_inv_one_add_sq.const_mul (2 * X ^ 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [] with u
    rw [hf1_eq u, inv_ofReal_cpow_neg hXpos, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hXpos, Complex.norm_cpow_eq_rpow_re_of_pos hXpos]
    have hre1 : ((1 : ℂ) + (u : ℂ) * I).re = 1 := by simp
    have him1 : ((1 : ℂ) + (u : ℂ) * I).im = u := by simp
    have hb := rieszDenominator_bound (s := (1 : ℂ) + (u : ℂ) * I) (by rw [hre1])
    rw [him1, div_eq_mul_inv] at hb
    rw [hre1, Real.rpow_one]
    calc X * (X * ‖1 / (((1 : ℂ) + (u : ℂ) * I) * (((1 : ℂ) + (u : ℂ) * I) + 1))‖)
        ≤ X * (X * (2 * (1 + u ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hXpos.le) hXpos.le
      _ = 2 * X ^ 2 * (1 + u ^ 2)⁻¹ := by ring
  have hint2 : Integrable f2 := by
    have hcont : Continuous f2 := by
      refine ((show Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * I) by fun_prop).const_cpow
        (.inl (Complex.ofReal_ne_zero.mpr hXpos.ne'))).div
        (by fun_prop) (fun u => ?_)
      have h1 : (2 : ℂ) + (u : ℂ) * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      have h2 : (3 : ℂ) + (u : ℂ) * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      exact mul_ne_zero h1 h2
    refine (integrable_inv_one_add_sq.const_mul (2 * X ^ 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [] with u
    rw [hf2_eq u, inv_ofReal_cpow_neg hXpos, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hXpos]
    have hre2 : ((2 : ℂ) + (u : ℂ) * I).re = 2 := by simp
    have him2 : ((2 : ℂ) + (u : ℂ) * I).im = u := by simp
    have hb := rieszDenominator_bound (s := (2 : ℂ) + (u : ℂ) * I) (by rw [hre2]; norm_num)
    rw [him2, div_eq_mul_inv] at hb
    rw [hre2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc X ^ 2 * ‖1 / (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1))‖
        ≤ X ^ 2 * (2 * (1 + u ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hb (sq_nonneg X)
      _ = 2 * X ^ 2 * (1 + u ^ 2)⁻¹ := by ring
  have hsplit : ∀ u : ℝ,
      (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) * (1 / (((2 : ℂ) + (u : ℂ) * I) - 1)) /
        (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1)) =
      ((1 / 2 : ℝ) : ℂ) * (f1 u - f2 u) := by
    intro u
    dsimp only [f1, f2]
    have h1 : (1 : ℂ) + (u : ℂ) * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
    have h2 : (2 : ℂ) + (u : ℂ) * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
    have h3 : (3 : ℂ) + (u : ℂ) * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
    have ha : ((2 : ℂ) + (u : ℂ) * I) - 1 = (1 : ℂ) + (u : ℂ) * I := by ring
    have hb : ((2 : ℂ) + (u : ℂ) * I) + 1 = (3 : ℂ) + (u : ℂ) * I := by ring
    rw [ha, hb]
    push_cast
    field_simp [h1, h2, h3]
    ring
  have hI1 : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ u : ℝ, f1 u = ((X - 1 : ℝ) : ℂ) := by
    have hm := rieszKernel_mellinInv (σ := 1) (x := 1 / X) le_rfl hinvX_pos
    rw [hR] at hm
    simp only [mellinInv, Complex.ofReal_one, smul_eq_mul, Complex.real_smul] at hm
    have hcongr : (∫ u : ℝ, f1 u) =
        (X : ℂ) * ∫ u : ℝ, ((1 / X : ℝ) : ℂ) ^ (-(((1 : ℂ) + (u : ℂ) * I))) *
          (1 / (((1 : ℂ) + (u : ℂ) * I) * (((1 : ℂ) + (u : ℂ) * I) + 1))) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall hf1_eq)
    rw [hcongr, mul_left_comm, hm]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hXpos.ne']
  have hI2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ u : ℝ, f2 u = ((1 - 1 / X : ℝ) : ℂ) := by
    have hm := rieszKernel_mellinInv (σ := 2) (x := 1 / X) (by norm_num) hinvX_pos
    rw [hR] at hm
    simp only [mellinInv, Complex.ofReal_ofNat, smul_eq_mul, Complex.real_smul] at hm
    have hcongr : (∫ u : ℝ, f2 u) =
        ∫ u : ℝ, ((1 / X : ℝ) : ℂ) ^ (-(((2 : ℂ) + (u : ℂ) * I))) *
          (1 / (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1))) :=
      integral_congr_ae (Eventually.of_forall hf2_eq)
    rw [hcongr, hm]
  rw [integral_congr_ae (Eventually.of_forall hsplit), integral_const_mul,
    integral_sub hint1 hint2]
  calc ((1 / (2 * Real.pi) : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * ((∫ u : ℝ, f1 u) - ∫ u : ℝ, f2 u))
      = ((1 / 2 : ℝ) : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ u : ℝ, f1 u) -
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ u : ℝ, f2 u)) := by ring
    _ = ((1 / 2 : ℝ) : ℂ) * (((X - 1 : ℝ) : ℂ) - ((1 - 1 / X : ℝ) : ℂ)) := by rw [hI1, hI2]
    _ = ((X / 2 - 1 + 1 / (2 * X) : ℝ) : ℂ) := by push_cast; ring

/-! ## Riesz-1 Chebyshev Bounds for Principal and Nonprincipal Characters -/

/-- First-order Riesz mean of the von Mangoldt sum. -/
def rieszPsi (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / X)

/-- First-order Riesz mean of the character-twisted von Mangoldt sum. -/
def rieszPsiChar {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * ((1 - (n : ℝ) / X : ℝ) : ℂ)

private lemma rieszPsi_grh_bound (hGRH : GRH) (X : ℝ) (hX : 1 ≤ X) :
    |rieszPsi X - X / 2| ≤ (20 * grhLogDerivConst (1 / 16) + 2) * X ^ ((9 : ℝ) / 16) := by
  have hXpos : 0 < X := by linarith
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hXpos.ne'
  let C : ℝ := grhLogDerivConst (1 / 16)
  have hCpos : 0 < C := grhLogDerivConst_pos (by norm_num)
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have ha_eq : ∀ n : ℕ, a n = (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
      (ArithmeticFunction.vonMangoldt n : ℂ) := by
    intro n
    have h1 : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    simp [a, h1]
  have ha_sum : LSeriesSummable a (2 : ℂ) := by
    have htw := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 1)
      (s := (2 : ℂ)) (by norm_num)
    unfold LSeriesSummable
    have hfun : LSeries.term a (2 : ℂ) =
        LSeries.term (fun k : ℕ => (1 : DirichletCharacter ℂ 1) (k : ZMod 1) *
          (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) := by
      ext n
      by_cases hn : n = 0
      · simp [hn]
      · simp [LSeries.term_of_ne_zero hn, ha_eq n]
    rw [hfun]
    exact htw
  have hL_eq : ∀ w : ℂ, 1 < w.re → LSeries a w = -deriv riemannZeta w / riemannZeta w := by
    intro w hw
    have htw := DirichletCharacter.LSeries_twist_vonMangoldt_eq (1 : DirichletCharacter ℂ 1) hw
    have hfun : LSeries a w =
        LSeries (fun k : ℕ => (1 : DirichletCharacter ℂ 1) (k : ZMod 1) *
          (ArithmeticFunction.vonMangoldt k : ℂ)) w := by
      unfold LSeries
      refine tsum_congr (fun n => ?_)
      by_cases hn : n = 0
      · simp [hn]
      · simp [LSeries.term_of_ne_zero hn, ha_eq n]
    rw [hfun]
    have htw' : LSeries (fun k : ℕ => (1 : DirichletCharacter ℂ 1) (k : ZMod 1) *
          (ArithmeticFunction.vonMangoldt k : ℂ)) w =
        -deriv (LSeries fun k : ℕ => (1 : DirichletCharacter ℂ 1) (k : ZMod 1)) w /
          LSeries (fun k : ℕ => (1 : DirichletCharacter ℂ 1) (k : ZMod 1)) w := by
      simpa [LSeries, LSeries.term, Pi.mul_apply] using htw
    rw [htw', ← DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hw,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries (1 : DirichletCharacter ℂ 1) hw]
    have hLf : (1 : DirichletCharacter ℂ 1).LFunction = riemannZeta := by
      ext z; simp
    rw [hLf]
  have hR_mellin : (rieszPsi X : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ u : ℝ, (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) *
          (-deriv riemannZeta ((2 : ℂ) + (u : ℂ) * I) / riemannZeta ((2 : ℂ) + (u : ℂ) * I)) /
          (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1)) := by
    have hm := rieszSum_mellinInv_Icc (σ := 2) (x := X) (by norm_num) hXpos a ha_sum
    have hsumC : (rieszPsi X : ℂ) = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * ((1 - (n : ℝ) / X : ℝ) : ℂ) := by
      unfold rieszPsi
      push_cast
      rfl
    rw [hsumC, ← hm]
    simp only [mellinInv, Complex.ofReal_ofNat, smul_eq_mul, Complex.real_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with u
    rw [inv_ofReal_cpow_neg hXpos, hL_eq ((2 : ℂ) + (u : ℂ) * I) (by simp)]
    ring
  let F : ℂ → ℂ := fun w => (X : ℂ) ^ w * (-logDeriv zetaReg w) / (w * (w + 1))
  have hF_diff : ∀ w : ℂ, (9 : ℝ) / 16 ≤ w.re → w.re ≤ 2 → DifferentiableAt ℂ F w := by
    intro w hw0 _
    have hw_ne0 : w ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hw1_ne0 : w + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
    have hz_an : AnalyticAt ℂ zetaReg w := zetaReg_analytic hw_ne0
    have hz_ne : zetaReg w ≠ 0 := zetaReg_ne_zero_of_half_lt_re hGRH (by linarith)
    have hld_diff : DifferentiableAt ℂ (logDeriv zetaReg) w := by
      have h1 : DifferentiableAt ℂ (deriv zetaReg) w := hz_an.deriv.differentiableAt
      have h2 : DifferentiableAt ℂ zetaReg w := hz_an.differentiableAt
      change DifferentiableAt ℂ (fun z => deriv zetaReg z / zetaReg z) w
      exact h1.div h2 hz_ne
    have hpow_diff : DifferentiableAt ℂ (fun z => (X : ℂ) ^ z) w :=
      differentiableAt_id.const_cpow (.inl hXne)
    exact (hpow_diff.mul hld_diff.neg).div (differentiableAt_id.mul (differentiableAt_id.add_const 1))
      (mul_ne_zero hw_ne0 hw1_ne0)
  have hF_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, (9 : ℝ) / 16 ≤ x → x ≤ 2 → 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ K * |y| ^ (-(3 / 2 : ℝ)) := by
    refine ⟨3 * C * X ^ 2, by positivity, fun x y hx0 hx1 hy1 => ?_⟩
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have hwre : w.re = x := by simp [w]
    have hwim : w.im = y := by simp [w]
    have hpow : ‖(X : ℂ) ^ w‖ ≤ X ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hwre]
      calc X ^ x ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX hx1
        _ = X ^ 2 := by norm_cast
    have hld : ‖-logDeriv zetaReg w‖ ≤ 3 * C * Real.sqrt |y| := by
      rw [norm_neg]
      have h1 := zetaReg_grh_logDeriv_le hGRH (δ := 1 / 16) (by norm_num) (z := w)
        (by rw [hwre]; linarith) (by rw [hwre]; exact hx1)
      rw [hwim] at h1
      have h2 : Real.log (2 + |y|) ≤ 3 * Real.sqrt |y| := by
        have h3 := log_two_add_abs_le y
        have h4 : (1 : ℝ) ≤ Real.sqrt |y| := by rw [Real.one_le_sqrt]; exact hy1
        linarith
      calc ‖logDeriv zetaReg w‖ ≤ C * Real.log (2 + |y|) := h1
        _ ≤ C * (3 * Real.sqrt |y|) := mul_le_mul_of_nonneg_left h2 hCpos.le
        _ = 3 * C * Real.sqrt |y| := by ring
    have hden : |y| ^ 2 ≤ ‖w * (w + 1)‖ := by
      rw [norm_mul]
      have h1 : |y| ≤ ‖w‖ := by simpa [hwim] using Complex.abs_im_le_norm w
      have h2 : |y| ≤ ‖w + 1‖ := by simpa [hwim] using Complex.abs_im_le_norm (w + 1)
      rw [sq]
      exact mul_le_mul h1 h2 (abs_nonneg y) (norm_nonneg w)
    have hy0 : 0 < |y| := by linarith
    dsimp only [F]
    rw [norm_div, norm_mul]
    calc ‖(X : ℂ) ^ w‖ * ‖-logDeriv zetaReg w‖ / ‖w * (w + 1)‖
        ≤ (X ^ 2 * (3 * C * Real.sqrt |y|)) / |y| ^ 2 :=
          div_le_div₀ (by positivity)
            (mul_le_mul hpow hld (norm_nonneg _) (by positivity))
            (by positivity) hden
      _ = 3 * C * X ^ 2 * (Real.sqrt |y| / |y| ^ 2) := by ring
      _ = 3 * C * X ^ 2 * |y| ^ (-(3 / 2 : ℝ)) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast |y| 2, div_eq_mul_inv,
            ← Real.rpow_neg hy0.le, ← Real.rpow_add hy0]
          norm_num
  obtain ⟨hint_a, hint_b, hshift⟩ :=
    vertical_shift_holomorphic (a := (9 : ℝ) / 16) (b := 2) (by norm_num) hF_diff hF_bound
  have hdiff_eq : (rieszPsi X : ℂ) - ((X / 2 - 1 + 1 / (2 * X) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ u : ℝ, F ((((9 : ℝ) / 16 : ℝ) : ℂ) + (u : ℂ) * I) := by
    rw [hR_mellin, ← integral_pole_riesz X hX, ← mul_sub]
    congr 1
    rw [← hshift]
    have hpole_int : Integrable (fun u : ℝ =>
        (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) * (1 / (((2 : ℂ) + (u : ℂ) * I) - 1)) /
          (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1))) := by
      have hcont : Continuous (fun u : ℝ =>
          (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) * (1 / (((2 : ℂ) + (u : ℂ) * I) - 1)) /
            (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1))) := by
        have h1 : ∀ u : ℝ, ((2 : ℂ) + (u : ℂ) * I) - 1 ≠ 0 := by
          intro u h; have := congrArg Complex.re h; simp at this; norm_num at this
        have h2 : ∀ u : ℝ, ((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1) ≠ 0 := by
          intro u h
          rcases mul_eq_zero.mp h with ha | hb
          · have := congrArg Complex.re ha; simp at this
          · have := congrArg Complex.re hb; simp at this; norm_num at this
        refine (((show Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * I) by fun_prop).const_cpow
          (.inl hXne)).mul (continuous_const.div (by fun_prop) h1)).div (by fun_prop) h2
      refine (integrable_inv_one_add_sq.const_mul (2 * X ^ 2)).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [] with u
      set w : ℂ := (2 : ℂ) + (u : ℂ) * I
      have hwre : w.re = 2 := by simp [w]
      have hwim : w.im = u := by simp [w]
      have hsub1 : (1 : ℝ) ≤ ‖w - 1‖ := by
        have h := Complex.re_le_norm (w - 1); simp [w] at h; linarith
      have h1div : ‖(1 : ℂ) / (w - 1)‖ ≤ 1 := by
        rw [norm_div, norm_one]; exact div_le_one_of_le₀ hsub1 (norm_nonneg _)
      have hb := rieszDenominator_bound (s := w) (by rw [hwre]; norm_num)
      rw [hwim] at hb
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hwre,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc X ^ 2 * ‖(1 : ℂ) / (w - 1)‖ / ‖w * (w + 1)‖
          = X ^ 2 * ‖(1 : ℂ) / (w - 1)‖ * ‖(1 : ℂ) / (w * (w + 1))‖ := by
            rw [div_eq_mul_inv (a := X ^ 2 * ‖(1 : ℂ) / (w - 1)‖),
              show ‖(1 : ℂ) / (w * (w + 1))‖ = ‖w * (w + 1)‖⁻¹ by rw [norm_div, norm_one, one_div]]
        _ ≤ X ^ 2 * 1 * (2 / (1 + u ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1div (sq_nonneg X)) hb (norm_nonneg _) (by positivity)
        _ = 2 * X ^ 2 * (1 + u ^ 2)⁻¹ := by ring
    have hpt : ∀ u : ℝ,
        (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) *
          (-deriv riemannZeta ((2 : ℂ) + (u : ℂ) * I) / riemannZeta ((2 : ℂ) + (u : ℂ) * I)) /
          (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1)) -
        (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) * (1 / (((2 : ℂ) + (u : ℂ) * I) - 1)) /
          (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1)) =
        F (((2 : ℝ) : ℂ) + (u : ℂ) * I) := by
      intro u
      set w : ℂ := (2 : ℂ) + (u : ℂ) * I
      have hw0 : w ≠ 0 := Complex.ne_zero_of_re_pos (by simp [w])
      have hw1 : w ≠ 1 := by intro h; have := congrArg Complex.re h; simp [w] at this
      have hzne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [w])
      have hld := logDeriv_zetaReg_eq hw0 hw1 hzne
      dsimp only [F]
      have h2 : (((2 : ℝ) : ℂ) + (u : ℂ) * I) = w := by simp [w]
      rw [h2, hld]
      ring
    have hmain_int : Integrable (fun u : ℝ =>
        (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) *
          (-deriv riemannZeta ((2 : ℂ) + (u : ℂ) * I) / riemannZeta ((2 : ℂ) + (u : ℂ) * I)) /
          (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1))) := by
      have heq : (fun u : ℝ =>
          (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) *
            (-deriv riemannZeta ((2 : ℂ) + (u : ℂ) * I) / riemannZeta ((2 : ℂ) + (u : ℂ) * I)) /
            (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1))) =
          fun u : ℝ => F (((2 : ℝ) : ℂ) + (u : ℂ) * I) +
            (X : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) * (1 / (((2 : ℂ) + (u : ℂ) * I) - 1)) /
              (((2 : ℂ) + (u : ℂ) * I) * (((2 : ℂ) + (u : ℂ) * I) + 1)) := by
        funext u
        rw [← hpt u]
        ring
      rw [heq]
      exact hint_b.add hpole_int
    rw [← integral_sub hmain_int hpole_int]
    exact integral_congr_ae (Eventually.of_forall hpt)
  have hnorm_line : ‖∫ u : ℝ, F ((((9 : ℝ) / 16 : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
      (4 * C * X ^ ((9 : ℝ) / 16)) * (3 * Real.pi + 8) := by
    have hdom_int := integral_log_over_one_add_sq_le.1.const_mul (4 * C * X ^ ((9 : ℝ) / 16))
    have hpt_le : ∀ u : ℝ, ‖F ((((9 : ℝ) / 16 : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
        (4 * C * X ^ ((9 : ℝ) / 16)) * ((1 + 2 * Real.sqrt |u|) / (1 + u ^ 2)) := by
      intro u
      set w : ℂ := (((9 : ℝ) / 16 : ℝ) : ℂ) + (u : ℂ) * I
      have hwre : w.re = (9 : ℝ) / 16 := by simp [w]
      have hwim : w.im = u := by simp [w]
      have hld := zetaReg_grh_logDeriv_le hGRH (δ := 1 / 16) (by norm_num) (z := w)
        (by rw [hwre]; norm_num) (by rw [hwre]; norm_num)
      rw [hwim] at hld
      have hden := rieszDenominator_bound_half (s := w) (by rw [hwre]; norm_num)
      rw [hwim] at hden
      dsimp only [F]
      rw [norm_div, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hwre]
      calc X ^ ((9 : ℝ) / 16) * ‖logDeriv zetaReg w‖ / ‖w * (w + 1)‖
          = X ^ ((9 : ℝ) / 16) * ‖logDeriv zetaReg w‖ * ‖(1 : ℂ) / (w * (w + 1))‖ := by
            rw [norm_div, norm_one, div_eq_mul_inv, one_div]
        _ ≤ X ^ ((9 : ℝ) / 16) * (C * (1 + 2 * Real.sqrt |u|)) * (4 / (1 + u ^ 2)) := by
            have hlog_le : ‖logDeriv zetaReg w‖ ≤ C * (1 + 2 * Real.sqrt |u|) :=
              hld.trans (mul_le_mul_of_nonneg_left (log_two_add_abs_le u) hCpos.le)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hXpos.le _))
              hden (norm_nonneg _) (by positivity)
        _ = (4 * C * X ^ ((9 : ℝ) / 16)) * ((1 + 2 * Real.sqrt |u|) / (1 + u ^ 2)) := by ring
    calc ‖∫ u : ℝ, F ((((9 : ℝ) / 16 : ℝ) : ℂ) + (u : ℂ) * I)‖
        ≤ ∫ u : ℝ, (4 * C * X ^ ((9 : ℝ) / 16)) * ((1 + 2 * Real.sqrt |u|) / (1 + u ^ 2)) :=
          norm_integral_le_of_norm_le hdom_int (Eventually.of_forall hpt_le)
      _ = (4 * C * X ^ ((9 : ℝ) / 16)) * ∫ u : ℝ, (1 + 2 * Real.sqrt |u|) / (1 + u ^ 2) :=
          integral_const_mul _ _
      _ ≤ (4 * C * X ^ ((9 : ℝ) / 16)) * (3 * Real.pi + 8) :=
          mul_le_mul_of_nonneg_left integral_log_over_one_add_sq_le.2 (by positivity)
  have hnorm_diff : |rieszPsi X - (X / 2 - 1 + 1 / (2 * X))| ≤ 20 * C * X ^ ((9 : ℝ) / 16) := by
    have h1 : ‖(rieszPsi X : ℂ) - ((X / 2 - 1 + 1 / (2 * X) : ℝ) : ℂ)‖ =
        |rieszPsi X - (X / 2 - 1 + 1 / (2 * X))| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [← h1, hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hfrac : (1 / (2 * Real.pi)) * (4 * (3 * Real.pi + 8)) ≤ 20 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
      linarith
    calc (1 / (2 * Real.pi)) * ‖∫ u : ℝ, F ((((9 : ℝ) / 16 : ℝ) : ℂ) + (u : ℂ) * I)‖
        ≤ (1 / (2 * Real.pi)) * ((4 * C * X ^ ((9 : ℝ) / 16)) * (3 * Real.pi + 8)) :=
          mul_le_mul_of_nonneg_left hnorm_line (by positivity)
      _ = ((1 / (2 * Real.pi)) * (4 * (3 * Real.pi + 8))) * (C * X ^ ((9 : ℝ) / 16)) := by ring
      _ ≤ 20 * (C * X ^ ((9 : ℝ) / 16)) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = 20 * C * X ^ ((9 : ℝ) / 16) := by ring
  have htail_small : |-1 + 1 / (2 * X)| ≤ 2 * X ^ ((9 : ℝ) / 16) := by
    have h1 : (1 : ℝ) ≤ X ^ ((9 : ℝ) / 16) := Real.one_le_rpow hX (by norm_num)
    have h2 : 0 ≤ 1 / (2 * X) := by positivity
    have h3 : 1 / (2 * X) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [abs_le]
    constructor <;> linarith
  have htri : |rieszPsi X - X / 2| ≤
      |rieszPsi X - (X / 2 - 1 + 1 / (2 * X))| + |-1 + 1 / (2 * X)| := by
    have heq : rieszPsi X - X / 2 =
        (rieszPsi X - (X / 2 - 1 + 1 / (2 * X))) + (-1 + 1 / (2 * X)) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith

private lemma rieszPsiChar_grh_bound (hGRH : GRH) {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (X : ℝ) (hX : 1 ≤ X) :
    ‖rieszPsiChar χ X‖ ≤ 20 * grhLogDerivConst (1 / 16) * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16) := by
  have hXpos : 0 < X := by linarith
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hXpos.ne'
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  let C : ℝ := grhLogDerivConst (1 / 16)
  have hCpos : 0 < C := grhLogDerivConst_pos (by norm_num)
  let a : ℕ → ℂ := fun n => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
  have ha_sum : LSeriesSummable a (2 : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := (2 : ℂ)) (by norm_num)
  have hL_eq : ∀ w : ℂ, 1 < w.re → LSeries a w = -deriv χ.LFunction w / χ.LFunction w := by
    intro w hw
    have htw := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hw
    have htw' : LSeries a w =
        -deriv (LSeries fun k : ℕ => χ (k : ZMod q)) w /
          LSeries (fun k : ℕ => χ (k : ZMod q)) w := by
      simpa [a, LSeries, LSeries.term, Pi.mul_apply] using htw
    rw [htw', ← DirichletCharacter.LFunction_eq_LSeries χ hw,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hw]
  let F : ℂ → ℂ := fun w => (X : ℂ) ^ w * (-deriv χ.LFunction w / χ.LFunction w) / (w * (w + 1))
  have hR_mellin : rieszPsiChar χ X =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ u : ℝ, F (((2 : ℝ) : ℂ) + (u : ℂ) * I) := by
    have hm := rieszSum_mellinInv_Icc (σ := 2) (x := X) (by norm_num) hXpos a ha_sum
    have hsumC : rieszPsiChar χ X =
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * ((1 - (n : ℝ) / X : ℝ) : ℂ) := by
      unfold rieszPsiChar
      refine Finset.sum_congr rfl (fun n _ => ?_)
      dsimp only [a]; ring
    rw [hsumC, ← hm]
    simp only [mellinInv, Complex.ofReal_ofNat, smul_eq_mul, Complex.real_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with u
    dsimp only [F]
    rw [inv_ofReal_cpow_neg hXpos, hL_eq ((2 : ℂ) + (u : ℂ) * I) (by simp)]
    ring
  have hF_diff : ∀ w : ℂ, (9 : ℝ) / 16 ≤ w.re → w.re ≤ 2 → DifferentiableAt ℂ F w := by
    intro w hw0 _
    have hw_ne0 : w ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hw1_ne0 : w + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
    have hL_diff : Differentiable ℂ χ.LFunction := χ.differentiable_LFunction hχ
    have hL'_diff : DifferentiableAt ℂ (deriv χ.LFunction) w :=
      ((hL_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv).differentiableOn.differentiableAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))
    have hL_ne : χ.LFunction w ≠ 0 :=
      nonprincipal_LFunction_ne_zero_of_half_lt_re hGRH χ hχ (by linarith)
    have hpow_diff : DifferentiableAt ℂ (fun z => (X : ℂ) ^ z) w :=
      differentiableAt_id.const_cpow (.inl hXne)
    exact (hpow_diff.mul (hL'_diff.neg.div (hL_diff w) hL_ne)).div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1))
      (mul_ne_zero hw_ne0 hw1_ne0)
  have hF_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, (9 : ℝ) / 16 ≤ x → x ≤ 2 → 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ K * |y| ^ (-(3 / 2 : ℝ)) := by
    refine ⟨(Real.log (q : ℝ) + 3) * C * X ^ 2, by positivity, fun x y hx0 hx1 hy1 => ?_⟩
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have hwre : w.re = x := by simp [w]
    have hwim : w.im = y := by simp [w]
    have hpow : ‖(X : ℂ) ^ w‖ ≤ X ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hwre]
      calc X ^ x ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX hx1
        _ = X ^ 2 := by norm_cast
    have hld : ‖-deriv χ.LFunction w / χ.LFunction w‖ ≤ (Real.log (q : ℝ) + 3) * C * Real.sqrt |y| := by
      rw [neg_div, norm_neg]
      have h1 := nonprincipal_grh_logDeriv_le hGRH hq χ hχ (δ := 1 / 16) (by norm_num) (z := w)
        (by rw [hwre]; linarith) (by rw [hwre]; exact hx1)
      rw [hwim] at h1
      have hlog_split : Real.log ((q : ℝ) * (2 + |y|)) = Real.log (q : ℝ) + Real.log (2 + |y|) :=
        Real.log_mul hqpos.ne' (by positivity)
      have hsq : (1 : ℝ) ≤ Real.sqrt |y| := by rw [Real.one_le_sqrt]; exact hy1
      have h2 : Real.log ((q : ℝ) * (2 + |y|)) ≤ (Real.log (q : ℝ) + 3) * Real.sqrt |y| := by
        rw [hlog_split]
        have h3 := log_two_add_abs_le y
        nlinarith
      calc ‖deriv χ.LFunction w / χ.LFunction w‖ ≤ C * Real.log ((q : ℝ) * (2 + |y|)) := h1
        _ ≤ C * ((Real.log (q : ℝ) + 3) * Real.sqrt |y|) := mul_le_mul_of_nonneg_left h2 hCpos.le
        _ = (Real.log (q : ℝ) + 3) * C * Real.sqrt |y| := by ring
    have hden : |y| ^ 2 ≤ ‖w * (w + 1)‖ := by
      rw [norm_mul]
      have h1 : |y| ≤ ‖w‖ := by simpa [hwim] using Complex.abs_im_le_norm w
      have h2 : |y| ≤ ‖w + 1‖ := by simpa [hwim] using Complex.abs_im_le_norm (w + 1)
      rw [sq]
      exact mul_le_mul h1 h2 (abs_nonneg y) (norm_nonneg w)
    have hy0 : 0 < |y| := by linarith
    dsimp only [F]
    rw [norm_div, norm_mul]
    calc ‖(X : ℂ) ^ w‖ * ‖-deriv χ.LFunction w / χ.LFunction w‖ / ‖w * (w + 1)‖
        ≤ (X ^ 2 * ((Real.log (q : ℝ) + 3) * C * Real.sqrt |y|)) / |y| ^ 2 :=
          div_le_div₀ (by positivity)
            (mul_le_mul hpow hld (norm_nonneg _) (by positivity))
            (by positivity) hden
      _ = (Real.log (q : ℝ) + 3) * C * X ^ 2 * (Real.sqrt |y| / |y| ^ 2) := by ring
      _ = (Real.log (q : ℝ) + 3) * C * X ^ 2 * |y| ^ (-(3 / 2 : ℝ)) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast |y| 2, div_eq_mul_inv,
            ← Real.rpow_neg hy0.le, ← Real.rpow_add hy0]
          norm_num
  obtain ⟨_, _, hshift⟩ :=
    vertical_shift_holomorphic (a := (9 : ℝ) / 16) (b := 2) (by norm_num) hF_diff hF_bound
  rw [hR_mellin, hshift, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hnorm_line : ‖∫ u : ℝ, F ((((9 : ℝ) / 16 : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
      (4 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) * (3 * Real.pi + 8) := by
    have hdom_int := integral_log_over_one_add_sq_le.1.const_mul
      (4 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16))
    have hpt_le : ∀ u : ℝ, ‖F ((((9 : ℝ) / 16 : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
        (4 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) * ((1 + 2 * Real.sqrt |u|) / (1 + u ^ 2)) := by
      intro u
      set w : ℂ := (((9 : ℝ) / 16 : ℝ) : ℂ) + (u : ℂ) * I
      have hwre : w.re = (9 : ℝ) / 16 := by simp [w]
      have hwim : w.im = u := by simp [w]
      have hld := nonprincipal_grh_logDeriv_le hGRH hq χ hχ (δ := 1 / 16) (by norm_num) (z := w)
        (by rw [hwre]; norm_num) (by rw [hwre]; norm_num)
      rw [hwim] at hld
      have hden := rieszDenominator_bound_half (s := w) (by rw [hwre]; norm_num)
      rw [hwim] at hden
      have hlog_le : Real.log ((q : ℝ) * (2 + |u|)) ≤
          (Real.log (q : ℝ) + 1) * (1 + 2 * Real.sqrt |u|) := by
        rw [Real.log_mul hqpos.ne' (by positivity)]
        have h1 := log_two_add_abs_le u
        nlinarith [Real.sqrt_nonneg |u|]
      have hF_rew : F w = (X : ℂ) ^ w * (-(deriv χ.LFunction w / χ.LFunction w)) *
          ((1 : ℂ) / (w * (w + 1))) := by
        dsimp only [F]
        ring
      rw [hF_rew, norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hwre]
      calc X ^ ((9 : ℝ) / 16) * ‖deriv χ.LFunction w / χ.LFunction w‖ * ‖(1 : ℂ) / (w * (w + 1))‖
          ≤ X ^ ((9 : ℝ) / 16) * (C * ((Real.log (q : ℝ) + 1) * (1 + 2 * Real.sqrt |u|))) *
              (4 / (1 + u ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (hld.trans (mul_le_mul_of_nonneg_left hlog_le hCpos.le))
              (Real.rpow_nonneg hXpos.le _)) hden (norm_nonneg _) (by positivity)
        _ = (4 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) *
              ((1 + 2 * Real.sqrt |u|) / (1 + u ^ 2)) := by ring
    calc ‖∫ u : ℝ, F ((((9 : ℝ) / 16 : ℝ) : ℂ) + (u : ℂ) * I)‖
        ≤ ∫ u : ℝ, (4 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) *
            ((1 + 2 * Real.sqrt |u|) / (1 + u ^ 2)) :=
          norm_integral_le_of_norm_le hdom_int (Eventually.of_forall hpt_le)
      _ = (4 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) *
            ∫ u : ℝ, (1 + 2 * Real.sqrt |u|) / (1 + u ^ 2) :=
          integral_const_mul _ _
      _ ≤ (4 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) * (3 * Real.pi + 8) :=
          mul_le_mul_of_nonneg_left integral_log_over_one_add_sq_le.2 (by positivity)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hfrac : (1 / (2 * Real.pi)) * (4 * (3 * Real.pi + 8)) ≤ 20 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
    linarith
  calc (1 / (2 * Real.pi)) * ‖∫ u : ℝ, F ((((9 : ℝ) / 16 : ℝ) : ℂ) + (u : ℂ) * I)‖
      ≤ (1 / (2 * Real.pi)) * ((4 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) * (3 * Real.pi + 8)) :=
        mul_le_mul_of_nonneg_left hnorm_line (by positivity)
    _ = ((1 / (2 * Real.pi)) * (4 * (3 * Real.pi + 8))) *
          (C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) := by ring
    _ ≤ 20 * (C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = 20 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16) := by ring

/-! ## Integrated Chebyshev Sum in Arithmetic Progressions and Tauberian Difference -/

/-- Integrated Chebyshev function `sum_{n <= X, n = a mod q} Lambda(n) (X - n)`. -/
def psi1AP (q a : ℕ) (X : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => n % q = a % q),
    ArithmeticFunction.vonMangoldt n * (X - (n : ℝ))

/-- Chebyshev prime-counting function in an arithmetic progression `sum_{n <= X, n = a mod q} Lambda(n)`. -/
def psiAP (q a : ℕ) (X : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => n % q = a % q),
    ArithmeticFunction.vonMangoldt n

private lemma sum_vonMangoldt_not_coprime_le (q : ℕ) (hq : 1 ≤ q) (X : ℝ) (hX : 1 ≤ X) :
    (∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n) ≤
      2 * (Real.log (q : ℝ) + 1) * (Real.log X + 1) := by
  let S := ((Finset.Icc 1 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q)).filter
    (fun n => ArithmeticFunction.vonMangoldt n ≠ 0)
  have hsum_eq : (∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases h : ArithmeticFunction.vonMangoldt n = 0 <;> simp [h]
  rw [hsum_eq]
  have hXpos : 0 < X := by linarith
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  let M : ℕ := Nat.log 2 ⌊X⌋₊
  let pairs := q.primeFactors ×ˢ Finset.Icc 1 M
  have hsub : S ⊆ pairs.image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨h1, hne⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI, hnc⟩ := Finset.mem_filter.mp h1
    have hpp : IsPrimePow n := by
      by_contra hnp
      exact hne (by simp [ArithmeticFunction.vonMangoldt_apply, hnp])
    obtain ⟨p, k, hp_nat, hk_pos, rfl⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp_nat
    have hpdvd : p ∣ q := by
      by_contra hnd
      have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr hnd
      exact hnc (hcop.pow_left k)
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
    have hk_le : k ≤ M := by
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      exact (Nat.pow_le_pow_left hp.two_le k).trans (Finset.mem_Icc.mp hI).2
    exact Finset.mem_image.mpr ⟨(p, k),
      Finset.mem_product.mpr ⟨hp_mem, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩, rfl⟩
  have hcard_pf : (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
    have h2pow : 2 ^ q.primeFactors.card ≤ q := by
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ q.primeFactors, p :=
            Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
    have h2R : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast h2pow
    have hlg := Real.log_le_log (by positivity) h2R
    rw [Real.log_pow] at hlg
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
      linarith
    nlinarith
  have hsum_biUnion_le : ∀ (T : Finset ℕ) (g : ℕ → Finset ℕ),
      (∑ n ∈ T.biUnion g, ArithmeticFunction.vonMangoldt n) ≤
        ∑ p ∈ T, ∑ n ∈ g p, ArithmeticFunction.vonMangoldt n := by
    intro T g
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hui := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g)
        (f := ArithmeticFunction.vonMangoldt)
      have hinter : 0 ≤ ∑ n ∈ g a ∩ s.biUnion g, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      linarith
  have hbound_pairs : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤
      ∑ p ∈ q.primeFactors, (Real.log X + 1) := by
    have hfib : S ⊆ q.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p ⌊X⌋₊)).image (fun k => p ^ k)) := by
      intro n hn
      obtain ⟨h1, hne⟩ := Finset.mem_filter.mp hn
      obtain ⟨hI, hnc⟩ := Finset.mem_filter.mp h1
      have hpp : IsPrimePow n := by
        by_contra hnp
        exact hne (by simp [ArithmeticFunction.vonMangoldt_apply, hnp])
      obtain ⟨p, k, hp_nat, hk_pos, rfl⟩ := hpp
      have hp : p.Prime := Nat.prime_iff.mpr hp_nat
      have hpdvd : p ∣ q := by
        by_contra hnd
        exact hnc (((hp.coprime_iff_not_dvd).mpr hnd).pow_left k)
      have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
      have hk_le : k ≤ Nat.log p ⌊X⌋₊ :=
        Nat.le_log_of_pow_le hp.one_lt (Finset.mem_Icc.mp hI).2
      exact Finset.mem_biUnion.mpr ⟨p, hp_mem,
        Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, rfl⟩⟩
    calc (∑ n ∈ S, ArithmeticFunction.vonMangoldt n)
        ≤ ∑ n ∈ q.primeFactors.biUnion
            (fun p => (Finset.Icc 1 (Nat.log p ⌊X⌋₊)).image (fun k => p ^ k)),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hfib
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ ∑ p ∈ q.primeFactors,
            ∑ n ∈ (Finset.Icc 1 (Nat.log p ⌊X⌋₊)).image (fun k => p ^ k),
              ArithmeticFunction.vonMangoldt n :=
          hsum_biUnion_le q.primeFactors _
      _ ≤ ∑ p ∈ q.primeFactors, (Real.log X + 1) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
          calc (∑ n ∈ (Finset.Icc 1 (Nat.log p ⌊X⌋₊)).image (fun k => p ^ k),
                ArithmeticFunction.vonMangoldt n)
              ≤ ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊X⌋₊), ArithmeticFunction.vonMangoldt (p ^ k) :=
                Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            _ = ∑ _k ∈ Finset.Icc 1 (Nat.log p ⌊X⌋₊), Real.log (p : ℝ) := by
                refine Finset.sum_congr rfl (fun k hk => ?_)
                have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
                exact ArithmeticFunction.vonMangoldt_apply_pow hk0 |>.trans
                  (ArithmeticFunction.vonMangoldt_apply_prime hpr)
            _ = (Nat.log p ⌊X⌋₊ : ℝ) * Real.log (p : ℝ) := by simp [Nat.card_Icc]
            _ ≤ Real.log X + 1 := by
                have hfl : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hXpos.le).mpr (by simpa using hX)
                have hpow : (p : ℝ) ^ (Nat.log p ⌊X⌋₊) ≤ X := by
                  have h1 : p ^ (Nat.log p ⌊X⌋₊) ≤ ⌊X⌋₊ :=
                    Nat.pow_log_le_self p (by omega)
                  exact (by exact_mod_cast h1 : (p : ℝ) ^ (Nat.log p ⌊X⌋₊) ≤ (⌊X⌋₊ : ℝ)).trans
                    (Nat.floor_le hXpos.le)
                have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
                have hlg := Real.log_le_log (pow_pos hpR_pos _) hpow
                rw [Real.log_pow] at hlg
                linarith
  calc (∑ n ∈ S, ArithmeticFunction.vonMangoldt n)
      ≤ ∑ _p ∈ q.primeFactors, (Real.log X + 1) := hbound_pairs
    _ = (q.primeFactors.card : ℝ) * (Real.log X + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Real.log (q : ℝ) + 1)) * (Real.log X + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * (Real.log (q : ℝ) + 1) * (Real.log X + 1) := by ring

private lemma psi1AP_grh_bound (hGRH : GRH) (q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q)
    (X : ℝ) (hX : 1 ≤ X) :
    |psi1AP q a X - X ^ 2 / (2 * (Nat.totient q : ℝ))| ≤
      (40 * grhLogDerivConst (1 / 16) + 20) * (Real.log (q : ℝ) + 1) * X ^ ((25 : ℝ) / 16) := by
  haveI : NeZero q := ⟨by omega⟩
  have hXpos : 0 < X := by linarith
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htot_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.totient q from Nat.totient_pos.mpr (by omega))
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  let C : ℝ := grhLogDerivConst (1 / 16)
  have hCpos : 0 < C := grhLogDerivConst_pos (by norm_num)
  -- Character orthogonality for a coprime to q
  let ua : (ZMod q)ˣ := ZMod.unitOfCoprime a ha
  have horth : ∀ n : ℕ,
      (∑ χ : DirichletCharacter ℂ q, (χ⁻¹) (a : ZMod q) * χ (n : ZMod q)) =
        if n % q = a % q then (Nat.totient q : ℂ) else 0 := by
    intro n
    have hrew : ∀ χ : DirichletCharacter ℂ q,
        (χ⁻¹) (a : ZMod q) * χ (n : ZMod q) = χ (((ua⁻¹ : (ZMod q)ˣ) : ZMod q) * (n : ZMod q)) := by
      intro χ
      have hcoe : (a : ZMod q) = (ua : ZMod q) := (ZMod.coe_unitOfCoprime a ha).symm
      rw [hcoe, MulChar.inv_apply, Ring.inverse_unit, ← map_mul]
    rw [Finset.sum_congr rfl (fun χ _ => hrew χ),
      DirichletCharacter.sum_characters_eq ℂ (((ua⁻¹ : (ZMod q)ˣ) : ZMod q) * (n : ZMod q))]
    have hiff : (((ua⁻¹ : (ZMod q)ˣ) : ZMod q) * (n : ZMod q) = 1) ↔ n % q = a % q := by
      rw [← ZMod.natCast_eq_natCast_iff']
      constructor
      · intro h
        have hm := congrArg (fun x : ZMod q => (ua : ZMod q) * x) h
        rw [← mul_assoc, Units.mul_inv, one_mul, mul_one, ZMod.coe_unitOfCoprime] at hm
        exact hm
      · intro h
        rw [h, ← ZMod.coe_unitOfCoprime a ha, Units.inv_mul]
    by_cases h : n % q = a % q
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  have hcard_chars : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.totient q := by
    have h := DirichletCharacter.sum_characters_eq ℂ (1 : ZMod q)
    simp only [map_one, Finset.sum_const, nsmul_eq_mul, mul_one, ite_true] at h
    exact_mod_cast h
  have hpsi1_orth : ((Nat.totient q : ℝ) : ℂ) * (psi1AP q a X : ℂ) =
      (X : ℂ) * ∑ χ : DirichletCharacter ℂ q, (χ⁻¹) (a : ZMod q) * rieszPsiChar χ X := by
    have hlhs : ((Nat.totient q : ℝ) : ℂ) * (psi1AP q a X : ℂ) =
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          (if n % q = a % q then (Nat.totient q : ℂ) else 0) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * ((X - (n : ℝ) : ℝ) : ℂ)) := by
      unfold psi1AP
      push_cast
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases h : n % q = a % q <;> simp [h] <;> ring
    rw [hlhs]
    have hrhs : (X : ℂ) * ∑ χ : DirichletCharacter ℂ q, (χ⁻¹) (a : ZMod q) * rieszPsiChar χ X =
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          (∑ χ : DirichletCharacter ℂ q, (χ⁻¹) (a : ZMod q) * χ (n : ZMod q)) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * ((X - (n : ℝ) : ℝ) : ℂ)) := by
      unfold rieszPsiChar
      rw [Finset.mul_sum]
      have hswap : (∑ χ : DirichletCharacter ℂ q,
          (X : ℂ) * ((χ⁻¹) (a : ZMod q) *
            ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * ((1 - (n : ℝ) / X : ℝ) : ℂ))) =
          ∑ χ : DirichletCharacter ℂ q,
            ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
              (χ⁻¹) (a : ZMod q) * χ (n : ZMod q) *
                ((ArithmeticFunction.vonMangoldt n : ℂ) * ((X - (n : ℝ) : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        have hXscale : (X : ℂ) * ((1 - (n : ℝ) / X : ℝ) : ℂ) = ((X - (n : ℝ) : ℝ) : ℂ) := by
          have : X * (1 - (n : ℝ) / X) = X - (n : ℝ) := by field_simp [hXpos.ne']
          exact_mod_cast this
        calc (X : ℂ) * ((χ⁻¹) (a : ZMod q) *
                ((ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * ((1 - (n : ℝ) / X : ℝ) : ℂ)))
            = (χ⁻¹) (a : ZMod q) * χ (n : ZMod q) *
                ((ArithmeticFunction.vonMangoldt n : ℂ) * ((X : ℂ) * ((1 - (n : ℝ) / X : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hXscale]
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [Finset.sum_mul]
    rw [hrhs]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [horth n]
  -- Split off the principal character χ = 1
  have h1_mem : (1 : DirichletCharacter ℂ q) ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) :=
    Finset.mem_univ _
  have hsum_split : (∑ χ : DirichletCharacter ℂ q, (χ⁻¹) (a : ZMod q) * rieszPsiChar χ X) =
      rieszPsiChar (1 : DirichletCharacter ℂ q) X +
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          (χ⁻¹) (a : ZMod q) * rieszPsiChar χ X := by
    rw [← Finset.add_sum_erase _ _ h1_mem]
    congr 1
    have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
    simp [MulChar.one_apply hunit]
  -- Compare principal character sum with unweighted rieszPsi X
  have hprinc_diff : ‖rieszPsiChar (1 : DirichletCharacter ℂ q) X - (rieszPsi X : ℂ)‖ ≤
      2 * (Real.log (q : ℝ) + 1) * (Real.log X + 1) := by
    have hdiff_sum : rieszPsiChar (1 : DirichletCharacter ℂ q) X - (rieszPsi X : ℂ) =
        -(∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
          ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / X) : ℝ) : ℂ)) := by
      unfold rieszPsiChar rieszPsi
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      have h1 : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q) *
              (1 - (n : ℂ) / (X : ℂ)) -
            (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (X : ℂ)) =
          if ¬ Nat.Coprime n q then
            -((ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (X : ℂ)))
          else 0 := by
        intro n _
        by_cases hcop : Nat.Coprime n q
        · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
          rw [ite_eq_right (not_not.mpr hcop), MulChar.one_apply hu]
          ring
        · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
          rw [ite_eq_left hcop, MulChar.map_nonunit _ hnu]
          ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    rw [hdiff_sum, norm_neg]
    calc ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
            ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / X) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
            ‖((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / X) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
            ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hI := (Finset.mem_filter.mp hn).1
          have hnX : (n : ℝ) ≤ X := (Nat.le_floor_iff hXpos.le).mp (Finset.mem_Icc.mp hI).2
          have hw0 : 0 ≤ 1 - (n : ℝ) / X := sub_nonneg.mpr ((div_le_one hXpos).mpr hnX)
          have hw1 : 1 - (n : ℝ) / X ≤ 1 := sub_le_self 1 (by positivity)
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hw0)]
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg hw1
      _ ≤ 2 * (Real.log (q : ℝ) + 1) * (Real.log X + 1) :=
          sum_vonMangoldt_not_coprime_le q hq X hX
  have hlogX_rpow : Real.log X + 1 ≤ 4 * X ^ ((9 : ℝ) / 16) := by
    have h1 : Real.log X ≤ 2 * Real.sqrt X := by
      have h0 := log_one_add_le_two_sqrt (t := X - 1) (by linarith)
      have hsq : Real.sqrt (X - 1) ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
      have heq : 1 + (X - 1) = X := by ring
      rw [heq] at h0
      linarith
    have h2 : Real.sqrt X ≤ X ^ ((9 : ℝ) / 16) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ ((9 : ℝ) / 16) := Real.one_le_rpow hX (by norm_num)
    linarith
  have hprinc_total : ‖rieszPsiChar (1 : DirichletCharacter ℂ q) X - ((X / 2 : ℝ) : ℂ)‖ ≤
      (20 * C + 10) * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16) := by
    have h1 : ‖(rieszPsi X : ℂ) - ((X / 2 : ℝ) : ℂ)‖ ≤ (20 * C + 2) * X ^ ((9 : ℝ) / 16) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact rieszPsi_grh_bound hGRH X hX
    have htri : ‖rieszPsiChar (1 : DirichletCharacter ℂ q) X - ((X / 2 : ℝ) : ℂ)‖ ≤
        ‖rieszPsiChar (1 : DirichletCharacter ℂ q) X - (rieszPsi X : ℂ)‖ +
          ‖(rieszPsi X : ℂ) - ((X / 2 : ℝ) : ℂ)‖ := by
      have heq : rieszPsiChar (1 : DirichletCharacter ℂ q) X - ((X / 2 : ℝ) : ℂ) =
          (rieszPsiChar (1 : DirichletCharacter ℂ q) X - (rieszPsi X : ℂ)) +
            ((rieszPsi X : ℂ) - ((X / 2 : ℝ) : ℂ)) := by ring
      rw [heq]
      exact norm_add_le _ _
    have h2 : 2 * (Real.log (q : ℝ) + 1) * (Real.log X + 1) ≤
        8 * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16) := by
      have := mul_le_mul_of_nonneg_left hlogX_rpow (show 0 ≤ 2 * (Real.log (q : ℝ) + 1) by positivity)
      linarith
    have h3 : (20 * C + 2) * X ^ ((9 : ℝ) / 16) ≤
        (20 * C + 2) * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16) := by
      have hnn : 0 ≤ (20 * C + 2) * X ^ ((9 : ℝ) / 16) := by positivity
      calc (20 * C + 2) * X ^ ((9 : ℝ) / 16)
          = (20 * C + 2) * X ^ ((9 : ℝ) / 16) * 1 := (mul_one _).symm
        _ ≤ (20 * C + 2) * X ^ ((9 : ℝ) / 16) * (Real.log (q : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hnn
        _ = (20 * C + 2) * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16) := by ring
    linarith
  -- Nonprincipal sum bound
  have hnonprinc_total :
      ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          (χ⁻¹) (a : ZMod q) * rieszPsiChar χ X‖ ≤
        (Nat.totient q : ℝ) * (20 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) := by
    calc ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            (χ⁻¹) (a : ZMod q) * rieszPsiChar χ X‖
        ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            ‖(χ⁻¹) (a : ZMod q) * rieszPsiChar χ X‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            (20 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) := by
          refine Finset.sum_le_sum (fun χ hχ => ?_)
          have hne1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
          have hq3 : 3 ≤ q := by
            by_contra hlt
            have htot1 : Nat.totient q = 1 := by
              have : q = 1 ∨ q = 2 := by omega
              rcases this with rfl | rfl <;> decide
            have hcard1 : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = 1 := by
              rw [hcard_chars, htot1]
            have hsub : ({χ, 1} : Finset (DirichletCharacter ℂ q)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have h2le : 2 ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card := by
              calc 2 = ({χ, 1} : Finset (DirichletCharacter ℂ q)).card :=
                    (Finset.card_pair hne1).symm
                _ ≤ _ := Finset.card_le_card hsub
            omega
          rw [norm_mul]
          calc ‖(χ⁻¹) (a : ZMod q)‖ * ‖rieszPsiChar χ X‖
              ≤ 1 * ‖rieszPsiChar χ X‖ :=
                mul_le_mul_of_nonneg_right ((χ⁻¹).norm_le_one _) (norm_nonneg _)
            _ = ‖rieszPsiChar χ X‖ := one_mul _
            _ ≤ 20 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16) :=
                rieszPsiChar_grh_bound hGRH hq3 χ hne1 X hX
      _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) *
            (20 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) := by simp
      _ ≤ (Nat.totient q : ℝ) * (20 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card ≤
              (Finset.univ : Finset (DirichletCharacter ℂ q)).card := Finset.card_erase_le
          rw [hcard_chars] at hle
          exact_mod_cast hle
  -- Combine and divide by φ(q)
  have hcomb : ‖((Nat.totient q : ℝ) : ℂ) * (psi1AP q a X : ℂ) - ((X ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      (Nat.totient q : ℝ) * ((40 * C + 20) * (Real.log (q : ℝ) + 1) * X ^ ((25 : ℝ) / 16)) := by
    rw [hpsi1_orth, hsum_split]
    have hX2 : ((X ^ 2 / 2 : ℝ) : ℂ) = (X : ℂ) * ((X / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hX2, mul_add, add_sub_right_comm, ← mul_sub]
    have hXmul : X * X ^ ((9 : ℝ) / 16) = X ^ ((25 : ℝ) / 16) := by
      rw [show (25 : ℝ) / 16 = 1 + (9 : ℝ) / 16 by norm_num, Real.rpow_add hXpos, Real.rpow_one]
    calc ‖(X : ℂ) * (rieszPsiChar (1 : DirichletCharacter ℂ q) X - ((X / 2 : ℝ) : ℂ)) +
            (X : ℂ) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              (χ⁻¹) (a : ZMod q) * rieszPsiChar χ X‖
        ≤ ‖(X : ℂ) * (rieszPsiChar (1 : DirichletCharacter ℂ q) X - ((X / 2 : ℝ) : ℂ))‖ +
            ‖(X : ℂ) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              (χ⁻¹) (a : ZMod q) * rieszPsiChar χ X‖ := norm_add_le _ _
      _ = X * ‖rieszPsiChar (1 : DirichletCharacter ℂ q) X - ((X / 2 : ℝ) : ℂ)‖ +
            X * ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              (χ⁻¹) (a : ZMod q) * rieszPsiChar χ X‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXpos]
      _ ≤ X * ((20 * C + 10) * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16)) +
            X * ((Nat.totient q : ℝ) * (20 * C * (Real.log (q : ℝ) + 1) * X ^ ((9 : ℝ) / 16))) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hprinc_total hXpos.le)
            (mul_le_mul_of_nonneg_left hnonprinc_total hXpos.le)
      _ = (20 * C + 10) * (Real.log (q : ℝ) + 1) * (X * X ^ ((9 : ℝ) / 16)) +
            (Nat.totient q : ℝ) * (20 * C * (Real.log (q : ℝ) + 1) * (X * X ^ ((9 : ℝ) / 16))) := by ring
      _ = (20 * C + 10) * (Real.log (q : ℝ) + 1) * X ^ ((25 : ℝ) / 16) +
            (Nat.totient q : ℝ) * (20 * C * (Real.log (q : ℝ) + 1) * X ^ ((25 : ℝ) / 16)) := by
          rw [hXmul]
      _ ≤ (Nat.totient q : ℝ) * ((20 * C + 10) * (Real.log (q : ℝ) + 1) * X ^ ((25 : ℝ) / 16)) +
            (Nat.totient q : ℝ) * (20 * C * (Real.log (q : ℝ) + 1) * X ^ ((25 : ℝ) / 16)) := by
          have hnn : 0 ≤ (20 * C + 10) * (Real.log (q : ℝ) + 1) * X ^ ((25 : ℝ) / 16) := by positivity
          nlinarith
      _ ≤ (Nat.totient q : ℝ) * ((40 * C + 20) * (Real.log (q : ℝ) + 1) * X ^ ((25 : ℝ) / 16)) := by
          nlinarith [show 0 ≤ (Real.log (q : ℝ) + 1) * X ^ ((25 : ℝ) / 16) by positivity]
  have hreal : |(Nat.totient q : ℝ) * psi1AP q a X - X ^ 2 / 2| ≤
      (Nat.totient q : ℝ) * ((40 * C + 20) * (Real.log (q : ℝ) + 1) * X ^ ((25 : ℝ) / 16)) := by
    have hnormC : ‖((Nat.totient q : ℝ) : ℂ) * (psi1AP q a X : ℂ) - ((X ^ 2 / 2 : ℝ) : ℂ)‖ =
        |(Nat.totient q : ℝ) * psi1AP q a X - X ^ 2 / 2| := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rwa [← hnormC]
  have hfactor : |(Nat.totient q : ℝ) * psi1AP q a X - X ^ 2 / 2| =
      (Nat.totient q : ℝ) * |psi1AP q a X - X ^ 2 / (2 * (Nat.totient q : ℝ))| := by
    have heq : (Nat.totient q : ℝ) * psi1AP q a X - X ^ 2 / 2 =
        (Nat.totient q : ℝ) * (psi1AP q a X - X ^ 2 / (2 * (Nat.totient q : ℝ))) := by
      field_simp [htot_pos.ne']
    rw [heq, abs_mul, abs_of_pos htot_pos]
  rw [hfactor] at hreal
  exact (mul_le_mul_iff_right₀ htot_pos).mp hreal

private lemma psi1AP_tauberian_upper (q a : ℕ) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    h * psiAP q a x ≤ psi1AP q a (x + h) - psi1AP q a x := by
  unfold psi1AP psiAP
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q) ⊆
      (Finset.Icc 1 ⌊x + h⌋₊).filter (fun n => n % q = a % q) := by
    intro n hn
    obtain ⟨hI, hmod⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1, hle.trans (Nat.floor_mono (by linarith))⟩, hmod⟩
  have hsplit := Finset.sum_sdiff hsub (f := fun n => ArithmeticFunction.vonMangoldt n * (x + h - (n : ℝ)))
  have hnonneg : 0 ≤ ∑ n ∈ ((Finset.Icc 1 ⌊x + h⌋₊).filter (fun n => n % q = a % q)) \
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q)),
      ArithmeticFunction.vonMangoldt n * (x + h - (n : ℝ)) := by
    refine Finset.sum_nonneg (fun n hn => ?_)
    have hI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).1
    have hnle : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hI).2
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)
  have hdiff : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
      ArithmeticFunction.vonMangoldt n * (x + h - (n : ℝ))) -
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
      ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))) =
      h * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
        ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  linarith

private lemma psi1AP_tauberian_lower (q a : ℕ) {x h : ℝ} (hx : h ≤ x) (hh : 0 < h) :
    psi1AP q a x - psi1AP q a (x - h) ≤ h * psiAP q a x := by
  unfold psi1AP psiAP
  have hsub : (Finset.Icc 1 ⌊x - h⌋₊).filter (fun n => n % q = a % q) ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q) := by
    intro n hn
    obtain ⟨hI, hmod⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1, hle.trans (Nat.floor_mono (by linarith))⟩, hmod⟩
  have hsplit := Finset.sum_sdiff hsub (f := fun n => ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)))
  have hsplit_psi := Finset.sum_sdiff hsub (f := fun n => ArithmeticFunction.vonMangoldt n)
  have hsdiff_le : (∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q)) \
      ((Finset.Icc 1 ⌊x - h⌋₊).filter (fun n => n % q = a % q)),
      ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))) ≤
      h * ∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q)) \
        ((Finset.Icc 1 ⌊x - h⌋₊).filter (fun n => n % q = a % q)),
        ArithmeticFunction.vonMangoldt n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n hn => ?_)
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hI, hmod⟩ := Finset.mem_filter.mp hmem
    have hgt : x - h < (n : ℝ) := by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hI).1
      have hnot_le : ¬ n ≤ ⌊x - h⌋₊ := fun hle =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hle⟩, hmod⟩)
      exact lt_of_not_ge (fun hle => hnot_le ((Nat.le_floor_iff (by linarith)).mpr hle))
    have hxh : x - (n : ℝ) ≤ h := by linarith
    have h1 := mul_le_mul_of_nonneg_left hxh (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    linarith
  have hdiff : (∑ n ∈ (Finset.Icc 1 ⌊x - h⌋₊).filter (fun n => n % q = a % q),
      ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))) -
      (∑ n ∈ (Finset.Icc 1 ⌊x - h⌋₊).filter (fun n => n % q = a % q),
      ArithmeticFunction.vonMangoldt n * (x - h - (n : ℝ))) =
      h * ∑ n ∈ (Finset.Icc 1 ⌊x - h⌋₊).filter (fun n => n % q = a % q),
        ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  nlinarith

/-- Uniform GRH prime-number theorem in arithmetic progressions:
    `|psi(x; q, a) - x / phi(q)| <= C_ap * (log q + 1) * x^(25/32)` for all `q >= 1`,
    `Coprime a q`, and `x >= 1`. -/
theorem psiAP_grh_bound (hGRH : GRH) :
    ∃ C_ap : ℝ, 0 < C_ap ∧ ∀ (q a : ℕ), 1 ≤ q → Nat.Coprime a q → ∀ x : ℝ, 1 ≤ x →
      |psiAP q a x - x / (Nat.totient q : ℝ)| ≤
        C_ap * (Real.log (q : ℝ) + 1) * x ^ ((25 : ℝ) / 32) := by
  let C1 : ℝ := 40 * grhLogDerivConst (1 / 16) + 20
  have hC1_pos : 0 < C1 := by
    have := grhLogDerivConst_pos (δ := 1 / 16) (by norm_num)
    dsimp only [C1]; linarith
  let C_ap : ℝ := max (1 + 16 * C1) 1000
  have hCap_pos : 0 < C_ap := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1000) (le_max_right _ _)
  refine ⟨C_ap, hCap_pos, fun q a hq ha x hx => ?_⟩
  have htot_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.totient q from Nat.totient_pos.mpr (by omega))
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hxpos : 0 < x := by linarith
  by_cases h64 : x < 64
  · -- Small x < 64: trivial bound
    have hpsi_nn : 0 ≤ psiAP q a x :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hpsi_le : psiAP q a x ≤ 64 * 5 := by
      unfold psiAP
      calc (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
              ArithmeticFunction.vonMangoldt n)
          ≤ ∑ _n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), (5 : ℝ) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            have hI := (Finset.mem_filter.mp hn).1
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hI).1
            have hnle : (n : ℝ) ≤ 64 := ((Nat.le_floor_iff hxpos.le).mp (Finset.mem_Icc.mp hI).2).trans h64.le
            have hlog64 : Real.log 64 ≤ 5 := by
              have h1 : (64 : ℝ) ≤ Real.exp 5 := by
                have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
                calc (64 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
                  _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
                  _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
              exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              ((Real.log_le_log (by exact_mod_cast hn1) hnle).trans hlog64)
        _ ≤ (((Finset.Icc 1 ⌊x⌋₊).card : ℕ) : ℝ) * 5 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by norm_num)
        _ ≤ 64 * 5 := by
            rw [Nat.card_Icc]
            have hfl : ⌊x⌋₊ ≤ 64 := Nat.floor_le_of_le h64.le
            have hle : ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ 64 := by exact_mod_cast (show ⌊x⌋₊ + 1 - 1 ≤ 64 by omega)
            linarith
    have hmain_le : x / (Nat.totient q : ℝ) ≤ 64 := by
      exact (div_le_self hxpos.le htot_ge1).trans h64.le
    have h1le : (1 : ℝ) ≤ x ^ ((25 : ℝ) / 32) := Real.one_le_rpow hx (by norm_num)
    have h1000 : (1000 : ℝ) ≤ C_ap := le_max_right _ _
    have habs : |psiAP q a x - x / (Nat.totient q : ℝ)| ≤ 1000 := by
      rw [abs_le]
      constructor <;> linarith [div_nonneg hxpos.le htot_pos.le]
    calc |psiAP q a x - x / (Nat.totient q : ℝ)| ≤ 1000 := habs
      _ ≤ C_ap * 1 * 1 := by linarith
      _ ≤ C_ap * (Real.log (q : ℝ) + 1) * x ^ ((25 : ℝ) / 32) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCap_pos.le)
            h1le (by norm_num) (by positivity)
  · -- Large x >= 64: Tauberian difference with h = x^(25/32)
    have h64' : 64 ≤ x := le_of_not_gt h64
    set h : ℝ := x ^ ((25 : ℝ) / 32)
    have hh_pos : 0 < h := Real.rpow_pos_of_pos hxpos _
    have hratio : 2 * h ≤ x := by
      have h7 : (2 : ℝ) ≤ x ^ ((7 : ℝ) / 32) := by
        have h64_7 : (2 : ℝ) ≤ (64 : ℝ) ^ ((7 : ℝ) / 32) := by
          have hpow : (2 : ℝ) ^ (32 : ℕ) ≤ ((64 : ℝ) ^ ((7 : ℝ) / 32)) ^ (32 : ℕ) := by
            rw [← Real.rpow_natCast ((64 : ℝ) ^ ((7 : ℝ) / 32)) 32,
              ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num : 32 ≠ 0) (by positivity) hpow
        exact h64_7.trans (Real.rpow_le_rpow (by norm_num) h64' (by norm_num))
      have hmul : x ^ ((7 : ℝ) / 32) * h = x := by
        dsimp only [h]
        rw [← Real.rpow_add hxpos]
        norm_num
      nlinarith only [h7, hmul, hh_pos]
    have hxmh_ge1 : 1 ≤ x - h := by linarith
    have hxph_ge1 : 1 ≤ x + h := by linarith
    have hxph_le2x : x + h ≤ 2 * x := by linarith
    have h2pow : (2 : ℝ) ^ ((25 : ℝ) / 16) ≤ 4 := by
      calc (2 : ℝ) ^ ((25 : ℝ) / 16) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hE_x := psi1AP_grh_bound hGRH q a hq ha x hx
    have hE_p := psi1AP_grh_bound hGRH q a hq ha (x + h) hxph_ge1
    have hE_m := psi1AP_grh_bound hGRH q a hq ha (x - h) hxmh_ge1
    have hEp_le : (x + h) ^ ((25 : ℝ) / 16) ≤ 4 * x ^ ((25 : ℝ) / 16) := by
      calc (x + h) ^ ((25 : ℝ) / 16) ≤ (2 * x) ^ ((25 : ℝ) / 16) :=
            Real.rpow_le_rpow (by positivity) hxph_le2x (by norm_num)
        _ = (2 : ℝ) ^ ((25 : ℝ) / 16) * x ^ ((25 : ℝ) / 16) :=
            Real.mul_rpow (by norm_num) hxpos.le
        _ ≤ 4 * x ^ ((25 : ℝ) / 16) :=
            mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hxpos.le _)
    have hEm_le : (x - h) ^ ((25 : ℝ) / 16) ≤ x ^ ((25 : ℝ) / 16) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hh_sq : h * h = x ^ ((25 : ℝ) / 16) := by
      dsimp only [h]
      rw [← Real.rpow_add hxpos]
      norm_num
    have hdiv_rpow : x ^ ((25 : ℝ) / 16) / h = h := by
      rw [← hh_sq, mul_div_cancel_right₀ _ hh_pos.ne']
    have hup : psiAP q a x - x / (Nat.totient q : ℝ) ≤
        (1 + 16 * C1) * (Real.log (q : ℝ) + 1) * h := by
      have ht := psi1AP_tauberian_upper q a hxpos.le hh_pos
      have h1 : psi1AP q a (x + h) ≤ (x + h) ^ 2 / (2 * (Nat.totient q : ℝ)) +
          C1 * (Real.log (q : ℝ) + 1) * (4 * x ^ ((25 : ℝ) / 16)) := by
        have h := (abs_le.mp hE_p).2
        have hmul := mul_le_mul_of_nonneg_left hEp_le (show 0 ≤ C1 * (Real.log (q : ℝ) + 1) by positivity)
        dsimp only [C1] at h ⊢
        linarith
      have h2 : (x ^ 2 / (2 * (Nat.totient q : ℝ))) -
          C1 * (Real.log (q : ℝ) + 1) * x ^ ((25 : ℝ) / 16) ≤ psi1AP q a x := by
        have h := (abs_le.mp hE_x).1
        dsimp only [C1] at h ⊢
        linarith
      have hmain : (x + h) ^ 2 / (2 * (Nat.totient q : ℝ)) - x ^ 2 / (2 * (Nat.totient q : ℝ)) =
          h * (x / (Nat.totient q : ℝ)) + h ^ 2 / (2 * (Nat.totient q : ℝ)) := by
        field_simp [htot_pos.ne']
        ring
      have hsq_le : h ^ 2 / (2 * (Nat.totient q : ℝ)) ≤ h ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [htot_ge1, sq_nonneg h]
      have hcombined : h * (psiAP q a x - x / (Nat.totient q : ℝ)) ≤
          h * ((1 + 16 * C1) * (Real.log (q : ℝ) + 1) * h) := by
        have hrr : h * ((1 + 16 * C1) * (Real.log (q : ℝ) + 1) * h) =
            (Real.log (q : ℝ) + 1) * h ^ 2 + 16 * C1 * (Real.log (q : ℝ) + 1) * (h * h) := by ring
        rw [hrr, hh_sq]
        have hnn1 : 0 ≤ C1 * (Real.log (q : ℝ) + 1) * x ^ ((25 : ℝ) / 16) := by positivity
        nlinarith only [ht, h1, h2, hmain, hsq_le, hnn1, hlogq_nn, sq_nonneg h]
      exact (mul_le_mul_iff_right₀ hh_pos).mp hcombined
    have hlo : x / (Nat.totient q : ℝ) - psiAP q a x ≤
        (1 + 16 * C1) * (Real.log (q : ℝ) + 1) * h := by
      have ht := psi1AP_tauberian_lower q a (x := x) (h := h) (by linarith) hh_pos
      have h1 : (x ^ 2 / (2 * (Nat.totient q : ℝ))) -
          C1 * (Real.log (q : ℝ) + 1) * x ^ ((25 : ℝ) / 16) ≤ psi1AP q a x := by
        have h := (abs_le.mp hE_x).1
        dsimp only [C1] at h ⊢
        linarith
      have h2 : psi1AP q a (x - h) ≤ (x - h) ^ 2 / (2 * (Nat.totient q : ℝ)) +
          C1 * (Real.log (q : ℝ) + 1) * x ^ ((25 : ℝ) / 16) := by
        have h := (abs_le.mp hE_m).2
        have hmul := mul_le_mul_of_nonneg_left hEm_le (show 0 ≤ C1 * (Real.log (q : ℝ) + 1) by positivity)
        dsimp only [C1] at h ⊢
        linarith
      have hmain : x ^ 2 / (2 * (Nat.totient q : ℝ)) - (x - h) ^ 2 / (2 * (Nat.totient q : ℝ)) =
          h * (x / (Nat.totient q : ℝ)) - h ^ 2 / (2 * (Nat.totient q : ℝ)) := by
        field_simp [htot_pos.ne']
        ring
      have hsq_le : h ^ 2 / (2 * (Nat.totient q : ℝ)) ≤ h ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [htot_ge1, sq_nonneg h]
      have hcombined : h * (x / (Nat.totient q : ℝ) - psiAP q a x) ≤
          h * ((1 + 16 * C1) * (Real.log (q : ℝ) + 1) * h) := by
        have hrr : h * ((1 + 16 * C1) * (Real.log (q : ℝ) + 1) * h) =
            (Real.log (q : ℝ) + 1) * h ^ 2 + 16 * C1 * (Real.log (q : ℝ) + 1) * (h * h) := by ring
        rw [hrr, hh_sq]
        have hnn1 : 0 ≤ C1 * (Real.log (q : ℝ) + 1) * x ^ ((25 : ℝ) / 16) := by positivity
        nlinarith only [ht, h1, h2, hmain, hsq_le, hnn1, hlogq_nn, sq_nonneg h]
      exact (mul_le_mul_iff_right₀ hh_pos).mp hcombined
    have hle_Cap : 1 + 16 * C1 ≤ C_ap := le_max_left _ _
    have habs : |psiAP q a x - x / (Nat.totient q : ℝ)| ≤
        (1 + 16 * C1) * (Real.log (q : ℝ) + 1) * h :=
      abs_le.mpr ⟨by linarith, hup⟩
    exact habs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle_Cap (by positivity)) hh_pos.le)

end

end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
