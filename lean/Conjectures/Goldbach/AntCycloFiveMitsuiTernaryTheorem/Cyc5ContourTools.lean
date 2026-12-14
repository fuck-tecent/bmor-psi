import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Smooth

/-!
# Contour-Shifting and 2nd-Order Logarithmic Riesz Unsmoothing Tools

This module provides a self-contained analytic engine for shifting the vertical line of
integration in the `k = 2` logarithmic Riesz Mellin inversion formula (`sm_logRieszSum` from
`Cyc5Smooth.lean`) and unsmoothing the resulting sums via 2nd-order multiplicative finite
differences:

1. **Cauchy Rectangle Contour Shift**:
   - `ct_mellinInv_contour_shift`: shifts `mellinInv σ₀ (fun s => G s / s^3) (1 / X)` across the
     rectangle `[σ₁, σ₀] × [-T, T]`, yielding `O(B_G * X^σ₁ + (B_G + B_0) * X^σ₀ / T^2)`.
   - `ct_riesz_contour_shift_holo`: applies this directly to `sm_logRieszSum a X` when
     `LSeries a` extends holomorphically to `[σ₁, σ₀] × [-T, T]`.
   - `ct_riesz_contour_shift_pole`: subtracts the simple pole `1 / (s - 1)` using
     `sm_logRieszPoleKernel_mellinInv` and `sm_logRieszPoleKernel_inv`.
2. **Exact 2nd-Order Multiplicative Finite-Difference Unsmoothing**:
   - `ct_diff2`, `ct_K2`, `ct_diff2_K2` and exact pointwise kernel identities.
   - `ct_unsmooth_nonneg`: unsmooths nonnegative real Dirichlet coefficients `b n ≥ 0` with
     main term `X`.
   - `ct_unsmooth_short_nonneg` and `ct_unsmooth_complex`: unsmooths complex coefficients
     `‖a n‖ ≤ b n` with sharp error `4 * E_a / h^2 + 6 * h * X + 2 * E_b`.
3. **Asymptotic Balancing Helpers**:
   - `ct_exp_neg_sqrt_log_le`, `ct_rpow_sub_sqrt_log_le`, `ct_rpow_sub_log_rpow_le`, and
     `ct_balance_contour_error`.
-/

namespace Cyc5Mitsui

open Complex Real MeasureTheory Filter Topology Set

/-! ### Section 1: Elementary Complex Power, Exponential, and Tail Integral Bounds -/

lemma ct_cpow_inv_neg {X : ℝ} (hX : 0 < X) (s : ℂ) :
    ((1 / X : ℝ) : ℂ) ^ (-s) = (X : ℂ) ^ s := by
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hinv_ne : ((1 / X : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hX).ne'
  rw [Complex.cpow_def_of_ne_zero hinv_ne, Complex.cpow_def_of_ne_zero hXne]
  congr 1
  rw [← Complex.ofReal_log (one_div_pos.mpr hX).le, ← Complex.ofReal_log hX.le,
    one_div, Real.log_inv, Complex.ofReal_neg]
  ring

lemma ct_norm_cpow_ofReal_pos {X : ℝ} (hX : 0 < X) (s : ℂ) :
    ‖(X : ℂ) ^ s‖ = X ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hX s

lemma ct_differentiable_const_cpow_ofReal_pos {X : ℝ} (hX : 0 < X) :
    Differentiable ℂ (fun s : ℂ => (X : ℂ) ^ s) := by
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have heq : (fun s : ℂ => (X : ℂ) ^ s) = fun s : ℂ => Complex.exp (Complex.log (X : ℂ) * s) := by
    ext s; exact Complex.cpow_def_of_ne_zero hXne s
  rw [heq]
  exact ((differentiable_const _).mul differentiable_id).cexp

lemma ct_exp_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ x + x ^ 2 := by
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 2) (by decide)
  have hsum : ∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum, abs_of_nonneg hx0] at hb
  have h1 : Real.exp x - (1 + x) ≤ x ^ 2 * ((3 : ℝ) / 4) := by
    have hle := (abs_le.mp hb).2
    norm_num [Nat.factorial] at hle
    linarith
  nlinarith [sq_nonneg x]

lemma ct_inv_abs_cube_integrableOn_Ioi {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) (Set.Ioi T) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Set.Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hT
  refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
  dsimp only
  have ht0 : 0 < t := lt_trans hT ht
  rw [abs_of_pos ht0, Real.rpow_neg ht0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, one_div]

lemma ct_integral_Ioi_inv_abs_cube {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Ioi T, ((1 : ℝ) / |t| ^ 3) = 1 / (2 * T ^ 2) := by
  have hcongr : ∫ t in Set.Ioi T, ((1 : ℝ) / |t| ^ 3) = ∫ t in Set.Ioi T, t ^ (-3 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := lt_trans hT ht
    rw [abs_of_pos ht0, Real.rpow_neg ht0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hT]
  have hpow : T ^ ((-3 : ℝ) + 1) = (T ^ 2)⁻¹ := by
    rw [show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hT.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  field_simp
  ring

lemma ct_inv_abs_cube_integrableOn_Iic {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) (Set.Iic (-T)) := by
  have hIci : IntegrableOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) (Set.Ici T) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (ct_inv_abs_cube_integrableOn_Ioi hT)
  have hcomp : IntegrableOn (fun t : ℝ => (1 : ℝ) / |-t| ^ 3) (Neg.neg ⁻¹' Set.Ici T) := by
    have hmap : Measure.map Neg.neg (volume : Measure ℝ) = volume := Measure.map_neg_eq_self volume
    have h1 : Integrable (Set.indicator (Set.Ici T) (fun t : ℝ => (1 : ℝ) / |t| ^ 3)) volume :=
      (integrable_indicator_iff measurableSet_Ici).mpr hIci
    have h2 : Integrable (fun t : ℝ => Set.indicator (Set.Ici T) (fun u : ℝ => (1 : ℝ) / |u| ^ 3) (-t)) volume :=
      h1.comp_neg
    have hpre : (fun t : ℝ => Set.indicator (Set.Ici T) (fun u : ℝ => (1 : ℝ) / |u| ^ 3) (-t)) =
        Set.indicator (Neg.neg ⁻¹' Set.Ici T) (fun t : ℝ => (1 : ℝ) / |-t| ^ 3) := by
      ext t
      by_cases ht : -t ∈ Set.Ici T
      · simp only [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mem_preimage.mpr ht)]
      · simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show t ∉ Neg.neg ⁻¹' Set.Ici T from ht)]
    rw [hpre] at h2
    exact (integrable_indicator_iff (measurableSet_Ici.preimage measurable_neg)).mp h2
  have hset : Neg.neg ⁻¹' Set.Ici T = Set.Iic (-T) := by
    ext t; simp [Set.mem_Iic]
  rw [hset] at hcomp
  refine hcomp.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Iic

lemma ct_integral_Iic_inv_abs_cube {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Iic (-T), ((1 : ℝ) / |t| ^ 3) = 1 / (2 * T ^ 2) := by
  have h1 : ∫ t in Set.Iic (-T), ((1 : ℝ) / |t| ^ 3) =
      ∫ t : ℝ, Set.indicator (Set.Iic (-T)) (fun u : ℝ => (1 : ℝ) / |u| ^ 3) t :=
    (integral_indicator measurableSet_Iic).symm
  rw [h1, ← integral_neg_eq_self]
  have hfun : (fun t : ℝ => Set.indicator (Set.Iic (-T)) (fun u : ℝ => (1 : ℝ) / |u| ^ 3) (-t)) =
      Set.indicator (Set.Ici T) (fun u : ℝ => (1 : ℝ) / |u| ^ 3) := by
    ext t
    have hiff : -t ∈ Set.Iic (-T) ↔ t ∈ Set.Ici T := by simp [Set.mem_Iic, Set.mem_Ici]
    by_cases ht : t ∈ Set.Ici T
    · simp [Set.indicator, hiff.mpr ht, ht, abs_neg]
    · simp [Set.indicator, mt hiff.mp ht, ht]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  exact ct_integral_Ioi_inv_abs_cube hT

lemma ct_compl_Ioc_eq (T : ℝ) :
    (Set.Ioc (-T) T)ᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
  ext t
  simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le,
    Set.mem_union, Set.mem_Iic, Set.mem_Ioi]

lemma ct_inv_abs_cube_integrableOn_compl {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) (Set.Ioc (-T) T)ᶜ := by
  rw [ct_compl_Ioc_eq T]
  exact (ct_inv_abs_cube_integrableOn_Iic hT).union (ct_inv_abs_cube_integrableOn_Ioi hT)

lemma ct_integral_compl_Ioc_inv_abs_cube {T : ℝ} (hT : 0 < T) :
    ∫ t in (Set.Ioc (-T) T)ᶜ, ((1 : ℝ) / |t| ^ 3) = 1 / T ^ 2 := by
  rw [ct_compl_Ioc_eq T]
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ioi T) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [Set.mem_Iic] at ht1; rw [Set.mem_Ioi] at ht2; linarith
  rw [setIntegral_union hdisj measurableSet_Ioi
    (ct_inv_abs_cube_integrableOn_Iic hT) (ct_inv_abs_cube_integrableOn_Ioi hT),
    ct_integral_Iic_inv_abs_cube hT, ct_integral_Ioi_inv_abs_cube hT]
  ring

lemma ct_vertical_cube_integral_le {σ T : ℝ} (hσ : 3 / 4 ≤ σ) (hT : 0 < T) :
    ∫ t in (-T)..T, (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 ≤ 7 := by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  let g : ℝ → ℝ := fun t => if t ∈ Set.Ioc (-1 : ℝ) 1 then 3 else 1 / |t| ^ 3
  have hg_int : Integrable g := by
    have h1 : Integrable (Set.indicator (Set.Ioc (-1 : ℝ) 1) (fun _ : ℝ => (3 : ℝ))) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have h2 : Integrable (Set.indicator (Set.Ioc (-1 : ℝ) 1)ᶜ (fun t : ℝ => (1 : ℝ) / |t| ^ 3)) :=
      (integrable_indicator_iff measurableSet_Ioc.compl).mpr
        (ct_inv_abs_cube_integrableOn_compl (by norm_num : (0 : ℝ) < 1))
    have heq : g = fun t => Set.indicator (Set.Ioc (-1 : ℝ) 1) (fun _ => (3 : ℝ)) t +
        Set.indicator (Set.Ioc (-1 : ℝ) 1)ᶜ (fun u => (1 : ℝ) / |u| ^ 3) t := by
      ext t
      by_cases ht : t ∈ Set.Ioc (-1 : ℝ) 1
      · have hnot : t ∉ (Set.Ioc (-1 : ℝ) 1)ᶜ := fun h => h ht
        simp only [g, ite_eq_left ht, Set.indicator_of_mem ht, Set.indicator_of_notMem hnot, add_zero]
      · have hmem : t ∈ (Set.Ioc (-1 : ℝ) 1)ᶜ := ht
        simp only [g, ite_eq_right ht, Set.indicator_of_notMem ht, Set.indicator_of_mem hmem, zero_add]
    rw [heq]
    exact h1.add h2
  have hf_le : ∀ t : ℝ, (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 ≤ g t := by
    intro t
    have hσ0 : 0 < σ := by linarith
    have hre : σ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      calc σ = |((σ : ℂ) + (t : ℂ) * Complex.I).re| := by simp [abs_of_pos hσ0]
        _ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    have him : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      calc |t| = |((σ : ℂ) + (t : ℂ) * Complex.I).im| := by simp
        _ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    by_cases ht : t ∈ Set.Ioc (-1 : ℝ) 1
    · simp only [g, ite_eq_left ht]
      have hpow : (3 / 4 : ℝ) ^ 3 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (le_trans hσ hre) 3
      calc (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3
          ≤ 1 / (3 / 4 : ℝ) ^ 3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
        _ ≤ 3 := by norm_num
    · simp only [g, ite_eq_right ht]
      have habs : 1 ≤ |t| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have htpos : 0 < |t| := by linarith
      exact div_le_div_of_nonneg_left zero_le_one (pow_pos htpos 3)
        (pow_le_pow_left₀ htpos.le him 3)
  have hf_int : IntegrableOn (fun t : ℝ => (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3)
      (Set.Ioc (-T) T) := by
    have hcont : Continuous (fun t : ℝ => (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3) := by
      have hne : ∀ t : ℝ, ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 ≠ 0 := by
        intro t
        apply pow_ne_zero 3
        rw [norm_ne_zero_iff]
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      exact continuous_const.div
        (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm).pow 3) hne
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc (-T) T, (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 ≤
      ∫ t in Set.Ioc (-T) T, g t :=
    setIntegral_mono_on hf_int hg_int.integrableOn measurableSet_Ioc (fun t _ => hf_le t)
  have hge0 : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    by_cases ht : t ∈ Set.Ioc (-1 : ℝ) 1
    · simp only [g, ite_eq_left ht]; norm_num
    · simp only [g, ite_eq_right ht]; positivity
  have hle_full : ∫ t in Set.Ioc (-T) T, g t ≤ ∫ t : ℝ, g t :=
    setIntegral_le_integral hg_int (Eventually.of_forall hge0)
  have hg_val : ∫ t : ℝ, g t = 7 := by
    rw [← integral_add_compl measurableSet_Ioc hg_int]
    have hpart1 : ∫ t in Set.Ioc (-1 : ℝ) 1, g t = 6 := by
      have hc : ∫ t in Set.Ioc (-1 : ℝ) 1, g t = ∫ _t in Set.Ioc (-1 : ℝ) 1, (3 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioc (fun t ht => by simp only [g, ite_eq_left ht])
      rw [hc, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - (-1))]
      norm_num
    have hpart2 : ∫ t in (Set.Ioc (-1 : ℝ) 1)ᶜ, g t = 1 := by
      have hc : ∫ t in (Set.Ioc (-1 : ℝ) 1)ᶜ, g t =
          ∫ t in (Set.Ioc (-1 : ℝ) 1)ᶜ, ((1 : ℝ) / |t| ^ 3) :=
        setIntegral_congr_fun measurableSet_Ioc.compl
          (fun t ht => by simp only [g, ite_eq_right (show t ∉ Set.Ioc (-1 : ℝ) 1 from ht)])
      rw [hc, ct_integral_compl_Ioc_inv_abs_cube (by norm_num : (0 : ℝ) < 1)]
      norm_num
    linarith
  linarith

/-! ### Section 2: Cauchy Rectangle Contour Shift for `mellinInv` and `sm_logRieszSum` -/

lemma ct_LSeries_continuous_vertical {a : ℕ → ℂ} {σ₀ : ℝ}
    (ha : LSeriesSummable a (σ₀ : ℂ)) :
    Continuous (fun t : ℝ => LSeries a ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold LSeries
  refine continuous_tsum (u := fun n => ‖LSeries.term a (σ₀ : ℂ) n‖) ?_ ha.norm ?_
  · intro n
    by_cases hn : n = 0
    · subst hn; simp only [LSeries.term_zero]; exact continuous_const
    · simp only [LSeries.term_of_ne_zero hn]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hcpow : Continuous (fun t : ℝ => (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) := by
        have heq : (fun t : ℝ => (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) =
            fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) := by
          ext t; exact Complex.cpow_def_of_ne_zero hn0 _
        rw [heq]
        exact (continuous_const.mul (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).cexp
      exact continuous_const.div hcpow (fun t => by
        rw [Complex.cpow_def_of_ne_zero hn0]; exact Complex.exp_ne_zero _)
  · intro n t
    have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = (σ₀ : ℂ).re := by simp
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hre]

set_option maxHeartbeats 400000 in
/-- Generic Cauchy rectangle contour shift for `mellinInv σ₀ (fun s => G s / s^3) (1 / X)`. -/
theorem ct_mellinInv_contour_shift {G : ℂ → ℂ} {X σ₁ σ₀ T B_G B_0 : ℝ}
    (hX : 2 ≤ X) (hσ₁ : 3 / 4 ≤ σ₁) (hσ : σ₁ ≤ σ₀) (hσ₀ : σ₀ ≤ 2) (hT : 2 ≤ T)
    (hBG0 : 0 ≤ B_G) (hB00 : 0 ≤ B_0)
    (hdiff : DifferentiableOn ℂ G {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₀ ∧ |s.im| ≤ T})
    (hBG : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₀ → |s.im| ≤ T → ‖G s‖ ≤ B_G)
    (hB0 : ∀ t : ℝ, T ≤ |t| → ‖G ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B_0)
    (hmeas : AEStronglyMeasurable (fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) volume) :
    ‖mellinInv σ₀ (fun s : ℂ => G s / s ^ 3) (1 / X)‖ ≤
      4 * B_G * X ^ σ₁ + 4 * (B_G + B_0) * X ^ σ₀ / T ^ 2 := by
  have hXpos : 0 < X := by linarith
  have hσ₀pos : 0 < σ₀ := by linarith
  have hσ₁pos : 0 < σ₁ := by linarith
  have hTpos : 0 < T := by linarith
  let f : ℂ → ℂ := fun s => (X : ℂ) ^ s * (G s / s ^ 3)
  -- Express mellinInv in terms of f on the vertical line Re s = σ₀
  have hmellin_eq : mellinInv σ₀ (fun s : ℂ => G s / s ^ 3) (1 / X) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, f ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
    simp only [mellinInv, smul_eq_mul, Complex.real_smul, f]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [ct_cpow_inv_neg hXpos]
  rw [hmellin_eq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  -- Integrability of t ↦ f(σ₀ + t * I) on ℝ
  have hline₀ : Continuous (fun t : ℝ => (σ₀ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hf_int : Integrable (fun t : ℝ => f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) := by
    have hbase : Integrable (fun t : ℝ => (1 : ℂ) / ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3) :=
      sm_cube_inv_verticalIntegrable hσ₀pos
    have hdom : Integrable (fun t : ℝ =>
        (max B_G B_0 * X ^ σ₀) * ‖(1 : ℂ) / ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖) :=
      hbase.norm.const_mul (max B_G B_0 * X ^ σ₀)
    refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
    · dsimp only [f]
      have h1 : AEStronglyMeasurable (fun t : ℝ => (X : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) volume :=
        ((ct_differentiable_const_cpow_ofReal_pos hXpos).continuous.comp hline₀).aestronglyMeasurable
      have hne3 : ∀ t : ℝ, ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3 ≠ 0 := fun t =>
        pow_ne_zero 3 (fun h0 => by have := congrArg Complex.re h0; simp at this; linarith)
      have h2inv : AEStronglyMeasurable (fun t : ℝ => (((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3)⁻¹) volume :=
        ((hline₀.pow 3).inv₀ hne3).aestronglyMeasurable
      have hdiv : AEStronglyMeasurable (fun t : ℝ =>
          G ((σ₀ : ℂ) + (t : ℂ) * Complex.I) / ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3) volume := by
        simp_rw [div_eq_mul_inv]
        exact hmeas.mul h2inv
      exact h1.mul hdiv
    · dsimp [f]
      rw [norm_mul, norm_div, ct_norm_cpow_ofReal_pos hXpos,
        show ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ by simp, norm_div, norm_one]
      have hGb : ‖G ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ max B_G B_0 := by
        by_cases ht : |t| ≤ T
        · exact (hBG _ (by simp [hσ]) (by simp) (by simpa using ht)).trans (le_max_left _ _)
        · exact (hB0 t (le_of_not_ge ht)).trans (le_max_right _ _)
      have hnorm_eq : X ^ σ₀ * (‖G ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖) =
          (‖G ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ * X ^ σ₀) * (1 / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖) := by
        ring
      rw [hnorm_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hGb (Real.rpow_nonneg hXpos.le _)) (by positivity)
  -- Split ℝ into Set.Ioc (-T) T and its complement
  rw [← integral_add_compl measurableSet_Ioc hf_int]
  -- Apply Cauchy rectangle theorem on z = σ₁ - T*I, w = σ₀ + T*I
  let z : ℂ := (σ₁ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
  let w : ℂ := (σ₀ : ℂ) + (T : ℂ) * Complex.I
  have hrect_eq : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im =
      {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₀ ∧ |s.im| ≤ T} := by
    ext s
    have hzre : z.re = σ₁ := by simp [z]
    have hwre : w.re = σ₀ := by simp [w]
    have hzim : z.im = -T := by simp [z]
    have hwim : w.im = T := by simp [w]
    rw [hzre, hwre, hzim, hwim, Set.uIcc_of_le hσ, Set.uIcc_of_le (by linarith : -T ≤ T)]
    simp only [Complex.mem_reProdIm, Set.mem_Icc, Set.mem_ofPred_eq, abs_le]
    tauto
  have hf_diff : DifferentiableOn ℂ f (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    rw [hrect_eq]
    have hcpow : DifferentiableOn ℂ (fun s : ℂ => (X : ℂ) ^ s)
        {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₀ ∧ |s.im| ≤ T} :=
      (ct_differentiable_const_cpow_ofReal_pos hXpos).differentiableOn
    have hcube_ne : ∀ s ∈ {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₀ ∧ |s.im| ≤ T}, s ^ 3 ≠ 0 := by
      intro s hs
      apply pow_ne_zero 3
      intro h0
      have := hs.1
      rw [h0, Complex.zero_re] at this
      linarith
    exact hcpow.mul (hdiff.div ((differentiable_id.pow 3).differentiableOn) hcube_ne)
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hf_diff
  have hzre : z.re = σ₁ := by simp [z]
  have hwre : w.re = σ₀ := by simp [w]
  have hzim : z.im = -T := by simp [z]
  have hwim : w.im = T := by simp [w]
  rw [hzre, hwre, hzim, hwim] at hcauchy
  -- Solve for V_right = ∫ y in (-T)..T, f (σ₀ + y * I)
  have hV_right_eq :
      (∫ y in (-T)..T, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) +
      Complex.I * ((∫ x in σ₁..σ₀, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ₁..σ₀, f ((x : ℂ) + (T : ℂ) * Complex.I))) := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hc2 : ((∫ x in σ₁..σ₀, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
          (∫ x in σ₁..σ₀, f ((x : ℂ) + (T : ℂ) * Complex.I))) +
        Complex.I * ((∫ y in (-T)..T, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) = 0 := by
      simp only [smul_eq_mul] at hcauchy
      linear_combination hcauchy
    have hmul := congrArg (fun u => (-Complex.I) * u) hc2
    simp only [mul_zero] at hmul
    linear_combination hmul + (∫ y in (-T)..T, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) * Complex.I_mul_I
      - (∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) * Complex.I_mul_I
  -- Bound the four pieces
  -- 1. Left vertical edge: ‖V_left‖ ≤ 7 * B_G * X ^ σ₁
  have hV_left_le : ‖∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 7 * B_G * X ^ σ₁ := by
    have h1 : ‖∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        ∫ y in (-T)..T, ‖f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have hpt : ∀ y ∈ Set.Icc (-T) T,
        ‖f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (B_G * X ^ σ₁) * (1 / ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ 3) := by
      intro y hy
      have habs : |y| ≤ T := abs_le.mpr ⟨hy.1, hy.2⟩
      dsimp [f]
      rw [norm_mul, norm_div, norm_pow, ct_norm_cpow_ofReal_pos hXpos,
        show ((σ₁ : ℂ) + (y : ℂ) * Complex.I).re = σ₁ by simp]
      have hGb := hBG ((σ₁ : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp [hσ]) (by simpa using habs)
      have hmul : X ^ σ₁ * (‖G ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ / ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ 3) ≤
          X ^ σ₁ * (B_G / ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ 3) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hGb (by positivity))
          (Real.rpow_nonneg hXpos.le _)
      linarith [show X ^ σ₁ * (B_G / ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ 3) =
        (B_G * X ^ σ₁) * (1 / ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ 3) by ring]
    have hint1 : IntervalIntegrable (fun y : ℝ => ‖f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖) volume (-T) T := by
      have hline₁ : Continuous (fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hcont : ContinuousOn (fun y : ℝ => f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-T) T) := by
        refine hf_diff.continuousOn.comp hline₁.continuousOn (fun y hy => ?_)
        rw [hrect_eq]; rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hy
        exact ⟨by simp, by simp [hσ], by simpa [abs_le] using hy⟩
      exact (continuous_norm.comp_continuousOn hcont).intervalIntegrable
    have hint2 : IntervalIntegrable (fun y : ℝ => (B_G * X ^ σ₁) * (1 / ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ 3))
        volume (-T) T := by
      have hline₁ : Continuous (fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hcont : Continuous (fun y : ℝ => (B_G * X ^ σ₁) * (1 / ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ 3)) := by
        have hne : ∀ y : ℝ, ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ 3 ≠ 0 := fun y =>
          pow_ne_zero 3 (norm_ne_zero_iff.mpr fun h0 => by
            have := congrArg Complex.re h0; simp at this; linarith)
        exact continuous_const.mul (continuous_const.div ((hline₁.norm).pow 3) hne)
      exact hcont.intervalIntegrable _ _
    calc ‖∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ∫ y in (-T)..T, ‖f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ := h1
      _ ≤ ∫ y in (-T)..T, (B_G * X ^ σ₁) * (1 / ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ 3) :=
          intervalIntegral.integral_mono_on (by linarith) hint1 hint2 hpt
      _ = (B_G * X ^ σ₁) * ∫ y in (-T)..T, (1 / ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ 3) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (B_G * X ^ σ₁) * 7 :=
          mul_le_mul_of_nonneg_left (ct_vertical_cube_integral_le hσ₁ hTpos) (by positivity)
      _ = 7 * B_G * X ^ σ₁ := by ring
  -- 2. Horizontal edges (at im = ±T): each ≤ 2 * B_G * X ^ σ₀ / T ^ 3 ≤ B_G * X ^ σ₀ / T ^ 2
  have hH_le : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ x in σ₁..σ₀, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
        B_G * X ^ σ₀ / T ^ 2 := by
    intro sgn hsgn
    have habs_sT : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hTpos]
    have hpt : ∀ x ∈ Set.uIoc σ₁ σ₀,
        ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤ B_G * X ^ σ₀ / T ^ 3 := by
      intro x hx
      rw [Set.uIoc_of_le hσ] at hx
      dsimp [f]
      rw [norm_mul, norm_div, norm_pow, ct_norm_cpow_ofReal_pos hXpos,
        show ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).re = x by simp]
      have hGb := hBG ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
        (by simp [hx.1.le]) (by simp [hx.2]) (by simp [habs_sT])
      have hXle : X ^ x ≤ X ^ σ₀ := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) hx.2
      have hnorm_ge : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := by
        calc T = |((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im| := by simp [habs_sT]
          _ ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      have hpow_ge : T ^ 3 ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ ^ 3 :=
        pow_le_pow_left₀ hTpos.le hnorm_ge 3
      calc X ^ x * (‖G ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ /
            ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ ^ 3)
          ≤ X ^ σ₀ * (B_G / T ^ 3) :=
            mul_le_mul hXle
              (div_le_div₀ hBG0 hGb (pow_pos hTpos 3) hpow_ge)
              (by positivity) (Real.rpow_nonneg hXpos.le _)
        _ = B_G * X ^ σ₀ / T ^ 3 := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |σ₀ - σ₁| ≤ 2 := by rw [abs_of_nonneg (sub_nonneg.mpr hσ)]; linarith
    calc ‖∫ x in σ₁..σ₀, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
        ≤ (B_G * X ^ σ₀ / T ^ 3) * |σ₀ - σ₁| := hnorm
      _ ≤ (B_G * X ^ σ₀ / T ^ 3) * 2 := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ ≤ (B_G * X ^ σ₀ / T ^ 3) * T := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = B_G * X ^ σ₀ / T ^ 2 := by field_simp
  have hH_bot := hH_le (-1) (by norm_num)
  simp only [neg_one_mul] at hH_bot
  have hH_top := hH_le 1 (by norm_num)
  simp only [one_mul] at hH_top
  -- 3. Tail integral on (Set.Ioc (-T) T)ᶜ: ≤ B_0 * X ^ σ₀ / T ^ 2
  have hTail_le : ‖∫ t in (Set.Ioc (-T) T)ᶜ, f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      B_0 * X ^ σ₀ / T ^ 2 := by
    have h1 : ‖∫ t in (Set.Ioc (-T) T)ᶜ, f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ∫ t in (Set.Ioc (-T) T)ᶜ, ‖f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_integral_le_integral_norm _
    have hpt : ∀ t ∈ (Set.Ioc (-T) T)ᶜ,
        ‖f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (B_0 * X ^ σ₀) * (1 / |t| ^ 3) := by
      intro t ht
      have htT : T ≤ |t| := by
        rw [ct_compl_Ioc_eq T] at ht
        rcases ht with h | h
        · rw [Set.mem_Iic] at h; rw [abs_of_nonpos (by linarith)]; linarith
        · rw [Set.mem_Ioi] at h; rw [abs_of_pos (by linarith)]; linarith
      have htpos : 0 < |t| := lt_of_lt_of_le hTpos htT
      dsimp [f]
      rw [norm_mul, norm_div, norm_pow, ct_norm_cpow_ofReal_pos hXpos,
        show ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ by simp]
      have hnorm_ge : |t| ≤ ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ := by
        calc |t| = |((σ₀ : ℂ) + (t : ℂ) * Complex.I).im| := by simp
          _ ≤ ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      have hdiv : ‖G ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ / ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 ≤
          B_0 / |t| ^ 3 :=
        div_le_div₀ hB00 (hB0 t htT) (pow_pos htpos 3) (pow_le_pow_left₀ htpos.le hnorm_ge 3)
      have hmul := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hXpos.le σ₀)
      linarith [show X ^ σ₀ * (B_0 / |t| ^ 3) = (B_0 * X ^ σ₀) * (1 / |t| ^ 3) by ring]
    calc ‖∫ t in (Set.Ioc (-T) T)ᶜ, f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, ‖f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ := h1
      _ ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, (B_0 * X ^ σ₀) * (1 / |t| ^ 3) :=
          setIntegral_mono_on hf_int.norm.integrableOn
            ((ct_inv_abs_cube_integrableOn_compl hTpos).const_mul _)
            measurableSet_Ioc.compl hpt
      _ = (B_0 * X ^ σ₀) * ∫ t in (Set.Ioc (-T) T)ᶜ, ((1 : ℝ) / |t| ^ 3) :=
          integral_const_mul _ _
      _ = (B_0 * X ^ σ₀) * (1 / T ^ 2) := by rw [ct_integral_compl_Ioc_inv_abs_cube hTpos]
      _ = B_0 * X ^ σ₀ / T ^ 2 := by ring
  -- Combine all bounds with 1 / (2 * π) ≤ 1 / 6 ≤ 1 / 2
  have hV_right_le : ‖∫ t in Set.Ioc (-T) T, f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      7 * B_G * X ^ σ₁ + 2 * B_G * X ^ σ₀ / T ^ 2 := by
    rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T), hV_right_eq]
    have htri : ‖(∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.I * ((∫ x in σ₁..σ₀, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
            (∫ x in σ₁..σ₀, f ((x : ℂ) + (T : ℂ) * Complex.I)))‖ ≤
        ‖∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ +
          ‖∫ x in σ₁..σ₀, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ +
          ‖∫ x in σ₁..σ₀, f ((x : ℂ) + (T : ℂ) * Complex.I)‖ := by
      calc _ ≤ ‖∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ +
              ‖Complex.I * ((∫ x in σ₁..σ₀, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
                (∫ x in σ₁..σ₀, f ((x : ℂ) + (T : ℂ) * Complex.I)))‖ := norm_add_le _ _
        _ = ‖∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ +
              ‖(∫ x in σ₁..σ₀, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
                (∫ x in σ₁..σ₀, f ((x : ℂ) + (T : ℂ) * Complex.I))‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ ‖∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ +
              (‖∫ x in σ₁..σ₀, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ +
                ‖∫ x in σ₁..σ₀, f ((x : ℂ) + (T : ℂ) * Complex.I)‖) := by
            gcongr; exact norm_sub_le _ _
        _ = _ := by ring
    linarith [show B_G * X ^ σ₀ / T ^ 2 + B_G * X ^ σ₀ / T ^ 2 = 2 * B_G * X ^ σ₀ / T ^ 2 by ring]
  have hpi : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 2 := by
    have hp : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hsum_le : ‖(∫ t in Set.Ioc (-T) T, f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) +
        ∫ t in (Set.Ioc (-T) T)ᶜ, f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      7 * B_G * X ^ σ₁ + 2 * (B_G + B_0) * X ^ σ₀ / T ^ 2 := by
    have htri := norm_add_le (∫ t in Set.Ioc (-T) T, f ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      (∫ t in (Set.Ioc (-T) T)ᶜ, f ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
    have hge : 2 * B_G * X ^ σ₀ / T ^ 2 + B_0 * X ^ σ₀ / T ^ 2 ≤
        2 * (B_G + B_0) * X ^ σ₀ / T ^ 2 := by
      have hpos : 0 ≤ B_0 * X ^ σ₀ / T ^ 2 := by positivity
      linarith [show 2 * (B_G + B_0) * X ^ σ₀ / T ^ 2 =
        2 * B_G * X ^ σ₀ / T ^ 2 + 2 * (B_0 * X ^ σ₀ / T ^ 2) by ring]
    linarith
  calc (1 / (2 * Real.pi)) * ‖(∫ t in Set.Ioc (-T) T, f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) +
          ∫ t in (Set.Ioc (-T) T)ᶜ, f ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (1 / 2) * (7 * B_G * X ^ σ₁ + 2 * (B_G + B_0) * X ^ σ₀ / T ^ 2) :=
        mul_le_mul hpi hsum_le (norm_nonneg _) (by norm_num)
    _ = (7 / 2 : ℝ) * B_G * X ^ σ₁ + (B_G + B_0) * X ^ σ₀ / T ^ 2 := by ring
    _ ≤ 4 * B_G * X ^ σ₁ + 4 * (B_G + B_0) * X ^ σ₀ / T ^ 2 := by
        have h1 : 0 ≤ B_G * X ^ σ₁ := by positivity
        have h2 : 0 ≤ (B_G + B_0) * X ^ σ₀ / T ^ 2 := by positivity
        have h3 : 4 * (B_G + B_0) * X ^ σ₀ / T ^ 2 = 4 * ((B_G + B_0) * X ^ σ₀ / T ^ 2) := by ring
        linarith

/-- **Holomorphic Cauchy Contour Shift for `sm_logRieszSum`**:
If `LSeries a` agrees with `F` on `Re s = σ₀`, `F` is holomorphic on `[σ₁, σ₀] × [-T, T]`
with `‖F s‖ ≤ B_F`, and `‖F (σ₀ + t * I)‖ ≤ B_0` for `|t| ≥ T`, then
`‖sm_logRieszSum a X‖ ≤ 4 * B_F * X ^ σ₁ + 4 * (B_F + B_0) * X ^ σ₀ / T ^ 2`. -/
theorem ct_riesz_contour_shift_holo {a : ℕ → ℂ} {F : ℂ → ℂ} {X σ₁ σ₀ T B_F B_0 : ℝ}
    (hX : 2 ≤ X) (hσ₁ : 3 / 4 ≤ σ₁) (hσ : σ₁ ≤ σ₀) (hσ₀ : σ₀ ≤ 2) (hT : 2 ≤ T)
    (hBF0 : 0 ≤ B_F) (hB00 : 0 ≤ B_0)
    (habs : LSeriesSummable a (σ₀ : ℂ))
    (heq : ∀ t : ℝ, F ((σ₀ : ℂ) + (t : ℂ) * Complex.I) =
      LSeries a ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
    (hdiff : DifferentiableOn ℂ F {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₀ ∧ |s.im| ≤ T})
    (hBF : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₀ → |s.im| ≤ T → ‖F s‖ ≤ B_F)
    (hB0 : ∀ t : ℝ, T ≤ |t| → ‖F ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B_0) :
    ‖sm_logRieszSum a X‖ ≤
      4 * B_F * X ^ σ₁ + 4 * (B_F + B_0) * X ^ σ₀ / T ^ 2 := by
  have hσ₀pos : 0 < σ₀ := by linarith
  have hXpos : 0 < X := by linarith
  rw [← sm_mellin_riesz_identity hσ₀pos hXpos a habs]
  have hm_eq : mellinInv σ₀ (fun s : ℂ => LSeries a s / s ^ 3) (1 / X) =
      mellinInv σ₀ (fun s : ℂ => F s / s ^ 3) (1 / X) := by
    simp only [mellinInv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [heq t]
  rw [hm_eq]
  have hmeas : AEStronglyMeasurable (fun t : ℝ => F ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) volume := by
    have hfun : (fun t : ℝ => F ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => LSeries a ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := funext heq
    rw [hfun]
    exact (ct_LSeries_continuous_vertical habs).aestronglyMeasurable
  exact ct_mellinInv_contour_shift hX hσ₁ hσ hσ₀ hT hBF0 hB00 hdiff hBF hB0 hmeas

/-- **Simple-Pole Cauchy Contour Shift for `sm_logRieszSum`**:
If `F s - 1 / (s - 1)` is holomorphic and bounded by `B_F` on `[σ₁, σ₀] × [-T, T]` and
bounded by `B_0` on the tails `Re s = σ₀, |Im s| ≥ T`, then
`‖sm_logRieszSum a X - (X - 1 - log X - (log X)^2 / 2)‖ ≤ 4 * B_F * X^σ₁ + 4 * (B_F + B_0) * X^σ₀ / T^2`. -/
theorem ct_riesz_contour_shift_pole {a : ℕ → ℂ} {F : ℂ → ℂ} {X σ₁ σ₀ T B_F B_0 : ℝ}
    (hX : 2 ≤ X) (hσ₁ : 3 / 4 ≤ σ₁) (hσ₀_gt : 1 < σ₀) (hσ₀ : σ₀ ≤ 2) (hT : 2 ≤ T)
    (hσ : σ₁ ≤ σ₀) (hBF0 : 0 ≤ B_F) (hB00 : 0 ≤ B_0)
    (habs : LSeriesSummable a (σ₀ : ℂ))
    (heq : ∀ t : ℝ, F ((σ₀ : ℂ) + (t : ℂ) * Complex.I) =
      LSeries a ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
    (hdiff : DifferentiableOn ℂ (fun s : ℂ => F s - 1 / (s - 1))
      {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₀ ∧ |s.im| ≤ T})
    (hBF : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₀ → |s.im| ≤ T → ‖F s - 1 / (s - 1)‖ ≤ B_F)
    (hB0 : ∀ t : ℝ, T ≤ |t| →
      ‖F ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤ B_0) :
    ‖sm_logRieszSum a X - ((X - 1 - Real.log X - (Real.log X) ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      4 * B_F * X ^ σ₁ + 4 * (B_F + B_0) * X ^ σ₀ / T ^ 2 := by
  have hσ₀pos : 0 < σ₀ := by linarith
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  let G : ℂ → ℂ := fun s => F s - 1 / (s - 1)
  have hline₀ : Continuous (fun t : ℝ => (σ₀ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hmain_id : sm_logRieszSum a X - ((X - 1 - Real.log X - (Real.log X) ^ 2 / 2 : ℝ) : ℂ) =
      mellinInv σ₀ (fun s : ℂ => G s / s ^ 3) (1 / X) := by
    rw [← sm_mellin_riesz_identity hσ₀pos hXpos a habs,
      ← sm_logRieszPoleKernel_inv hX1,
      ← sm_logRieszPoleKernel_mellinInv hσ₀_gt (one_div_pos.mpr hXpos)]
    simp only [mellinInv, smul_eq_mul, Complex.real_smul]
    rw [← mul_sub]
    congr 1
    -- Both vertical integrals are integrable
    have hL_int : Integrable (fun t : ℝ =>
        ((1 / X : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * Complex.I)) *
          (LSeries a ((σ₀ : ℂ) + (t : ℂ) * Complex.I) / ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) := by
      let C_L : ℝ := ∑' n : ℕ, ‖LSeries.term a (σ₀ : ℂ) n‖
      have hbase : Integrable (fun t : ℝ => (1 : ℂ) / ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3) :=
        sm_cube_inv_verticalIntegrable hσ₀pos
      have hdom : Integrable (fun t : ℝ =>
          (X ^ σ₀ * C_L) * ‖(1 : ℂ) / ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖) :=
        hbase.norm.const_mul (X ^ σ₀ * C_L)
      refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
      · have hcont : Continuous (fun t : ℝ =>
            ((1 / X : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * Complex.I)) *
              (LSeries a ((σ₀ : ℂ) + (t : ℂ) * Complex.I) / ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) := by
          simp_rw [ct_cpow_inv_neg hXpos]
          have h1 : Continuous (fun t : ℝ => (X : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) :=
            (ct_differentiable_const_cpow_ofReal_pos hXpos).continuous.comp hline₀
          have h2 : Continuous (fun t : ℝ => LSeries a ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) :=
            ct_LSeries_continuous_vertical habs
          have h3 : Continuous (fun t : ℝ => ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3) := hline₀.pow 3
          exact h1.mul (h2.div h3 (fun t => pow_ne_zero 3 (fun h0 => by
            have := congrArg Complex.re h0; simp at this; linarith)))
        exact hcont.aestronglyMeasurable
      · rw [ct_cpow_inv_neg hXpos, norm_mul, norm_div, ct_norm_cpow_ofReal_pos hXpos,
          show ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ by simp, norm_div, norm_one]
        have hLb : ‖LSeries a ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_L := by
          unfold LSeries
          have heq_n : ∀ n : ℕ, ‖LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * Complex.I) n‖ =
              ‖LSeries.term a (σ₀ : ℂ) n‖ := fun n => by
            rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
          have hsum_t : Summable (fun n => ‖LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * Complex.I) n‖) := by
            simpa only [heq_n] using habs.norm
          calc ‖∑' n, LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * Complex.I) n‖
              ≤ ∑' n, ‖LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * Complex.I) n‖ :=
                norm_tsum_le_tsum_norm hsum_t
            _ = C_L := tsum_congr heq_n
        have h1 : X ^ σ₀ * (‖LSeries a ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ /
              ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖) ≤
            X ^ σ₀ * (C_L / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLb (norm_nonneg _))
            (Real.rpow_nonneg hXpos.le _)
        linarith [show X ^ σ₀ * (C_L / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖) =
          (X ^ σ₀ * C_L) * (1 / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖) by ring]
    have hP_int : Integrable (fun t : ℝ =>
        ((1 / X : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * Complex.I)) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I - 1) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3))) := by
      have hbase : Integrable (fun t : ℝ =>
          (1 : ℂ) / (((σ₀ : ℂ) + (t : ℂ) * Complex.I - 1) *
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) :=
        sm_logRieszPole_verticalIntegrable hσ₀_gt
      have hdom : Integrable (fun t : ℝ =>
          X ^ σ₀ * ‖(1 : ℂ) / (((σ₀ : ℂ) + (t : ℂ) * Complex.I - 1) *
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3)‖) :=
        hbase.norm.const_mul (X ^ σ₀)
      refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
      · have hcont : Continuous (fun t : ℝ =>
            ((1 / X : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * Complex.I)) *
              (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I - 1) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3))) := by
          simp_rw [ct_cpow_inv_neg hXpos]
          have h1 : Continuous (fun t : ℝ => (X : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) :=
            (ct_differentiable_const_cpow_ofReal_pos hXpos).continuous.comp hline₀
          have hden : Continuous (fun t : ℝ =>
              (((σ₀ : ℂ) + (t : ℂ) * Complex.I - 1) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) :=
            (hline₀.sub continuous_const).mul (hline₀.pow 3)
          have hne : ∀ t : ℝ, (((σ₀ : ℂ) + (t : ℂ) * Complex.I - 1) *
              ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3) ≠ 0 := fun t =>
            mul_ne_zero
              (fun h0 => by have := congrArg Complex.re h0; simp at this; linarith)
              (pow_ne_zero 3 fun h0 => by have := congrArg Complex.re h0; simp at this; linarith)
          have hquot : Continuous (fun t : ℝ =>
              (1 : ℂ) / (((σ₀ : ℂ) + (t : ℂ) * Complex.I - 1) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) :=
            (continuous_const (y := (1 : ℂ))).div hden hne
          exact h1.mul hquot
        exact hcont.aestronglyMeasurable
      · rw [ct_cpow_inv_neg hXpos, norm_mul, ct_norm_cpow_ofReal_pos hXpos,
          show ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ by simp]
    rw [← integral_sub hL_int hP_int]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [G]
    rw [heq t, sub_div, div_div, mul_sub]
  rw [hmain_id]
  have hmeas : AEStronglyMeasurable (fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) volume := by
    have hfun : (fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => LSeries a ((σ₀ : ℂ) + (t : ℂ) * Complex.I) -
          1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1) := by
      ext t; dsimp [G]; rw [heq t]
    rw [hfun]
    have hcont : Continuous (fun t : ℝ => LSeries a ((σ₀ : ℂ) + (t : ℂ) * Complex.I) -
        1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)) := by
      have hne : ∀ t : ℝ, ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0 := fun t h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hquot : Continuous (fun t : ℝ => (1 : ℂ) / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)) :=
        (continuous_const (y := (1 : ℂ))).div (hline₀.sub continuous_const) hne
      exact (ct_LSeries_continuous_vertical habs).sub hquot
    exact hcont.aestronglyMeasurable
  exact ct_mellinInv_contour_shift hX hσ₁ hσ hσ₀ hT hBF0 hB00 hdiff hBF hB0 hmeas

/-! ### Section 3: Exact 2nd-Order Multiplicative Finite-Difference Unsmoothing -/

/-- Forward 2nd-order multiplicative finite difference `f(X e^(2h)) - 2 f(X e^h) + f(X)`. -/
noncomputable def ct_diff2 (f : ℝ → ℂ) (X h : ℝ) : ℂ :=
  f (X * Real.exp (2 * h)) - 2 * f (X * Real.exp h) + f X

/-- Real `k = 2` logarithmic Riesz kernel `(log t)^2 / 2` for `t ≥ 1` and `0` otherwise. -/
noncomputable def ct_K2 (t : ℝ) : ℝ :=
  if 1 ≤ t then (Real.log t) ^ 2 / 2 else 0

/-- 2nd-order multiplicative finite difference of `ct_K2` evaluated at `X / n`. -/
noncomputable def ct_diff2_K2 (X h : ℝ) (n : ℕ) : ℝ :=
  ct_K2 (X * Real.exp (2 * h) / (n : ℝ)) - 2 * ct_K2 (X * Real.exp h / (n : ℝ)) +
    ct_K2 (X / (n : ℝ))

lemma ct_Ioc_zero_eq_Icc_one (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
  ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega

lemma ct_sum_Ioc_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ n ∈ Finset.Ioc a b, f n) + (∑ n ∈ Finset.Ioc b c, f n) =
      ∑ n ∈ Finset.Ioc a c, f n := by
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega
  have hunion : Finset.Ioc a b ∪ Finset.Ioc b c = Finset.Ioc a c := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

lemma ct_sm_logRieszSum_eq_Icc (a : ℕ → ℂ) {Y : ℝ} (hY : 0 < Y) {N : ℕ} (hN : ⌊Y⌋₊ ≤ N) :
    sm_logRieszSum a Y = ∑ n ∈ Finset.Icc 1 N, a n * ((ct_K2 (Y / (n : ℝ)) : ℝ) : ℂ) := by
  unfold sm_logRieszSum
  rw [ct_Ioc_zero_eq_Icc_one]
  symm
  calc ∑ n ∈ Finset.Icc 1 N, a n * ((ct_K2 (Y / (n : ℝ)) : ℝ) : ℂ)
      = ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * ((ct_K2 (Y / (n : ℝ)) : ℝ) : ℂ) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) (fun n hn hnnot => ?_)
        simp only [Finset.mem_Icc] at hn hnnot
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hgt : Y < (n : ℝ) := by
          have h1 : ⌊Y⌋₊ < n := by omega
          exact (Nat.lt_floor_add_one Y).trans_le (by exact_mod_cast h1)
        have hlt1 : ¬ (1 ≤ Y / (n : ℝ)) := by
          rw [le_div_iff₀ hn_pos, one_mul]; linarith
        simp [ct_K2, hlt1]
    _ = ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * (((Real.log (Y / (n : ℝ))) ^ 2 / 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        simp only [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle : (n : ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp hn.2
        have hge1 : 1 ≤ Y / (n : ℝ) := by rw [le_div_iff₀ hn_pos, one_mul]; exact hle
        simp [ct_K2, hge1]

lemma ct_diff2_sm_logRieszSum_eq (a : ℕ → ℂ) {X h : ℝ} (hX : 0 < X) (hh : 0 < h) :
    ct_diff2 (sm_logRieszSum a) X h =
      ∑ n ∈ Finset.Icc 1 ⌊X * Real.exp (2 * h)⌋₊,
        a n * ((ct_diff2_K2 X h n : ℝ) : ℂ) := by
  have he1 : 1 ≤ Real.exp h := Real.one_le_exp hh.le
  have he2 : Real.exp h ≤ Real.exp (2 * h) := Real.exp_le_exp.mpr (by linarith)
  have hX1 : X ≤ X * Real.exp (2 * h) := le_mul_of_one_le_right hX.le (le_trans he1 he2)
  have hX2 : X * Real.exp h ≤ X * Real.exp (2 * h) := mul_le_mul_of_nonneg_left he2 hX.le
  have hN1 : ⌊X⌋₊ ≤ ⌊X * Real.exp (2 * h)⌋₊ := Nat.floor_mono hX1
  have hN2 : ⌊X * Real.exp h⌋₊ ≤ ⌊X * Real.exp (2 * h)⌋₊ := Nat.floor_mono hX2
  unfold ct_diff2
  rw [ct_sm_logRieszSum_eq_Icc a (mul_pos hX (Real.exp_pos _)) le_rfl,
    ct_sm_logRieszSum_eq_Icc a (mul_pos hX (Real.exp_pos _)) hN2,
    ct_sm_logRieszSum_eq_Icc a hX hN1,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  unfold ct_diff2_K2
  push_cast
  ring

lemma ct_diff2_K2_eq_sq {X h : ℝ} (hX : 0 < X) (hh : 0 < h) {n : ℕ}
    (hn1 : 1 ≤ n) (hnX : (n : ℝ) ≤ X) :
    ct_diff2_K2 X h n = h ^ 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have he1 : 1 ≤ Real.exp h := Real.one_le_exp hh.le
  have he2 : 1 ≤ Real.exp (2 * h) := Real.one_le_exp (by linarith)
  have h0 : 1 ≤ X / (n : ℝ) := (one_le_div hn0).mpr hnX
  have h1 : 1 ≤ X * Real.exp h / (n : ℝ) :=
    (one_le_div hn0).mpr (hnX.trans (le_mul_of_one_le_right hX.le he1))
  have h2 : 1 ≤ X * Real.exp (2 * h) / (n : ℝ) :=
    (one_le_div hn0).mpr (hnX.trans (le_mul_of_one_le_right hX.le he2))
  unfold ct_diff2_K2 ct_K2
  rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h0]
  have hl1 : Real.log (X * Real.exp h / (n : ℝ)) = Real.log (X / (n : ℝ)) + h := by
    rw [mul_div_right_comm, Real.log_mul (div_pos hX hn0).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hl2 : Real.log (X * Real.exp (2 * h) / (n : ℝ)) = Real.log (X / (n : ℝ)) + 2 * h := by
    rw [mul_div_right_comm, Real.log_mul (div_pos hX hn0).ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hl1, hl2]
  ring

lemma ct_diff2_K2_bounds {X h : ℝ} (hX : 0 < X) (hh : 0 < h) {n : ℕ} (hn1 : 1 ≤ n) :
    0 ≤ ct_diff2_K2 X h n ∧ ct_diff2_K2 X h n ≤ h ^ 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl1 : Real.log (X * Real.exp h / (n : ℝ)) = Real.log (X / (n : ℝ)) + h := by
    rw [mul_div_right_comm, Real.log_mul (div_pos hX hn0).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hl2 : Real.log (X * Real.exp (2 * h) / (n : ℝ)) = Real.log (X / (n : ℝ)) + 2 * h := by
    rw [mul_div_right_comm, Real.log_mul (div_pos hX hn0).ne' (Real.exp_pos _).ne', Real.log_exp]
  set u : ℝ := Real.log (X / (n : ℝ))
  by_cases h0 : 1 ≤ X / (n : ℝ)
  · rw [ct_diff2_K2_eq_sq hX hh hn1 ((one_le_div hn0).mp h0)]
    exact ⟨sq_nonneg h, le_rfl⟩
  · have hu_neg : u < 0 := Real.log_neg (div_pos hX hn0) (lt_of_not_ge h0)
    by_cases h1 : 1 ≤ X * Real.exp h / (n : ℝ)
    · have h2 : 1 ≤ X * Real.exp (2 * h) / (n : ℝ) :=
        h1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hX.le) hn0.le)
      have huh : 0 ≤ u + h := by
        rw [← hl1]; exact Real.log_nonneg h1
      unfold ct_diff2_K2 ct_K2
      rw [ite_eq_left h2, ite_eq_left h1, ite_eq_right h0, hl1, hl2]
      have heq : (u + 2 * h) ^ 2 / 2 - 2 * ((u + h) ^ 2 / 2) + 0 = h ^ 2 - u ^ 2 / 2 := by ring
      rw [heq]
      have hu2 : u ^ 2 ≤ h ^ 2 := by nlinarith
      constructor <;> nlinarith
    · have huh_neg : u + h < 0 := by
        rw [← hl1]; exact Real.log_neg (div_pos (mul_pos hX (Real.exp_pos _)) hn0) (lt_of_not_ge h1)
      by_cases h2 : 1 ≤ X * Real.exp (2 * h) / (n : ℝ)
      · have hu2h : 0 ≤ u + 2 * h := by
          rw [← hl2]; exact Real.log_nonneg h2
        unfold ct_diff2_K2 ct_K2
        rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right h0, hl2]
        have heq : (u + 2 * h) ^ 2 / 2 - 2 * 0 + 0 = (u + 2 * h) ^ 2 / 2 := by ring
        rw [heq]
        constructor
        · positivity
        · have hle : u + 2 * h ≤ h := by linarith
          have hsq : (u + 2 * h) ^ 2 ≤ h ^ 2 := by nlinarith
          nlinarith
      · unfold ct_diff2_K2 ct_K2
        rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h0]
        exact ⟨by norm_num, by norm_num; exact sq_nonneg h⟩

/-- Exact 2nd-order finite difference of the pole main term `Y - 1 - log Y - (log Y)^2 / 2`:
equals `Y * (exp h - 1)^2 - h^2`! -/
lemma ct_diff2_pole_main {Y h : ℝ} (hY : 0 < Y) :
    let P : ℝ → ℝ := fun t => t - 1 - Real.log t - (Real.log t) ^ 2 / 2
    P (Y * Real.exp (2 * h)) - 2 * P (Y * Real.exp h) + P Y =
      Y * (Real.exp h - 1) ^ 2 - h ^ 2 := by
  intro P
  dsimp [P]
  rw [Real.log_mul hY.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hY.ne' (Real.exp_pos _).ne', Real.log_exp,
    show Real.exp (2 * h) = (Real.exp h) ^ 2 by rw [two_mul, Real.exp_add, sq]]
  ring

/-- **2nd-Order Unsmoothing for Nonnegative Real Coefficients**:
If `b n ≥ 0` and `sm_logRieszSum (b : ℂ) Y` approximates `Y - 1 - log Y - (log Y)^2 / 2`
within `E` at `Y ∈ {X * e^(-2h), X * e^(-h), X, X * e^h, X * e^(2h)}`, then
`|(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n) - X| ≤ 3 * h * X + 4 * E / h ^ 2 + 1`. -/
theorem ct_unsmooth_nonneg {b : ℕ → ℝ} (hb : ∀ n : ℕ, 0 ≤ b n)
    {X h E : ℝ} (hX : 4 ≤ X) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4) (_hE : 0 ≤ E)
    (happrox : ∀ k : ℤ, -2 ≤ k → k ≤ 2 →
      let Y : ℝ := X * Real.exp ((k : ℝ) * h)
      ‖sm_logRieszSum (fun n => (b n : ℂ)) Y -
        ((Y - 1 - Real.log Y - (Real.log Y) ^ 2 / 2 : ℝ) : ℂ)‖ ≤ E) :
    |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n) - X| ≤ 3 * h * X + 4 * E / h ^ 2 + 1 := by
  have hXpos : 0 < X := by linarith
  let P : ℝ → ℝ := fun t => t - 1 - Real.log t - (Real.log t) ^ 2 / 2
  let R : ℝ → ℂ := fun t => sm_logRieszSum (fun n => (b n : ℂ)) t
  -- Helper: |Re(ct_diff2 R (X * e^(j*h)) h) - (X * e^(j*h) * (e^h - 1)^2 - h^2)| ≤ 4 * E
  have hdiff_approx : ∀ j : ℤ, -2 ≤ j → j ≤ 0 →
      |(ct_diff2 R (X * Real.exp ((j : ℝ) * h)) h).re -
        (X * Real.exp ((j : ℝ) * h) * (Real.exp h - 1) ^ 2 - h ^ 2)| ≤ 4 * E := by
    intro j hj1 hj2
    set Y : ℝ := X * Real.exp ((j : ℝ) * h)
    have hYpos : 0 < Y := mul_pos hXpos (Real.exp_pos _)
    have hY0 : Y = X * Real.exp (((j : ℤ) : ℝ) * h) := rfl
    have hY1 : Y * Real.exp h = X * Real.exp ((((j + 1 : ℤ) : ℝ)) * h) := by
      dsimp [Y]; rw [mul_assoc, ← Real.exp_add]; push_cast; congr 2; ring
    have hY2 : Y * Real.exp (2 * h) = X * Real.exp ((((j + 2 : ℤ) : ℝ)) * h) := by
      dsimp [Y]; rw [mul_assoc, ← Real.exp_add]; push_cast; congr 2; ring
    have ha0 := happrox j (by omega) (by omega)
    have ha1 := happrox (j + 1) (by omega) (by omega)
    have ha2 := happrox (j + 2) (by omega) (by omega)
    dsimp only at ha0 ha1 ha2
    rw [← hY0] at ha0; rw [← hY1] at ha1; rw [← hY2] at ha2
    have hre_eq : (ct_diff2 R Y h).re - (Y * (Real.exp h - 1) ^ 2 - h ^ 2) =
        ((R (Y * Real.exp (2 * h)) - (P (Y * Real.exp (2 * h)) : ℂ)) -
          2 * (R (Y * Real.exp h) - (P (Y * Real.exp h) : ℂ)) +
          (R Y - (P Y : ℂ))).re := by
      rw [← ct_diff2_pole_main hYpos]
      unfold ct_diff2
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hre_eq]
    calc |((R (Y * Real.exp (2 * h)) - (P (Y * Real.exp (2 * h)) : ℂ)) -
            2 * (R (Y * Real.exp h) - (P (Y * Real.exp h) : ℂ)) +
            (R Y - (P Y : ℂ))).re|
        ≤ ‖(R (Y * Real.exp (2 * h)) - (P (Y * Real.exp (2 * h)) : ℂ)) -
            2 * (R (Y * Real.exp h) - (P (Y * Real.exp h) : ℂ)) +
            (R Y - (P Y : ℂ))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(R (Y * Real.exp (2 * h)) - (P (Y * Real.exp (2 * h)) : ℂ)) -
            2 * (R (Y * Real.exp h) - (P (Y * Real.exp h) : ℂ))‖ +
            ‖R Y - (P Y : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖R (Y * Real.exp (2 * h)) - (P (Y * Real.exp (2 * h)) : ℂ)‖ +
            ‖2 * (R (Y * Real.exp h) - (P (Y * Real.exp h) : ℂ))‖) +
            ‖R Y - (P Y : ℂ)‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖R (Y * Real.exp (2 * h)) - (P (Y * Real.exp (2 * h)) : ℂ)‖ +
            2 * ‖R (Y * Real.exp h) - (P (Y * Real.exp h) : ℂ)‖ +
            ‖R Y - (P Y : ℂ)‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ E + 2 * E + E := by linarith
      _ = 4 * E := by ring
  -- Upper bound from forward difference at j = 0 (Y = X)
  have hupper : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n) - X ≤ 3 * h * X + 4 * E / h ^ 2 + 1 := by
    have h0 := hdiff_approx 0 (by omega) (by omega)
    simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one] at h0
    have hsum_le : h ^ 2 * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n) ≤ (ct_diff2 R X h).re := by
      rw [ct_diff2_sm_logRieszSum_eq (fun n => (b n : ℂ)) hXpos hh0]
      have hre_sum : (∑ n ∈ Finset.Icc 1 ⌊X * Real.exp (2 * h)⌋₊,
            (b n : ℂ) * ((ct_diff2_K2 X h n : ℝ) : ℂ)).re =
          ∑ n ∈ Finset.Icc 1 ⌊X * Real.exp (2 * h)⌋₊, b n * ct_diff2_K2 X h n := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre_sum, Finset.mul_sum]
      have hsub : Finset.Icc 1 ⌊X⌋₊ ⊆ Finset.Icc 1 ⌊X * Real.exp (2 * h)⌋₊ :=
        Finset.Icc_subset_Icc_right (Nat.floor_mono (le_mul_of_one_le_right hXpos.le
          (Real.one_le_exp (by linarith))))
      calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, h ^ 2 * b n
          = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n * ct_diff2_K2 X h n := by
            refine Finset.sum_congr rfl (fun n hn => ?_)
            simp only [Finset.mem_Icc] at hn
            rw [ct_diff2_K2_eq_sq hXpos hh0 hn.1 ((Nat.le_floor_iff hXpos.le).mp hn.2), mul_comm]
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X * Real.exp (2 * h)⌋₊, b n * ct_diff2_K2 X h n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => by
              simp only [Finset.mem_Icc] at hn
              exact mul_nonneg (hb n) (ct_diff2_K2_bounds hXpos hh0 hn.1).1)
    have hre_ub : (ct_diff2 R X h).re ≤ X * (Real.exp h - 1) ^ 2 - h ^ 2 + 4 * E := by
      linarith [(abs_le.mp h0).2]
    have hexp_ub : Real.exp h - 1 ≤ h + h ^ 2 := ct_exp_sub_one_le hh0.le (by linarith)
    have hexp_sq : (Real.exp h - 1) ^ 2 ≤ (1 + 3 * h) * h ^ 2 := by
      have hnn : 0 ≤ Real.exp h - 1 := sub_nonneg.mpr (Real.one_le_exp hh0.le)
      have h1 : (Real.exp h - 1) ^ 2 ≤ (h + h ^ 2) ^ 2 := pow_le_pow_left₀ hnn hexp_ub 2
      have h2 : (h + h ^ 2) ^ 2 = (1 + 2 * h + h ^ 2) * h ^ 2 := by ring
      have h3 : 1 + 2 * h + h ^ 2 ≤ 1 + 3 * h := by nlinarith
      nlinarith [sq_nonneg h]
    have hcomb : h ^ 2 * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n) ≤
        h ^ 2 * (X + 3 * h * X + 4 * E / h ^ 2) := by
      have hh2 : (0 : ℝ) < h ^ 2 := sq_pos_of_pos hh0
      have hX_mul : X * (Real.exp h - 1) ^ 2 ≤ X * ((1 + 3 * h) * h ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_sq hXpos.le
      have hcancel : h ^ 2 * (4 * E / h ^ 2) = 4 * E := by field_simp
      nlinarith
    have hdiv := le_of_mul_le_mul_left hcomb (sq_pos_of_pos hh0)
    linarith
  -- Lower bound from forward difference at j = -2 (Y = X * e^(-2h), so Y * e^(2h) = X)
  have hlower : -(3 * h * X + 4 * E / h ^ 2 + 1) ≤ (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n) - X := by
    have hm2 := hdiff_approx (-2) (by omega) (by omega)
    push_cast at hm2
    set Y : ℝ := X * Real.exp ((-2 : ℝ) * h)
    have hYpos : 0 < Y := mul_pos hXpos (Real.exp_pos _)
    have hY2 : Y * Real.exp (2 * h) = X := by
      dsimp [Y]; rw [mul_assoc, ← Real.exp_add]; simp
    have hsum_ge : (ct_diff2 R Y h).re ≤ h ^ 2 * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n) := by
      rw [ct_diff2_sm_logRieszSum_eq (fun n => (b n : ℂ)) hYpos hh0, hY2]
      have hre_sum : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
            (b n : ℂ) * ((ct_diff2_K2 Y h n : ℝ) : ℂ)).re =
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n * ct_diff2_K2 Y h n := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun n hn => ?_)
      simp only [Finset.mem_Icc] at hn
      rw [mul_comm (h ^ 2) (b n)]
      exact mul_le_mul_of_nonneg_left (ct_diff2_K2_bounds hYpos hh0 hn.1).2 (hb n)
    have hre_lb : Y * (Real.exp h - 1) ^ 2 - h ^ 2 - 4 * E ≤ (ct_diff2 R Y h).re := by
      have h1 := (abs_le.mp hm2).1
      linarith
    have hexp_lb : h ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
    have hexp_sq : h ^ 2 ≤ (Real.exp h - 1) ^ 2 := pow_le_pow_left₀ hh0.le hexp_lb 2
    have he_neg : 1 - 2 * h ≤ Real.exp ((-2 : ℝ) * h) := by
      linarith [Real.add_one_le_exp ((-2 : ℝ) * h)]
    have hY_lb : X * (1 - 2 * h) ≤ Y := mul_le_mul_of_nonneg_left he_neg hXpos.le
    have hcomb : h ^ 2 * (X - 2 * h * X - 1 - 4 * E / h ^ 2) ≤
        h ^ 2 * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n) := by
      have hh2 : (0 : ℝ) < h ^ 2 := sq_pos_of_pos hh0
      have h1 : Y * h ^ 2 ≤ Y * (Real.exp h - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hexp_sq hYpos.le
      have h2 : X * (1 - 2 * h) * h ^ 2 ≤ Y * h ^ 2 :=
        mul_le_mul_of_nonneg_right hY_lb hh2.le
      have hcancel : h ^ 2 * (4 * E / h ^ 2) = 4 * E := by field_simp
      nlinarith
    have hdiv := le_of_mul_le_mul_left hcomb (sq_pos_of_pos hh0)
    linarith [mul_pos hh0 hXpos]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Short-interval bound for a nonnegative sequence with asymptotic main term `Y`. -/
lemma ct_unsmooth_short_nonneg {b : ℕ → ℝ} {X h E_b : ℝ}
    (hX : 4 ≤ X) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (hX_est : |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n) - X| ≤ E_b)
    (hXh_est : |(∑ n ∈ Finset.Icc 1 ⌊X * Real.exp (2 * h)⌋₊, b n) - X * Real.exp (2 * h)| ≤ E_b) :
    ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X * Real.exp (2 * h)⌋₊, b n ≤ 4 * h * X + 2 * E_b := by
  have hXpos : 0 < X := by linarith
  have hNle : ⌊X⌋₊ ≤ ⌊X * Real.exp (2 * h)⌋₊ :=
    Nat.floor_mono (le_mul_of_one_le_right hXpos.le (Real.one_le_exp (by linarith)))
  have hsplit : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n) +
      (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X * Real.exp (2 * h)⌋₊, b n) =
      ∑ n ∈ Finset.Icc 1 ⌊X * Real.exp (2 * h)⌋₊, b n := by
    rw [← ct_Ioc_zero_eq_Icc_one, ← ct_Ioc_zero_eq_Icc_one]
    exact ct_sum_Ioc_add b (Nat.zero_le _) hNle
  have hexp : Real.exp (2 * h) - 1 ≤ 4 * h := by
    have hb := ct_exp_sub_one_le (by linarith : 0 ≤ 2 * h) (by linarith : 2 * h ≤ 1)
    nlinarith
  have hdiff : X * Real.exp (2 * h) - X ≤ 4 * h * X := by
    have : X * Real.exp (2 * h) - X = X * (Real.exp (2 * h) - 1) := by ring
    rw [this]; nlinarith
  linarith [(abs_le.mp hX_est).1, (abs_le.mp hXh_est).2]

/-- **2nd-Order Unsmoothing for Complex Coefficients Dominated by `b`**:
If `‖a n‖ ≤ b n`, `‖sm_logRieszSum a Y‖ ≤ E_a` at `Y ∈ {X, X e^h, X e^(2h)}`, and
`|(∑_{1 ≤ n ≤ Y} b n) - Y| ≤ E_b` at `Y ∈ {X, X e^(2h)}`, then
`‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n‖ ≤ 4 * E_a / h ^ 2 + 6 * h * X + 2 * E_b`. -/
theorem ct_unsmooth_complex {a : ℕ → ℂ} {b : ℕ → ℝ} (hab : ∀ n : ℕ, ‖a n‖ ≤ b n)
    {X h E_a E_b : ℝ} (hX : 4 ≤ X) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (_hEa0 : 0 ≤ E_a) (_hEb0 : 0 ≤ E_b)
    (ha_est : ∀ k : ℕ, k ≤ 2 → ‖sm_logRieszSum a (X * Real.exp ((k : ℝ) * h))‖ ≤ E_a)
    (hb_X : |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n) - X| ≤ E_b)
    (hb_Xh : |(∑ n ∈ Finset.Icc 1 ⌊X * Real.exp (2 * h)⌋₊, b n) - X * Real.exp (2 * h)| ≤ E_b) :
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n‖ ≤ 4 * E_a / h ^ 2 + 6 * h * X + 2 * E_b := by
  have hXpos : 0 < X := by linarith
  have hh2 : (0 : ℝ) < h ^ 2 := sq_pos_of_pos hh0
  have hNle : ⌊X⌋₊ ≤ ⌊X * Real.exp (2 * h)⌋₊ :=
    Nat.floor_mono (le_mul_of_one_le_right hXpos.le (Real.one_le_exp (by linarith)))
  -- Bound ‖ct_diff2 (sm_logRieszSum a) X h‖ ≤ 4 * E_a
  have hdiff_le : ‖ct_diff2 (sm_logRieszSum a) X h‖ ≤ 4 * E_a := by
    have h0 := ha_est 0 (by omega)
    have h1 := ha_est 1 (by omega)
    have h2 := ha_est 2 (by omega)
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, Nat.cast_one, one_mul,
      Nat.cast_ofNat] at h0 h1 h2
    unfold ct_diff2
    calc ‖sm_logRieszSum a (X * Real.exp (2 * h)) - 2 * sm_logRieszSum a (X * Real.exp h) +
            sm_logRieszSum a X‖
        ≤ ‖sm_logRieszSum a (X * Real.exp (2 * h)) - 2 * sm_logRieszSum a (X * Real.exp h)‖ +
            ‖sm_logRieszSum a X‖ := norm_add_le _ _
      _ ≤ (‖sm_logRieszSum a (X * Real.exp (2 * h))‖ +
            ‖2 * sm_logRieszSum a (X * Real.exp h)‖) +
            ‖sm_logRieszSum a X‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖sm_logRieszSum a (X * Real.exp (2 * h))‖ +
            2 * ‖sm_logRieszSum a (X * Real.exp h)‖ +
            ‖sm_logRieszSum a X‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ 4 * E_a := by linarith
  -- Split ct_diff2 into [1, ⌊X⌋₊] (exact weight h^2) and (⌊X⌋₊, ⌊X e^(2h)⌋₊] (weight ∈ [0, h^2])
  have hsplit : ct_diff2 (sm_logRieszSum a) X h =
      ((h ^ 2 : ℝ) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) +
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X * Real.exp (2 * h)⌋₊, a n * ((ct_diff2_K2 X h n : ℝ) : ℂ) := by
    rw [ct_diff2_sm_logRieszSum_eq a hXpos hh0, ← ct_Ioc_zero_eq_Icc_one,
      ← ct_sum_Ioc_add (fun n => a n * ((ct_diff2_K2 X h n : ℝ) : ℂ)) (Nat.zero_le _) hNle,
      ct_Ioc_zero_eq_Icc_one]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [Finset.mem_Icc] at hn
    rw [ct_diff2_K2_eq_sq hXpos hh0 hn.1 ((Nat.le_floor_iff hXpos.le).mp hn.2), mul_comm]
  have hshort_le : ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X * Real.exp (2 * h)⌋₊,
        a n * ((ct_diff2_K2 X h n : ℝ) : ℂ)‖ ≤
      h ^ 2 * (4 * h * X + 2 * E_b) := by
    calc ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X * Real.exp (2 * h)⌋₊, a n * ((ct_diff2_K2 X h n : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X * Real.exp (2 * h)⌋₊,
            ‖a n * ((ct_diff2_K2 X h n : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X * Real.exp (2 * h)⌋₊, h ^ 2 * b n := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          simp only [Finset.mem_Ioc] at hn
          have hn1 : 1 ≤ n := by
            have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
            omega
          have hkb := ct_diff2_K2_bounds hXpos hh0 hn1
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hkb.1, mul_comm (h ^ 2) (b n)]
          exact mul_le_mul (hab n) hkb.2 hkb.1 ((norm_nonneg _).trans (hab n))
      _ = h ^ 2 * ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X * Real.exp (2 * h)⌋₊, b n := by rw [Finset.mul_sum]
      _ ≤ h ^ 2 * (4 * h * X + 2 * E_b) :=
          mul_le_mul_of_nonneg_left (ct_unsmooth_short_nonneg hX hh0 hh1 hb_X hb_Xh) hh2.le
  have hmain_le : h ^ 2 * ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n‖ ≤
      4 * E_a + h ^ 2 * (4 * h * X + 2 * E_b) := by
    have heq : ((h ^ 2 : ℝ) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) =
        ct_diff2 (sm_logRieszSum a) X h -
        ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X * Real.exp (2 * h)⌋₊, a n * ((ct_diff2_K2 X h n : ℝ) : ℂ) := by
      linear_combination -hsplit
    have hn := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh2.le] at hn
    rw [hn]
    exact (norm_sub_le _ _).trans (by linarith)
  have hcomb : h ^ 2 * ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n‖ ≤
      h ^ 2 * (4 * E_a / h ^ 2 + 6 * h * X + 2 * E_b) := by
    have hcancel : h ^ 2 * (4 * E_a / h ^ 2) = 4 * E_a := by field_simp
    have hpos : 0 ≤ h ^ 2 * (2 * h * X) := by positivity
    nlinarith
  exact le_of_mul_le_mul_left hcomb hh2

/-! ### Section 4: Asymptotic Balancing Helpers -/

/-- Super-logarithmic decay of `exp(-c * sqrt(log X))` against any power `(log X)^(-N)`. -/
theorem ct_exp_neg_sqrt_log_le (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X →
      Real.exp (-c * Real.sqrt (Real.log X)) ≤ C / (Real.log X) ^ N := by
  refine ⟨((2 * N).factorial : ℝ) / c ^ (2 * N), by positivity, fun X hX => ?_⟩
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  set u : ℝ := c * Real.sqrt (Real.log X)
  have hu : 0 < u := by positivity
  have hpow := Real.pow_div_factorial_le_exp u hu.le (2 * N)
  have hu_pow : u ^ (2 * N) = c ^ (2 * N) * (Real.log X) ^ N := by
    dsimp [u]
    rw [mul_pow, pow_mul (Real.sqrt (Real.log X)) 2 N, Real.sq_sqrt hlog.le]
  rw [hu_pow] at hpow
  rw [show -c * Real.sqrt (Real.log X) = -u by dsimp [u]; ring, Real.exp_neg]
  rw [le_div_iff₀ (pow_pos hlog N), le_div_iff₀ (pow_pos hc (2 * N))]
  have h1 := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Real.exp_pos u).le)
  have h2 : (Real.exp u)⁻¹ * Real.exp u = 1 := inv_mul_cancel₀ (Real.exp_pos u).ne'
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (2 * N).factorial)
  have h4 : (Real.exp u)⁻¹ * (c ^ (2 * N) * (Real.log X) ^ N / ↑(2 * N).factorial) *
      ↑(2 * N).factorial = (Real.exp u)⁻¹ * (Real.log X) ^ N * c ^ (2 * N) := by
    have hfac : ((2 * N).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  linarith

/-- Corollary for `X ^ (1 - c / sqrt(log X))`: decays faster than `C * X / (log X)^N`. -/
theorem ct_rpow_sub_sqrt_log_le (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X →
      X ^ (1 - c / Real.sqrt (Real.log X)) ≤ C * X / (Real.log X) ^ N := by
  obtain ⟨C, hC, hbd⟩ := ct_exp_neg_sqrt_log_le N hc
  refine ⟨C, hC, fun X hX => ?_⟩
  have hXpos : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hsq : Real.sqrt (Real.log X) ≠ 0 := (Real.sqrt_pos.mpr hlog).ne'
  have hrpow : X ^ (1 - c / Real.sqrt (Real.log X)) =
      X * Real.exp (-c * Real.sqrt (Real.log X)) := by
    rw [Real.rpow_def_of_pos hXpos]
    have hexp : Real.log X * (1 - c / Real.sqrt (Real.log X)) =
        Real.log X + (-c * Real.sqrt (Real.log X)) := by
      have hterm : Real.log X * (c / Real.sqrt (Real.log X)) = c * Real.sqrt (Real.log X) := by
        calc Real.log X * (c / Real.sqrt (Real.log X))
            = (Real.sqrt (Real.log X) * Real.sqrt (Real.log X)) * (c / Real.sqrt (Real.log X)) := by
              rw [Real.mul_self_sqrt hlog.le]
          _ = c * Real.sqrt (Real.log X) := by field_simp
      linarith [show Real.log X * (1 - c / Real.sqrt (Real.log X)) =
        Real.log X - Real.log X * (c / Real.sqrt (Real.log X)) by ring]
    rw [hexp, Real.exp_add, Real.exp_log hXpos]
  rw [hrpow]
  calc X * Real.exp (-c * Real.sqrt (Real.log X))
      ≤ X * (C / (Real.log X) ^ N) := mul_le_mul_of_nonneg_left (hbd X hX) hXpos.le
    _ = C * X / (Real.log X) ^ N := by ring

/-- General zero-free strip decay: for ANY `0 < α < 1` and `c > 0`,
`X ^ (1 - c / (log X)^α) ≤ C * X / (log X)^N` for all `X ≥ 4`. -/
theorem ct_rpow_sub_log_rpow_le (N : ℕ) {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X →
      X ^ (1 - c / (Real.log X) ^ α) ≤ C * X / (Real.log X) ^ N := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let k : ℕ := Nat.ceil ((N : ℝ) / (1 - α))
  refine ⟨(k.factorial : ℝ) / c ^ k, by positivity, fun X hX => ?_⟩
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    have he4 : Real.exp 1 ≤ X := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) he4
  have hlog : 0 < Real.log X := by linarith
  set u : ℝ := c * (Real.log X) ^ (1 - α)
  have hu : 0 < u := by positivity
  have hrpow : X ^ (1 - c / (Real.log X) ^ α) = X * Real.exp (-u) := by
    rw [Real.rpow_def_of_pos hXpos]
    have hexp : Real.log X * (1 - c / (Real.log X) ^ α) = Real.log X + (-u) := by
      dsimp [u]
      have hsub : (Real.log X) ^ (1 - α) = Real.log X / (Real.log X) ^ α := by
        rw [Real.rpow_sub hlog, Real.rpow_one]
      rw [hsub]; ring
    rw [hexp, Real.exp_add, Real.exp_log hXpos]
  rw [hrpow, Real.exp_neg]
  have hpow := Real.pow_div_factorial_le_exp u hu.le k
  have hk_ge : (N : ℝ) ≤ (k : ℝ) * (1 - α) := by
    have := Nat.le_ceil ((N : ℝ) / (1 - α))
    exact (div_le_iff₀ h1α).mp this
  have hlog_ge : (Real.log X) ^ N ≤ ((Real.log X) ^ (1 - α)) ^ k := by
    rw [← Real.rpow_natCast (Real.log X) N, ← Real.rpow_natCast ((Real.log X) ^ (1 - α)) k,
      ← Real.rpow_mul hlog.le, mul_comm (1 - α) (k : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 hk_ge
  have hu_ge : c ^ k * (Real.log X) ^ N ≤ u ^ k := by
    dsimp [u]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hlog_ge (pow_nonneg hc.le k)
  have hexp_le : (Real.exp u)⁻¹ ≤ ((k.factorial : ℝ) / c ^ k) / (Real.log X) ^ N := by
    rw [le_div_iff₀ (pow_pos hlog N), le_div_iff₀ (pow_pos hc k)]
    have h1 : (Real.exp u)⁻¹ * (u ^ k / (k.factorial : ℝ)) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Real.exp_pos u).le)
      rwa [inv_mul_cancel₀ (Real.exp_pos u).ne'] at hmul
    have h2 : (Real.exp u)⁻¹ * (c ^ k * (Real.log X) ^ N / (k.factorial : ℝ)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hu_ge (Nat.cast_nonneg _))
        (inv_nonneg.mpr (Real.exp_pos u).le)) h1
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg k.factorial)
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (Real.exp u)⁻¹ * (c ^ k * (Real.log X) ^ N / (k.factorial : ℝ)) * (k.factorial : ℝ) =
        (Real.exp u)⁻¹ * (Real.log X) ^ N * c ^ k := by field_simp
    linarith
  calc X * (Real.exp u)⁻¹
      ≤ X * (((k.factorial : ℝ) / c ^ k) / (Real.log X) ^ N) :=
        mul_le_mul_of_nonneg_left hexp_le hXpos.le
    _ = ((k.factorial : ℝ) / c ^ k) * X / (Real.log X) ^ N := by ring

/-- **All-in-One Contour-Error Balancing Helper**:
Given target saving `A`, polynomial degree `D` of the L-function log-derivative bound
`(log X)^D`, and zero-free strip width `η ≥ c / (log X)^α` (`0 < α < 1`), bounds the combined
contour + unsmoothing error (for `σ₀ = 1 + 1 / log X`, `T = (log X)^(2 * A + D + 10)`,
`h = 1 / (4 * (log X)^(A + 1))`) by `C * X / (log X)^A` for all `X ≥ 4`. -/
theorem ct_balance_contour_error (A D : ℕ) {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X →
      let L : ℝ := Real.log X
      let h : ℝ := 1 / (4 * L ^ (A + 1))
      let T : ℝ := L ^ (2 * A + D + 10)
      let σ₀ : ℝ := 1 + 1 / L
      let σ₁ : ℝ := 1 - c / L ^ α
      3 * h * X +
        4 * (4 * L ^ D * X ^ σ₁ + 4 * (2 * L ^ D) * X ^ σ₀ / T ^ 2) / h ^ 2 + 1 ≤
        C * X / L ^ A := by
  obtain ⟨C1, hC1, hbd1⟩ := ct_rpow_sub_log_rpow_le (3 * A + D + 2) hα0 hα1 hc
  refine ⟨256 * C1 + 1601 + (A.factorial : ℝ), by positivity, fun X hX => ?_⟩
  intro L h T σ₀ σ₁
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ L := by
    have he4 : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 1) he4
  have hLpos : 0 < L := by linarith
  have hXσ₀ : X ^ σ₀ = Real.exp 1 * X := by
    dsimp [σ₀, L]
    rw [Real.rpow_add hXpos, Real.rpow_one, Real.rpow_def_of_pos hXpos,
      mul_one_div_cancel hLpos.ne']
    ring
  have hL_pow_ge1 : ∀ k : ℕ, (1 : ℝ) ≤ L ^ k := fun k => one_le_pow₀ hL1
  -- Term 1: 3 * h * X ≤ X / L ^ A
  have ht1 : 3 * h * X ≤ X / L ^ A := by
    dsimp [h]
    have h1 : 3 * (1 / (4 * L ^ (A + 1))) * X = (3 / 4) * (X / L ^ A) / L := by
      rw [pow_succ]; ring
    rw [h1]
    have hdiv : (3 / 4 : ℝ) * (X / L ^ A) / L ≤ (3 / 4 : ℝ) * (X / L ^ A) :=
      div_le_self (by positivity) hL1
    have hpos : 0 ≤ X / L ^ A := by positivity
    linarith
  -- Term 2a: 4 * (4 * L^D * X^σ₁) / h^2 = 256 * L^(2A + D + 2) * X^σ₁ ≤ 256 * C1 * X / L^A
  have ht2a : 4 * (4 * L ^ D * X ^ σ₁) / h ^ 2 ≤ 256 * C1 * X / L ^ A := by
    have hrew : 4 * (4 * L ^ D * X ^ σ₁) / h ^ 2 = 256 * L ^ (2 * A + D + 2) * X ^ σ₁ := by
      dsimp [h]
      have hne : L ^ (A + 1) ≠ 0 := pow_ne_zero _ hLpos.ne'
      rw [div_pow, one_pow, mul_pow, ← pow_mul, div_div_eq_mul_div, div_one]
      have hexp : L ^ D * (L ^ ((A + 1) * 2)) = L ^ (2 * A + D + 2) := by
        rw [← pow_add]; congr 1; omega
      calc 4 * (4 * L ^ D * X ^ σ₁) * (4 ^ 2 * L ^ ((A + 1) * 2))
          = 256 * (L ^ D * L ^ ((A + 1) * 2)) * X ^ σ₁ := by ring
        _ = 256 * L ^ (2 * A + D + 2) * X ^ σ₁ := by rw [hexp]
    rw [hrew]
    have hb := hbd1 X hX
    calc 256 * L ^ (2 * A + D + 2) * X ^ σ₁
        ≤ 256 * L ^ (2 * A + D + 2) * (C1 * X / L ^ (3 * A + D + 2)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 256 * C1 * X / L ^ A := by
          have hexp : L ^ (3 * A + D + 2) = L ^ (2 * A + D + 2) * L ^ A := by
            rw [← pow_add]; congr 1; omega
          rw [hexp]
          have hne1 : L ^ (2 * A + D + 2) ≠ 0 := pow_ne_zero _ hLpos.ne'
          have hne2 : L ^ A ≠ 0 := pow_ne_zero _ hLpos.ne'
          field_simp
  -- Term 2b: 4 * (4 * (2 * L^D) * X^σ₀ / T^2) / h^2 ≤ 1600 * X / L^A
  have ht2b : 4 * (4 * (2 * L ^ D) * X ^ σ₀ / T ^ 2) / h ^ 2 ≤ 1600 * X / L ^ A := by
    have hrew : 4 * (4 * (2 * L ^ D) * X ^ σ₀ / T ^ 2) / h ^ 2 =
        512 * Real.exp 1 * X / L ^ (2 * A + D + 18) := by
      rw [hXσ₀]
      dsimp [h, T]
      have hne1 : L ^ (A + 1) ≠ 0 := pow_ne_zero _ hLpos.ne'
      have hne2 : L ^ (2 * A + D + 10) ≠ 0 := pow_ne_zero _ hLpos.ne'
      have hne3 : L ^ (2 * A + D + 18) ≠ 0 := pow_ne_zero _ hLpos.ne'
      have hexp2 : L ^ ((2 * A + D + 10) * 2) = L ^ (2 * A + D + 18) * (L ^ D * L ^ ((A + 1) * 2)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [div_pow, one_pow, mul_pow, ← pow_mul, ← pow_mul, hexp2]
      have hneD : L ^ D ≠ 0 := pow_ne_zero _ hLpos.ne'
      have hneA : L ^ ((A + 1) * 2) ≠ 0 := pow_ne_zero _ hLpos.ne'
      field_simp
      ring
    rw [hrew]
    have hL_pow : L ^ A ≤ L ^ (2 * A + D + 18) := pow_le_pow_right₀ hL1 (by omega)
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc 512 * Real.exp 1 * X / L ^ (2 * A + D + 18)
        ≤ 512 * 3 * X / L ^ A :=
          div_le_div₀ (by positivity) (by nlinarith) (pow_pos hLpos A) hL_pow
      _ ≤ 1600 * X / L ^ A :=
          div_le_div_of_nonneg_right (by linarith) (pow_nonneg hLpos.le A)
  -- Term 3: 1 ≤ A! * X / L^A from L^A / A! ≤ exp L = X
  have ht3 : (1 : ℝ) ≤ (A.factorial : ℝ) * X / L ^ A := by
    have hp := Real.pow_div_factorial_le_exp L hLpos.le A
    rw [show Real.exp L = X from Real.exp_log hXpos] at hp
    rw [le_div_iff₀ (pow_pos hLpos A), one_mul]
    have hfac : (A.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero A)
    have hmul := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg A.factorial)
    have hcancel : L ^ A / (A.factorial : ℝ) * (A.factorial : ℝ) = L ^ A := by field_simp
    linarith
  have hsplit_add : 4 * (4 * L ^ D * X ^ σ₁ + 4 * (2 * L ^ D) * X ^ σ₀ / T ^ 2) / h ^ 2 =
      4 * (4 * L ^ D * X ^ σ₁) / h ^ 2 + 4 * (4 * (2 * L ^ D) * X ^ σ₀ / T ^ 2) / h ^ 2 := by ring
  have hrhs : (256 * C1 + 1601 + (A.factorial : ℝ)) * X / L ^ A =
      X / L ^ A + 256 * C1 * X / L ^ A + 1600 * X / L ^ A + (A.factorial : ℝ) * X / L ^ A := by
    ring
  linarith

end Cyc5Mitsui
