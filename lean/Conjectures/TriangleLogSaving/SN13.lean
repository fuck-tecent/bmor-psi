import Conjectures.TriangleLogSaving.SN13.Part2

open Finset
noncomputable section
open Filter MeasureTheory

/-! ### Part 4: Parseval polarization and exact cosine-shift Fourier coefficients -/

private lemma sn13FourierCoeffOn_eq (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeffOn zero_lt_one f k = ∫ c in Set.Icc (0 : ℝ) 1, f c * sn13E (-2 * Real.pi * (k : ℝ) * c) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun c _ => ?_
  rw [smul_eq_mul, fourier_coe_apply]
  unfold sn13E
  rw [mul_comm _ (f c)]
  congr 2
  push_cast
  ring

private lemma sn13MemLpOn (f : ℝ → ℂ) (hf_m : Measurable f) {B : ℝ} (hB : ∀ c ∈ Set.Icc (0 : ℝ) 1, ‖f c‖ ≤ B) :
    MemLp f 2 (volume.restrict (Set.Ioc 0 1)) := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg (f 0)) (hB 0 ⟨le_rfl, zero_le_one⟩)
  refine MemLp.of_bound (hf_m.aestronglyMeasurable) B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with c hc
  exact hB c (Set.Ioc_subset_Icc_self hc)

private lemma sn13Parseval (f g : ℝ → ℂ) (hf_m : Measurable f) (hg_m : Measurable g)
    {Bf Bg : ℝ} (hBf : ∀ c ∈ Set.Icc (0 : ℝ) 1, ‖f c‖ ≤ Bf)
    (hBg : ∀ c ∈ Set.Icc (0 : ℝ) 1, ‖g c‖ ≤ Bg) :
    HasSum (fun k : ℤ =>
        (∫ c in Set.Icc (0 : ℝ) 1, f c * sn13E (-2 * Real.pi * (k : ℝ) * c)) *
        (∫ c in Set.Icc (0 : ℝ) 1, g c * sn13E (-2 * Real.pi * ((2 - k : ℤ) : ℝ) * c)))
      (∫ c in Set.Icc (0 : ℝ) 1, f c * g c * sn13E (-4 * Real.pi * c)) := by
  let gtilde : ℝ → ℂ := fun c => star (g c * sn13E (-4 * Real.pi * c))
  have hgt_m : Measurable gtilde :=
    continuous_star.measurable.comp (hg_m.mul (by unfold sn13E; fun_prop))
  have hgt_bd (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) : ‖gtilde c‖ ≤ Bg := by
    unfold gtilde
    rw [norm_star, norm_mul, sn13En, mul_one]
    exact hBg c hc
  have hcoeff_gt (k : ℤ) :
      fourierCoeffOn zero_lt_one gtilde k =
        star (∫ c in Set.Icc (0 : ℝ) 1, g c * sn13E (-2 * Real.pi * ((2 - k : ℤ) : ℝ) * c)) := by
    rw [sn13FourierCoeffOn_eq]
    have hconj : (∫ c in Set.Icc (0 : ℝ) 1, gtilde c * sn13E (-2 * Real.pi * (k : ℝ) * c)) =
        ∫ c in Set.Icc (0 : ℝ) 1, star (g c * sn13E (-2 * Real.pi * ((2 - k : ℤ) : ℝ) * c)) := by
      refine setIntegral_congr_fun measurableSet_Icc fun c _ => ?_
      unfold gtilde sn13E
      have hconj_e : starRingEnd ℂ (Complex.exp (Complex.I * ((-4 * Real.pi * c : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((4 * Real.pi * c : ℝ) : ℂ)) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast; ring
      simp_rw [show ∀ z : ℂ, star z = starRingEnd ℂ z from fun _ => rfl]
      rw [map_mul, hconj_e, mul_assoc, ← Complex.exp_add, map_mul]
      congr 1
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [hconj]
    exact integral_conj
  have hfc_add (u v : ℝ → ℂ) (hu : IntegrableOn u (Set.Icc 0 1)) (hv : IntegrableOn v (Set.Icc 0 1)) (k : ℤ) :
      fourierCoeffOn zero_lt_one (u + v) k = fourierCoeffOn zero_lt_one u k + fourierCoeffOn zero_lt_one v k := by
    simp only [sn13FourierCoeffOn_eq, Pi.add_apply, add_mul]
    rw [integral_add (hu.mul_continuousOn (Continuous.continuousOn (by unfold sn13E; fun_prop)) isCompact_Icc)
      (hv.mul_continuousOn (Continuous.continuousOn (by unfold sn13E; fun_prop)) isCompact_Icc)]
  have hfc_sub (u v : ℝ → ℂ) (hu : IntegrableOn u (Set.Icc 0 1)) (hv : IntegrableOn v (Set.Icc 0 1)) (k : ℤ) :
      fourierCoeffOn zero_lt_one (u - v) k = fourierCoeffOn zero_lt_one u k - fourierCoeffOn zero_lt_one v k := by
    simp only [sn13FourierCoeffOn_eq, Pi.sub_apply, sub_mul]
    rw [integral_sub (hu.mul_continuousOn (Continuous.continuousOn (by unfold sn13E; fun_prop)) isCompact_Icc)
      (hv.mul_continuousOn (Continuous.continuousOn (by unfold sn13E; fun_prop)) isCompact_Icc)]
  have hfc_I (u : ℝ → ℂ) (k : ℤ) :
      fourierCoeffOn zero_lt_one (fun c => Complex.I * u c) k = Complex.I * fourierCoeffOn zero_lt_one u k := by
    simpa [mul_assoc] using fourierCoeffOn.const_mul u Complex.I k zero_lt_one
  have hf_int : IntegrableOn f (Set.Icc 0 1) :=
    IntegrableOn.of_bound measure_Icc_lt_top hf_m.aestronglyMeasurable Bf
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc; exact hBf c hc)
  have hgt_int : IntegrableOn gtilde (Set.Icc 0 1) :=
    IntegrableOn.of_bound measure_Icc_lt_top hgt_m.aestronglyMeasurable Bg
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc; exact hgt_bd c hc)
  have hIgt_m : Measurable (fun c => Complex.I * gtilde c) := measurable_const.mul hgt_m
  have hIgt_bd (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) : ‖Complex.I * gtilde c‖ ≤ Bg := by
    rw [norm_mul, Complex.norm_I, one_mul]; exact hgt_bd c hc
  have hIgt_int : IntegrableOn (fun c => Complex.I * gtilde c) (Set.Icc 0 1) := hgt_int.const_mul _
  have h1 := hasSum_sq_fourierCoeffOn zero_lt_one ((sn13MemLpOn f hf_m hBf).add (sn13MemLpOn gtilde hgt_m hgt_bd))
  have h2 := hasSum_sq_fourierCoeffOn zero_lt_one ((sn13MemLpOn f hf_m hBf).sub (sn13MemLpOn gtilde hgt_m hgt_bd))
  have h3 := hasSum_sq_fourierCoeffOn zero_lt_one ((sn13MemLpOn f hf_m hBf).add (sn13MemLpOn _ hIgt_m hIgt_bd))
  have h4 := hasSum_sq_fourierCoeffOn zero_lt_one ((sn13MemLpOn f hf_m hBf).sub (sn13MemLpOn _ hIgt_m hIgt_bd))
  simp only [sub_zero, inv_one, one_smul] at h1 h2 h3 h4
  have hc1 := Complex.ofRealCLM.hasSum h1
  have hc2 := Complex.ofRealCLM.hasSum h2
  have hc3 := Complex.ofRealCLM.hasSum h3
  have hc4 := Complex.ofRealCLM.hasSum h4
  have hpol_C (z w : ℂ) :
      ((‖z + w‖ ^ 2 : ℝ) : ℂ) - ((‖z - w‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (((‖z + Complex.I * w‖ ^ 2 : ℝ) : ℂ) - ((‖z - Complex.I * w‖ ^ 2 : ℝ) : ℂ)) =
      4 * (z * star w) := by
    have hn (q : ℂ) : ((‖q‖ ^ 2 : ℝ) : ℂ) = q * star q := by
      rw [← Complex.normSq_eq_norm_sq, show ∀ a : ℂ, star a = starRingEnd ℂ a from fun _ => rfl, Complex.mul_conj]
    rw [hn, hn, hn, hn]
    simp_rw [show ∀ a : ℂ, star a = starRingEnd ℂ a from fun _ => rfl]
    simp only [map_add, map_sub, map_mul, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcomb := ((hc1.sub hc2).add ((hc3.sub hc4).mul_left Complex.I)).div_const 4
  have hterm_eq : (fun k : ℤ =>
      (((‖fourierCoeffOn zero_lt_one (f + gtilde) k‖ ^ 2 : ℝ) : ℂ) -
        ((‖fourierCoeffOn zero_lt_one (f - gtilde) k‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (((‖fourierCoeffOn zero_lt_one (f + fun c => Complex.I * gtilde c) k‖ ^ 2 : ℝ) : ℂ) -
          ((‖fourierCoeffOn zero_lt_one (f - fun c => Complex.I * gtilde c) k‖ ^ 2 : ℝ) : ℂ))) / 4) =
      fun k : ℤ =>
        (∫ c in Set.Icc (0 : ℝ) 1, f c * sn13E (-2 * Real.pi * (k : ℝ) * c)) *
        (∫ c in Set.Icc (0 : ℝ) 1, g c * sn13E (-2 * Real.pi * ((2 - k : ℤ) : ℝ) * c)) := by
    funext k
    change ((((‖fourierCoeffOn zero_lt_one (f + gtilde) k‖ ^ 2 : ℝ) : ℂ) - _ + _)) / 4 = _
    rw [hfc_add f gtilde hf_int hgt_int k, hfc_sub f gtilde hf_int hgt_int k,
      hfc_add f (fun c => Complex.I * gtilde c) hf_int hIgt_int k,
      hfc_sub f (fun c => Complex.I * gtilde c) hf_int hIgt_int k, hfc_I gtilde k]
    rw [hpol_C, hcoeff_gt k, sn13FourierCoeffOn_eq f k]
    rw [show ∀ a : ℂ, star (star a) = a from fun a => star_star a]
    ring
  have hlim_eq :
      ((((∫ c in (0 : ℝ)..1, ‖(f + gtilde) c‖ ^ 2 : ℝ) : ℂ) -
        ((∫ c in (0 : ℝ)..1, ‖(f - gtilde) c‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (((∫ c in (0 : ℝ)..1, ‖(f + fun c => Complex.I * gtilde c) c‖ ^ 2 : ℝ) : ℂ) -
          ((∫ c in (0 : ℝ)..1, ‖(f - fun c => Complex.I * gtilde c) c‖ ^ 2 : ℝ) : ℂ))) / 4) =
      ∫ c in Set.Icc (0 : ℝ) 1, f c * g c * sn13E (-4 * Real.pi * c) := by
    have hint_norm (u : ℝ → ℂ) (hu_m : Measurable u) {B : ℝ} (hu_b : ∀ c ∈ Set.Icc (0 : ℝ) 1, ‖u c‖ ≤ B) :
        IntegrableOn (fun c => ((‖u c‖ ^ 2 : ℝ) : ℂ)) (Set.Icc (0 : ℝ) 1) := by
      have hB0 : 0 ≤ B := le_trans (norm_nonneg (u 0)) (hu_b 0 ⟨le_rfl, zero_le_one⟩)
      refine IntegrableOn.of_bound measure_Icc_lt_top (Complex.continuous_ofReal.measurable.comp (hu_m.norm.pow_const 2)).aestronglyMeasurable (B ^ 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hu_b c hc) 2
    have hm_fg1 : Measurable (f + gtilde) := hf_m.add hgt_m
    have hm_fg2 : Measurable (f - gtilde) := hf_m.sub hgt_m
    have hm_fg3 : Measurable (f + fun c => Complex.I * gtilde c) := hf_m.add hIgt_m
    have hm_fg4 : Measurable (f - fun c => Complex.I * gtilde c) := hf_m.sub hIgt_m
    have hi1 := hint_norm (f + gtilde) hm_fg1 fun c hc => (norm_add_le _ _).trans (add_le_add (hBf c hc) (hgt_bd c hc))
    have hi2 := hint_norm (f - gtilde) hm_fg2 fun c hc => (norm_sub_le _ _).trans (add_le_add (hBf c hc) (hgt_bd c hc))
    have hi3 := hint_norm _ hm_fg3 fun c hc => (norm_add_le _ _).trans (add_le_add (hBf c hc) (hIgt_bd c hc))
    have hi4 := hint_norm _ hm_fg4 fun c hc => (norm_sub_le _ _).trans (add_le_add (hBf c hc) (hIgt_bd c hc))
    have hc_int (u : ℝ → ℂ) :
        ((∫ c in (0 : ℝ)..1, ‖u c‖ ^ 2 : ℝ) : ℂ) = ∫ c in Set.Icc (0 : ℝ) 1, ((‖u c‖ ^ 2 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, integral_complex_ofReal]
    have h12 : IntegrableOn (fun c => ((‖(f + gtilde) c‖ ^ 2 : ℝ) : ℂ) - ((‖(f - gtilde) c‖ ^ 2 : ℝ) : ℂ))
        (Set.Icc (0 : ℝ) 1) := hi1.sub hi2
    have h34 : IntegrableOn (fun c =>
        ((‖(f + fun c => Complex.I * gtilde c) c‖ ^ 2 : ℝ) : ℂ) -
          ((‖(f - fun c => Complex.I * gtilde c) c‖ ^ 2 : ℝ) : ℂ)) (Set.Icc (0 : ℝ) 1) := hi3.sub hi4
    have hI34 : IntegrableOn (fun c => Complex.I *
        (((‖(f + fun c => Complex.I * gtilde c) c‖ ^ 2 : ℝ) : ℂ) -
          ((‖(f - fun c => Complex.I * gtilde c) c‖ ^ 2 : ℝ) : ℂ))) (Set.Icc (0 : ℝ) 1) := h34.const_mul _
    rw [hc_int, hc_int, hc_int, hc_int, ← integral_sub hi1 hi2, ← integral_sub hi3 hi4,
      ← integral_const_mul Complex.I, ← integral_add h12 hI34, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Icc fun c _ => ?_
    change (((‖(f c) + (gtilde c)‖ ^ 2 : ℝ) : ℂ) - ((‖(f c) - (gtilde c)‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * (((‖(f c) + Complex.I * (gtilde c)‖ ^ 2 : ℝ) : ℂ) -
        ((‖(f c) - Complex.I * (gtilde c)‖ ^ 2 : ℝ) : ℂ))) / 4 = _
    rw [hpol_C]
    unfold gtilde
    rw [show ∀ a : ℂ, star (star a) = a from fun a => star_star a]
    ring
  rw [← hlim_eq]
  simp only [Complex.ofRealCLM_apply] at hcomb
  simpa only [hterm_eq] using hcomb

private lemma sn13ExpUnitInt (θ : ℝ) :
    (∫ t in -(1 / 2 : ℝ)..(1 / 2), sn13E (θ * t)) =
      if θ = 0 then (1 : ℂ) else ((Real.sin (θ / 2) / (θ / 2) : ℝ) : ℂ) := by
  by_cases hθ : θ = 0
  · subst θ
    simp [sn13E]
    norm_num
  · rw [ite_eq_right hθ]
    let c : ℂ := Complex.I * (θ : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hθ)
    have heq : (fun t : ℝ => sn13E (θ * t)) = fun t : ℝ => Complex.exp (c * t) := by
      funext t; unfold sn13E c; push_cast; ring_nf
    rw [heq, integral_exp_mul_complex hc]
    simp only [Complex.ofReal_neg]
    have h1 : c * ((1 / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := by unfold c; push_cast; ring
    have h2 : c * -((1 / 2 : ℝ) : ℂ) = ((- (θ / 2) : ℝ) : ℂ) * Complex.I := by unfold c; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    have hc2 : c = 2 * Complex.I * ((θ / 2 : ℝ) : ℂ) := by unfold c; push_cast; ring
    have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    rw [hc2]
    push_cast
    field_simp [Complex.I_ne_zero, hθC]
    ring

private lemma sn13CosShiftFourier {L y : ℝ} (hL : 0 < L) (n : ℕ) (hn : 0 < n) (X : ℝ) (hX : 0 < X)
    (hLX : L = Real.log X) (p : ℤ) (hu : |Real.pi * Real.log ((n : ℝ) / X) / L| ≤ Real.pi / 2) :
    let δ := 2 * Real.pi / L
    let s : ℝ → ℝ → ℝ := fun y c => δ * ((⌊y / δ - c + 1 / 2⌋ : ℤ) + c)
    let u := Real.pi * Real.log ((n : ℝ) / X) / L
    (∫ c in Set.Icc (0 : ℝ) 1,
      ((Real.cos (s y c * Real.log n) - Real.cos (y * Real.log n) : ℝ) : ℂ) *
        sn13E (-4 * Real.pi * (p : ℝ) * c)) =
      if p = 0 then
        ((1 / 2 : ℝ) : ℂ) * (-((1 + Real.sin u / (Real.pi + u) : ℝ) : ℂ)) *
          (sn13E (y * L) * sn13P y ((n : ℝ) / X) + sn13E (-y * L) * sn13P (-y) ((n : ℝ) / X))
      else
        ((1 / 2 : ℝ) : ℂ) *
          ((-((Real.sin u / (Real.pi * (1 - 2 * (p : ℝ)) + u) : ℝ) : ℂ)) *
            sn13E ((1 - 2 * (p : ℝ)) * y * L) * sn13P y ((n : ℝ) / X) +
           (-((Real.sin u / (Real.pi * (1 + 2 * (p : ℝ)) + u) : ℝ) : ℂ)) *
            sn13E ((-1 - 2 * (p : ℝ)) * y * L) * sn13P (-y) ((n : ℝ) / X)) := by
  intro δ s u
  have hδ : 0 < δ := by unfold δ; positivity
  let v := Real.log n
  let φ : ℝ → ℂ := fun c =>
    ((Real.cos (s y c * v) - Real.cos (y * v) : ℝ) : ℂ) * sn13E (-4 * Real.pi * (p : ℝ) * c)
  have hper : Function.Periodic φ 1 := by
    intro c
    have hs_per : s y (c + 1) = s y c := by
      unfold s
      have hfl : ⌊y / δ - (c + 1) + 1 / 2⌋ = ⌊y / δ - c + 1 / 2⌋ + (-1 : ℤ) := by
        rw [show y / δ - (c + 1) + 1 / 2 = (y / δ - c + 1 / 2) + ((-1 : ℤ) : ℝ) by push_cast; ring,
          Int.floor_add_intCast]
      rw [hfl]
      push_cast
      ring
    have he_per : sn13E (-4 * Real.pi * (p : ℝ) * (c + 1)) = sn13E (-4 * Real.pi * (p : ℝ) * c) := by
      unfold sn13E
      rw [show Complex.I * ((-4 * Real.pi * (p : ℝ) * (c + 1) : ℝ) : ℂ) =
          Complex.I * ((-4 * Real.pi * (p : ℝ) * c : ℝ) : ℂ) + (((-2 * p : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
        push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    unfold φ
    rw [hs_per, he_per]
  have hint_shift : (∫ c in Set.Icc (0 : ℝ) 1, φ c) =
      ∫ t in -(1 / 2 : ℝ)..(1 / 2), φ (y / δ + t) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hper_eq := hper.intervalIntegral_add_eq 0 (y / δ - 1 / 2)
    rw [zero_add] at hper_eq
    rw [hper_eq, show y / δ - 1 / 2 + 1 = y / δ + 1 / 2 by ring,
      show y / δ - 1 / 2 = -(1 / 2 : ℝ) + y / δ by ring,
      show y / δ + 1 / 2 = 1 / 2 + y / δ by ring,
      ← intervalIntegral.integral_comp_add_right φ (y / δ)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [add_comm]
  have hae : (∫ t in -(1 / 2 : ℝ)..(1 / 2), φ (y / δ + t)) =
      ∫ t in -(1 / 2 : ℝ)..(1 / 2),
        ((Real.cos ((y + δ * t) * v) - Real.cos (y * v) : ℝ) : ℂ) *
          sn13E (-4 * Real.pi * (p : ℝ) * (y / δ + t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (1 / 2 : ℝ) := by
      rw [ae_iff, show {t : ℝ | ¬ t ≠ (1 / 2 : ℝ)} = {(1 / 2 : ℝ)} by ext; simp]
      simp
    filter_upwards [hne] with t ht_ne ht_mem
    rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at ht_mem
    have hlt : t < 1 / 2 := lt_of_le_of_ne ht_mem.2 ht_ne
    have hfl : ⌊y / δ - (y / δ + t) + 1 / 2⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.1]⟩
    have hs_eq : s y (y / δ + t) = y + δ * t := by
      unfold s
      rw [hfl, Int.cast_zero, zero_add]
      field_simp [hδ.ne']
    simp only [φ, hs_eq]
  rw [hint_shift, hae]
  have hdv : δ * v = 2 * Real.pi + 2 * u := by
    unfold δ u v
    have hlog : Real.log (n : ℝ) = L + Real.log ((n : ℝ) / X) := by
      rw [Real.log_div (by positivity) hX.ne', hLX]
      ring
    rw [hlog]
    field_simp [hL.ne']
  have hpyδ : -4 * Real.pi * (p : ℝ) * (y / δ) = -2 * (p : ℝ) * y * L := by
    unfold δ
    field_simp [Real.pi_ne_zero, hL.ne']
    ring
  have htrig (t : ℝ) :
      ((Real.cos ((y + δ * t) * v) - Real.cos (y * v) : ℝ) : ℂ) * sn13E (-4 * Real.pi * (p : ℝ) * (y / δ + t)) =
        ((1 / 2 : ℝ) : ℂ) * sn13E ((1 - 2 * (p : ℝ)) * y * L) * sn13P y ((n : ℝ) / X) *
          (sn13E ((2 * Real.pi * (1 - 2 * (p : ℝ)) + 2 * u) * t) - sn13E (-4 * Real.pi * (p : ℝ) * t)) +
        ((1 / 2 : ℝ) : ℂ) * sn13E ((-1 - 2 * (p : ℝ)) * y * L) * sn13P (-y) ((n : ℝ) / X) *
          (sn13E ((-2 * Real.pi * (1 + 2 * (p : ℝ)) - 2 * u) * t) - sn13E (-4 * Real.pi * (p : ℝ) * t)) := by
    have hcos (x : ℝ) : ((Real.cos x : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * (sn13E x + sn13E (-x)) := by
      unfold sn13E
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast; ring
    have hlogv : y * v = y * L + y * Real.log ((n : ℝ) / X) := by
      unfold v
      rw [Real.log_div (by positivity) hX.ne', hLX]
      ring
    have he1 : sn13E (y * v) = sn13E (y * L) * sn13P y ((n : ℝ) / X) := by
      unfold sn13E sn13P
      rw [← Complex.exp_add, hlogv]
      push_cast; congr 1; ring
    have he2 : sn13E (-(y * v)) = sn13E (-y * L) * sn13P (-y) ((n : ℝ) / X) := by
      unfold sn13E sn13P
      rw [← Complex.exp_add, hlogv]
      push_cast; congr 1; ring
    have he_sh (a b : ℝ) : sn13E (a + b) = sn13E a * sn13E b := by
      unfold sn13E; rw [← Complex.exp_add]; push_cast; congr 1; ring
    rw [Complex.ofReal_sub, hcos ((y + δ * t) * v), hcos (y * v)]
    rw [show (y + δ * t) * v = y * v + (2 * Real.pi + 2 * u) * t by rw [← hdv]; ring]
    rw [show -(y * v + (2 * Real.pi + 2 * u) * t) = -(y * v) + (-(2 * Real.pi + 2 * u) * t) by ring]
    rw [he_sh (y * v) ((2 * Real.pi + 2 * u) * t), he_sh (-(y * v)) (-(2 * Real.pi + 2 * u) * t), he1, he2]
    rw [show -4 * Real.pi * (p : ℝ) * (y / δ + t) = (-2 * (p : ℝ) * y * L) + (-4 * Real.pi * (p : ℝ) * t) by
      rw [mul_add, hpyδ]]
    rw [he_sh (-2 * (p : ℝ) * y * L) (-4 * Real.pi * (p : ℝ) * t)]
    have ha1 : sn13E (y * L) * sn13E (-2 * (p : ℝ) * y * L) = sn13E ((1 - 2 * (p : ℝ)) * y * L) := by
      rw [← he_sh]; congr 1; ring
    have ha2 : sn13E (-y * L) * sn13E (-2 * (p : ℝ) * y * L) = sn13E ((-1 - 2 * (p : ℝ)) * y * L) := by
      rw [← he_sh]; congr 1; ring
    have hb1 : sn13E ((2 * Real.pi + 2 * u) * t) * sn13E (-4 * Real.pi * (p : ℝ) * t) =
        sn13E ((2 * Real.pi * (1 - 2 * (p : ℝ)) + 2 * u) * t) := by
      rw [← he_sh]; congr 1; ring
    have hb2 : sn13E (-(2 * Real.pi + 2 * u) * t) * sn13E (-4 * Real.pi * (p : ℝ) * t) =
        sn13E ((-2 * Real.pi * (1 + 2 * (p : ℝ)) - 2 * u) * t) := by
      rw [← he_sh]; congr 1; ring
    calc
      (((1 / 2 : ℝ) : ℂ) * (sn13E (y * L) * sn13P y ((n : ℝ) / X) * sn13E ((2 * Real.pi + 2 * u) * t) +
          sn13E (-y * L) * sn13P (-y) ((n : ℝ) / X) * sn13E (-(2 * Real.pi + 2 * u) * t)) -
        ((1 / 2 : ℝ) : ℂ) * (sn13E (y * L) * sn13P y ((n : ℝ) / X) + sn13E (-y * L) * sn13P (-y) ((n : ℝ) / X))) *
          (sn13E (-2 * (p : ℝ) * y * L) * sn13E (-4 * Real.pi * (p : ℝ) * t))
          = ((1 / 2 : ℝ) : ℂ) * (sn13E (y * L) * sn13E (-2 * (p : ℝ) * y * L)) * sn13P y ((n : ℝ) / X) *
              (sn13E ((2 * Real.pi + 2 * u) * t) * sn13E (-4 * Real.pi * (p : ℝ) * t) - sn13E (-4 * Real.pi * (p : ℝ) * t)) +
            ((1 / 2 : ℝ) : ℂ) * (sn13E (-y * L) * sn13E (-2 * (p : ℝ) * y * L)) * sn13P (-y) ((n : ℝ) / X) *
              (sn13E (-(2 * Real.pi + 2 * u) * t) * sn13E (-4 * Real.pi * (p : ℝ) * t) - sn13E (-4 * Real.pi * (p : ℝ) * t)) := by
            ring
      _ = _ := by rw [ha1, ha2, hb1, hb2]
  simp_rw [htrig]
  have hint (θ : ℝ) : IntervalIntegrable (fun t : ℝ => sn13E (θ * t)) volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (Continuous.continuousOn (by unfold sn13E; fun_prop)).intervalIntegrable
  have hsub1 : IntervalIntegrable (fun t : ℝ =>
      sn13E ((2 * Real.pi * (1 - 2 * (p : ℝ)) + 2 * u) * t) - sn13E (-4 * Real.pi * (p : ℝ) * t)) volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (hint _).sub (hint _)
  have hsub2 : IntervalIntegrable (fun t : ℝ =>
      sn13E ((-2 * Real.pi * (1 + 2 * (p : ℝ)) - 2 * u) * t) - sn13E (-4 * Real.pi * (p : ℝ) * t)) volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (hint _).sub (hint _)
  rw [intervalIntegral.integral_add (hsub1.const_mul _) (hsub2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hint _) (hint _), intervalIntegral.integral_sub (hint _) (hint _),
    sn13ExpUnitInt, sn13ExpUnitInt, sn13ExpUnitInt]
  have hth1_ne : 2 * Real.pi * (1 - 2 * (p : ℝ)) + 2 * u ≠ 0 := by
    have hodd : 1 ≤ |1 - 2 * (p : ℝ)| := by
      have : (1 : ℤ) ≤ |1 - 2 * p| := by cases abs_cases (1 - 2 * p) <;> omega
      exact_mod_cast this
    intro h0
    have heq : |u| = Real.pi * |1 - 2 * (p : ℝ)| := by
      have : u = -Real.pi * (1 - 2 * (p : ℝ)) := by linarith
      rw [this, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
    have : Real.pi * 1 ≤ Real.pi * |1 - 2 * (p : ℝ)| := mul_le_mul_of_nonneg_left hodd Real.pi_pos.le
    linarith [Real.pi_pos]
  have hth2_ne : -2 * Real.pi * (1 + 2 * (p : ℝ)) - 2 * u ≠ 0 := by
    have hodd : 1 ≤ |1 + 2 * (p : ℝ)| := by
      have : (1 : ℤ) ≤ |1 + 2 * p| := by cases abs_cases (1 + 2 * p) <;> omega
      exact_mod_cast this
    intro h0
    have heq : |u| = Real.pi * |1 + 2 * (p : ℝ)| := by
      have : u = -Real.pi * (1 + 2 * (p : ℝ)) := by linarith
      rw [this, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
    have : Real.pi * 1 ≤ Real.pi * |1 + 2 * (p : ℝ)| := mul_le_mul_of_nonneg_left hodd Real.pi_pos.le
    linarith [Real.pi_pos]
  rw [ite_eq_right hth1_ne, ite_eq_right hth2_ne]
  have hm1 : (-1 : ℝ) ^ (1 - 2 * p) = -1 := by
    rw [zpow_sub₀ (by norm_num), zpow_one, show (2 * p : ℤ) = 2 * p by rfl, zpow_mul]
    norm_num
  have hm2 : (-1 : ℝ) ^ (-1 - 2 * p) = -1 := by
    rw [show (-1 - 2 * p : ℤ) = (-1 : ℤ) - 2 * p by rfl, zpow_sub₀ (by norm_num),
      show (-1 : ℝ) ^ (-1 : ℤ) = -1 by norm_num, zpow_mul]
    norm_num
  have hsin1 : Real.sin ((2 * Real.pi * (1 - 2 * (p : ℝ)) + 2 * u) / 2) = -Real.sin u := by
    rw [show (2 * Real.pi * (1 - 2 * (p : ℝ)) + 2 * u) / 2 = u + ((1 - 2 * p : ℤ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_add_int_mul_pi, hm1]
    ring
  have hsin2 : Real.sin ((-2 * Real.pi * (1 + 2 * (p : ℝ)) - 2 * u) / 2) = Real.sin u := by
    rw [show (-2 * Real.pi * (1 + 2 * (p : ℝ)) - 2 * u) / 2 = -u + ((-1 - 2 * p : ℤ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_add_int_mul_pi, hm2, Real.sin_neg]
    ring
  rw [hsin1, hsin2]
  by_cases hp : p = 0
  · subst p
    rw [ite_eq_left rfl]
    have h0' : -4 * Real.pi * ((0 : ℤ) : ℝ) = 0 := by simp
    rw [h0', ite_eq_left rfl]
    simp only [Int.cast_zero, mul_zero, sub_zero, add_zero, zero_sub, one_mul, neg_mul]
    have hhalf1 : (2 * Real.pi * 1 + 2 * u) / 2 = Real.pi + u := by ring
    have hhalf2 : (-(2 * Real.pi * 1) - 2 * u) / 2 = -(Real.pi + u) := by ring
    rw [hhalf1, hhalf2, div_neg, neg_div]
    push_cast
    ring
  · rw [ite_eq_right hp]
    have hne0 : -4 * Real.pi * (p : ℝ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hp)
    rw [ite_eq_right hne0]
    have hhalf1 : (2 * Real.pi * (1 - 2 * (p : ℝ)) + 2 * u) / 2 = Real.pi * (1 - 2 * (p : ℝ)) + u := by ring
    have hhalf2 : (-2 * Real.pi * (1 + 2 * (p : ℝ)) - 2 * u) / 2 = -(Real.pi * (1 + 2 * (p : ℝ)) + u) := by ring
    have hsin0 : Real.sin (-4 * Real.pi * (p : ℝ) / 2) = 0 := by
      rw [show -4 * Real.pi * (p : ℝ) / 2 = ((-2 * p : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (-2 * p)
    rw [hhalf1, hhalf2, div_neg, neg_div, hsin0, zero_div, Complex.ofReal_zero, sub_zero]
    push_cast
    ring

private lemma sn13AlphaVarAux {C X η L : ℝ} {a b : ℕ}
    (hX : 4 ≤ X) (hL : 4 ≤ L) (hLX : L = Real.log X)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (ha : X * (1 - η) ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ X * (1 + η))
    (hC : Real.pi ≤ |C|) :
    let u : ℕ → ℝ := fun n => Real.pi * Real.log ((n : ℝ) / X) / L
    let α : ℕ → ℝ := fun n => Real.sin (u n) / (C + u n)
    |α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)| ≤ 20 * Real.pi * η / (L * |C|) := by
  intro u α
  have hXp : 0 < X := by linarith
  have hLp : 0 < L := by linarith
  have hCp : 0 < |C| := lt_of_lt_of_le Real.pi_pos hC
  have ha_pos : (0 : ℝ) < a := by nlinarith [hX, hη1, ha]
  have hlog_bd (n : ℕ) (hn : n ∈ Icc a b) : |Real.log ((n : ℝ) / X)| ≤ 2 * η := by
    have hn' := mem_Icc.mp hn
    have hn_lo : 1 - η ≤ (n : ℝ) / X := by
      rw [le_div_iff₀ hXp, mul_comm]
      exact ha.trans (Nat.cast_le.mpr hn'.1)
    have hn_hi : (n : ℝ) / X ≤ 1 + η := by
      rw [div_le_iff₀ hXp, mul_comm]
      exact (Nat.cast_le.mpr hn'.2).trans hb
    have hpos : 0 < (n : ℝ) / X := lt_of_lt_of_le (by linarith) hn_lo
    rw [abs_le]
    constructor
    · have h1 := Real.one_sub_inv_le_log_of_pos hpos
      have h2 : (n : ℝ) / X ≥ 3 / 4 := by linarith
      have h3 : 1 - ((n : ℝ) / X)⁻¹ ≥ -2 * η := by
        rw [ge_iff_le, neg_mul, neg_le_sub_iff_le_add]
        have hdiff : ((n : ℝ) / X)⁻¹ ≤ 1 + 2 * η := by
          rw [← one_div, div_le_iff₀ hpos]
          nlinarith
        linarith
      linarith
    · exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  have hu_bd (n : ℕ) (hn : n ∈ Icc a b) : |u n| ≤ 2 * Real.pi * η / L := by
    unfold u
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hLp]
    calc
      Real.pi * |Real.log ((n : ℝ) / X)| / L ≤ Real.pi * (2 * η) / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog_bd n hn) Real.pi_pos.le) hLp.le
      _ = 2 * Real.pi * η / L := by ring
  have h2η_bd : 2 * Real.pi * η / L ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hLp]
    nlinarith [Real.pi_pos]
  have hu_half (n : ℕ) (hn : n ∈ Icc a b) : |u n| ≤ Real.pi / 2 := (hu_bd n hn).trans h2η_bd
  have hC_half (t : ℝ) (ht : |t| ≤ Real.pi / 2) : |C| / 2 ≤ |C + t| := by
    have htri := abs_sub_abs_le_abs_add C t
    have : |t| ≤ |C| / 2 := ht.trans (by linarith)
    linarith
  have hmvt (t₁ t₂ : ℝ) (ht₁ : |t₁| ≤ Real.pi / 2) (ht₂ : |t₂| ≤ Real.pi / 2) :
      |Real.sin t₁ / (C + t₁) - Real.sin t₂ / (C + t₂)| ≤ (4 / |C|) * |t₁ - t₂| := by
    let g : ℝ → ℝ := fun t => Real.sin t / (C + t)
    let g' : ℝ → ℝ := fun t => (Real.cos t * (C + t) - Real.sin t) / (C + t) ^ 2
    have hderiv : ∀ t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt g (g' t) t := by
      intro t ht
      have hne : C + t ≠ 0 := by
        intro hz
        have hlo := hC_half t (abs_le.mpr ht)
        rw [hz, abs_zero] at hlo
        linarith
      have hd := (Real.hasDerivAt_sin t).div ((hasDerivAt_id t).const_add C) hne
      change HasDerivAt g ((Real.cos t * (C + t) - Real.sin t * 1) / (C + t) ^ 2) t at hd
      simp only [mul_one] at hd
      exact hd
    have hnorm : ∀ t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), ‖g' t‖ ≤ 4 / |C| := by
      intro t ht
      have hlo := hC_half t (abs_le.mpr ht)
      have hpos : 0 < |C + t| := lt_of_lt_of_le (by positivity) hlo
      rw [Real.norm_eq_abs, abs_div, abs_pow]
      have hnum : |Real.cos t * (C + t) - Real.sin t| ≤ |C + t| + |C| / 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        have hc : |Real.cos t| * |C + t| ≤ 1 * |C + t| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (abs_nonneg _)
        have hs : |Real.sin t| ≤ |C| / 2 := (Real.abs_sin_le_one t).trans (by linarith [Real.pi_gt_three])
        linarith
      have hstep : (|C + t| + |C| / 2) / |C + t| ^ 2 ≤ 4 / |C| := by
        have hsq : (|C| / 2) ^ 2 ≤ |C + t| ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
        rw [div_le_div_iff₀ (pow_pos hpos 2) hCp]
        nlinarith [sq_nonneg (|C| - |C + t|)]
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans hstep
    have hconv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hderiv t ht).differentiableAt)
      (fun t ht => by rw [(hderiv t ht).deriv]; exact hnorm t ht)
      (convex_Icc (-(Real.pi / 2)) (Real.pi / 2)) (abs_le.mp ht₂) (abs_le.mp ht₁)
    simpa [g, Real.norm_eq_abs, mul_comm] using hconv
  have hb_bd : |α b| ≤ 4 * Real.pi * η / (L * |C|) := by
    have hmem : b ∈ Icc a b := mem_Icc.mpr ⟨hab, le_rfl⟩
    have hlo := hC_half (u b) (hu_half b hmem)
    have hpos : 0 < |C + u b| := lt_of_lt_of_le (by positivity) hlo
    unfold α
    rw [abs_div]
    have hsin : |Real.sin (u b)| ≤ |u b| := Real.abs_sin_le_abs
    calc
      |Real.sin (u b)| / |C + u b| ≤ |u b| / (|C| / 2) :=
        div_le_div₀ (abs_nonneg _) hsin (by positivity) hlo
      _ ≤ (2 * Real.pi * η / L) / (|C| / 2) := div_le_div_of_nonneg_right (hu_bd b hmem) (by positivity)
      _ = 4 * Real.pi * η / (L * |C|) := by field_simp [hLp.ne', hCp.ne']; ring
  have hu_mono (j : ℕ) (hj : j ∈ Ico a b) : u j ≤ u (j + 1) := by
    have hj' := mem_Ico.mp hj
    have hj_pos : (0 : ℝ) < j := lt_of_lt_of_le ha_pos (Nat.cast_le.mpr hj'.1)
    unfold u
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le) hLp.le
    exact Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Nat.le_succ j)
  have hsum_bd : ∑ j ∈ Ico a b, |α j - α (j + 1)| ≤ 16 * Real.pi * η / (L * |C|) := by
    have hterm (j : ℕ) (hj : j ∈ Ico a b) : |α j - α (j + 1)| ≤ (4 / |C|) * (u (j + 1) - u j) := by
      have hj' := mem_Ico.mp hj
      have hj1 : j ∈ Icc a b := mem_Icc.mpr ⟨hj'.1, hj'.2.le⟩
      have hj2 : j + 1 ∈ Icc a b := mem_Icc.mpr ⟨by omega, hj'.2⟩
      have h := hmvt (u j) (u (j + 1)) (hu_half j hj1) (hu_half (j + 1) hj2)
      rwa [abs_sub_comm (u j), abs_of_nonneg (sub_nonneg.mpr (hu_mono j hj))] at h
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    have htel : ∑ j ∈ Ico a b, (u (j + 1) - u j) = u b - u a := by
      have h := sum_Ico_sub u hab
      linarith
    rw [htel]
    have hdiff_ub : u b - u a ≤ 4 * Real.pi * η / L := by
      have h1 := abs_le.mp (hu_bd b (mem_Icc.mpr ⟨hab, le_rfl⟩))
      have h2 := abs_le.mp (hu_bd a (mem_Icc.mpr ⟨le_rfl, hab⟩))
      have : 2 * Real.pi * η / L + 2 * Real.pi * η / L = 4 * Real.pi * η / L := by ring
      linarith
    calc
      4 / |C| * (u b - u a) ≤ 4 / |C| * (4 * Real.pi * η / L) :=
        mul_le_mul_of_nonneg_left hdiff_ub (by positivity)
      _ = 16 * Real.pi * η / (L * |C|) := by ring
  have heq : 4 * Real.pi * η / (L * |C|) + 16 * Real.pi * η / (L * |C|) = 20 * Real.pi * η / (L * |C|) := by ring
  linarith

private lemma sn13Alpha0Var {X η L : ℝ} {a b : ℕ}
    (hX : 4 ≤ X) (hL : 4 ≤ L) (hLX : L = Real.log X)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (ha : X * (1 - η) ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ X * (1 + η)) :
    let u : ℕ → ℝ := fun n => Real.pi * Real.log ((n : ℝ) / X) / L
    let α : ℕ → ℝ := fun n => 1 + Real.sin (u n) / (Real.pi + u n)
    |α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)| ≤ 8 := by
  intro u α
  have hvar := sn13AlphaVarAux (C := Real.pi) hX hL hLX hη0 hη1 ha hab hb (by rw [abs_of_pos Real.pi_pos])
  dsimp only at hvar
  have hsum : ∑ j ∈ Ico a b, |α j - α (j + 1)| ≤ 20 * Real.pi * η / (L * |Real.pi|) := by
    have heq : ∀ j ∈ Ico a b, |α j - α (j + 1)| =
        |Real.sin (u j) / (Real.pi + u j) - Real.sin (u (j + 1)) / (Real.pi + u (j + 1))| := by
      intro j _; unfold α; ring_nf
    rw [sum_congr rfl heq]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hvar
  have h1 : 20 * Real.pi * η / (L * |Real.pi|) ≤ 2 := by
    rw [abs_of_pos Real.pi_pos, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have h2 : |α b| ≤ 3 := by
    have hvar_b : |Real.sin (u b) / (Real.pi + u b)| ≤ 2 :=
      ((le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)).trans hvar).trans h1
    refine (abs_add_le (1 : ℝ) _).trans ?_
    rw [abs_one]
    linarith
  linarith

private lemma sn13AlphaPVar {X η L : ℝ} {a b : ℕ} (p : ℤ) (hp : p ≠ 0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hX : 4 ≤ X) (hL : 4 ≤ L) (hLX : L = Real.log X)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (ha : X * (1 - η) ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ X * (1 + η)) :
    let u : ℕ → ℝ := fun n => Real.pi * Real.log ((n : ℝ) / X) / L
    let α : ℕ → ℝ := fun n => Real.sin (u n) / (Real.pi * (1 - 2 * σ * (p : ℝ)) + u n)
    |α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)| ≤ 20 * η / (L * |((p : ℝ))|) := by
  intro u α
  have hC_ge : Real.pi * |((p : ℝ))| ≤ |Real.pi * (1 - 2 * σ * (p : ℝ))| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    rcases hσ with rfl | rfl
    · rw [show 1 - 2 * (1 : ℝ) * (p : ℝ) = ((1 - 2 * p : ℤ) : ℝ) by push_cast; ring]
      rw [← Int.cast_abs, ← Int.cast_abs]
      exact_mod_cast (by cases abs_cases p <;> cases abs_cases (1 - 2 * p) <;> omega : |p| ≤ |1 - 2 * p|)
    · rw [show 1 - 2 * (-1 : ℝ) * (p : ℝ) = ((1 + 2 * p : ℤ) : ℝ) by push_cast; ring]
      rw [← Int.cast_abs, ← Int.cast_abs]
      exact_mod_cast (by cases abs_cases p <;> cases abs_cases (1 + 2 * p) <;> omega : |p| ≤ |1 + 2 * p|)
  have hp_ge1 : (1 : ℝ) ≤ |(p : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (by cases abs_cases p <;> omega : (1 : ℤ) ≤ |p|)
  have hC_pi : Real.pi ≤ |Real.pi * (1 - 2 * σ * (p : ℝ))| :=
    le_trans (by nlinarith [Real.pi_pos]) hC_ge
  have hvar := sn13AlphaVarAux (C := Real.pi * (1 - 2 * σ * (p : ℝ))) hX hL hLX hη0 hη1 ha hab hb hC_pi
  refine hvar.trans ?_
  have hLp : 0 < L := by linarith
  have hp0 : 0 < |(p : ℝ)| := lt_of_lt_of_le zero_lt_one hp_ge1
  have hCp : 0 < |Real.pi * (1 - 2 * σ * (p : ℝ))| := lt_of_lt_of_le Real.pi_pos hC_pi
  rw [div_le_div_iff₀ (mul_pos hLp hCp) (mul_pos hLp hp0)]
  calc
    20 * Real.pi * η * (L * |(p : ℝ)|) = 20 * η * L * (Real.pi * |(p : ℝ)|) := by ring
    _ ≤ 20 * η * L * |Real.pi * (1 - 2 * σ * (p : ℝ))| :=
        mul_le_mul_of_nonneg_left hC_ge (by positivity)
    _ = 20 * η * (L * |Real.pi * (1 - 2 * σ * (p : ℝ))|) := by ring



/-! ### Part 5: Structural helpers, harmonic series, and final theorem -/

private def sn13S (L y c : ℝ) : ℝ :=
  (2 * Real.pi / L) * ((⌊y / (2 * Real.pi / L) - c + 1 / 2⌋ : ℤ) + c)

private lemma sn13S_measurable (L y c₀ : ℝ) :
    Measurable (fun c : ℝ => sn13S L y (c + c₀)) := by
  unfold sn13S
  have h1 : Measurable (fun c : ℝ => y / (2 * Real.pi / L) - (c + c₀) + 1 / 2) :=
    (measurable_const.sub (measurable_id.add_const c₀)).add_const (1 / 2)
  have h2 : Measurable (fun c : ℝ => ((⌊y / (2 * Real.pi / L) - (c + c₀) + 1 / 2⌋ : ℤ) : ℝ)) :=
    (measurable_from_top).comp (Int.measurable_floor.comp h1)
  exact measurable_const.mul (h2.add (measurable_id.add_const c₀))

private lemma sn13J_partition {A : ℝ} {Γ : Finset ℝ} {W : ℕ} {t : ℕ → ℝ} (ht0 : t 0 = A)
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ W → t i ≤ t j)
    (hg : ∀ y : ℝ, y ∈ Γ → A < y ∧ y ≤ t W)
    (J : ℕ → Finset ℝ) (hJ : ∀ i, J i = Γ.filter (fun y => t i < y ∧ y ≤ t (i + 1))) :
    (∀ i ∈ range W, ∀ j ∈ range W, i ≠ j → Disjoint (J i) (J j)) ∧
    (range W).biUnion J = Γ := by
  constructor
  · intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro y hyi hyj
    rw [hJ i, mem_filter] at hyi
    rw [hJ j, mem_filter] at hyj
    rcases lt_or_gt_of_ne hij with h | h
    · have hle : t (i + 1) ≤ t j := hmono (i + 1) j (by omega) (mem_range.mp hj).le
      linarith [hyi.2.2, hyj.2.1]
    · have hle : t (j + 1) ≤ t i := hmono (j + 1) i (by omega) (mem_range.mp hi).le
      linarith [hyj.2.2, hyi.2.1]
  · ext y
    simp only [mem_biUnion, mem_range]
    constructor
    · rintro ⟨i, _, hi⟩
      rw [hJ i, mem_filter] at hi
      exact hi.1
    · intro hy
      obtain ⟨hA, hB⟩ := hg y hy
      have hex : ∀ k : ℕ, k ≤ W → t 0 < y → y ≤ t k → ∃ i < k, t i < y ∧ y ≤ t (i + 1) := by
        intro k hk
        induction k with
        | zero => intro h1 h2; linarith
        | succ k ih =>
          intro h1 h2
          by_cases hk' : y ≤ t k
          · obtain ⟨i, hi, ha, hb⟩ := ih (by omega) h1 hk'
            exact ⟨i, Nat.lt_succ_of_lt hi, ha, hb⟩
          · exact ⟨k, Nat.lt_succ_self k, lt_of_not_ge hk', h2⟩
      obtain ⟨i, hi, ha, hb⟩ := hex W le_rfl (ht0 ▸ hA) hB
      exact ⟨i, hi, by rw [hJ i, mem_filter]; exact ⟨hy, ha, hb⟩⟩

private lemma sn13I_eq {N : ℕ} {X η : ℝ} (hN : (N : ℝ) = 2 * X) (hx : 4 ≤ X)
    (he0 : 0 < η) (he : η ≤ 1 / 4) (hηX : 1 ≤ η * X) :
    let I := (Finset.Icc 1 N).filter (fun n : ℕ => X * (1 - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ X * (1 + η))
    let a₀ := ⌈X * (1 - η)⌉₊
    let b₀ := ⌊X * (1 + η)⌋₊
    1 ≤ a₀ ∧ a₀ ≤ b₀ ∧ b₀ ≤ N ∧ I = Finset.Icc a₀ b₀ ∧
    X * (1 - η) ≤ (a₀ : ℝ) ∧ (b₀ : ℝ) ≤ X * (1 + η) := by
  intro I a₀ b₀
  have hlo : 1 ≤ X * (1 - η) := by nlinarith
  have hhi : X * (1 + η) ≤ (N : ℝ) := by nlinarith
  have ha1 : 1 ≤ a₀ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hbN : b₀ ≤ N := Nat.floor_le_of_le hhi
  have hab_real : X * (1 - η) + 2 ≤ X * (1 + η) := by nlinarith
  have hab : a₀ ≤ b₀ := by
    have ha_lt : (a₀ : ℝ) < X * (1 - η) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hb_gt : X * (1 + η) - 1 < (b₀ : ℝ) := Nat.sub_one_lt_floor (X * (1 + η))
    have hlt : (a₀ : ℝ) < (b₀ : ℝ) := by linarith
    exact_mod_cast hlt.le
  have hIeq : I = Finset.Icc a₀ b₀ := by
    ext n
    simp only [I, mem_filter, mem_Icc, a₀, b₀]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ha1.trans h1, h2.trans hbN⟩, Nat.ceil_le.mp h1, (Nat.le_floor_iff (by linarith)).mp h2⟩
  exact ⟨ha1, hab, hbN, hIeq, Nat.le_ceil _, Nat.floor_le (by linarith)⟩

private lemma sn13TelHasSum :
    HasSum (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have hps (n : ℕ) : (∑ k ∈ range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) = 1 - 1 / ((n : ℝ) + 1) := by
    have heq (k : ℕ) : (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    simp_rw [heq]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  simp_rw [hps]
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [sub_zero] using tendsto_const_nhds.sub hinv

private lemma sn13InvProdHasSum :
    HasSum (fun p : ℤ => if p = 0 ∨ p = 1 then (0 : ℝ) else 1 / (|(p : ℝ)| * |(1 - p : ℝ)|)) 2 := by
  let F : ℤ → ℝ := fun p => if p = 0 ∨ p = 1 then 0 else 1 / (|(p : ℝ)| * |(1 - p : ℝ)|)
  change HasSum F 2
  have hnat : HasSum (fun k : ℕ => F k) 1 := by
    have h2 : HasSum (fun k : ℕ => F ((k + 2 : ℕ) : ℤ)) 1 := by
      have hshift : (fun k : ℕ => F ((k + 2 : ℕ) : ℤ)) =
          fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        funext k
        simp only [F]
        have hne0 : ((k + 2 : ℕ) : ℤ) ≠ 0 := by omega
        have hne1 : ((k + 2 : ℕ) : ℤ) ≠ 1 := by omega
        rw [ite_eq_right (fun h => h.elim hne0 hne1)]
        push_cast
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hk1 : (1 - ((k : ℝ) + 2)) = -((k : ℝ) + 1) := by ring
        rw [abs_of_pos hk2, hk1, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        ring
      rw [hshift]; exact sn13TelHasSum
    have h0 : F 0 = 0 := by simp [F]
    have h1 : F 1 = 0 := by simp [F]
    have hsum01 : ∑ i ∈ range 2, F i = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [h0, h1]
    rw [← sub_zero (1 : ℝ), ← hsum01] at h2
    exact (hasSum_nat_add_iff' (f := fun k : ℕ => F k) 2).mp h2
  have hneg : HasSum (fun k : ℕ => F (-((k : ℤ) + 1))) 1 := by
    have heq : (fun k : ℕ => F (-((k : ℤ) + 1))) =
        fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      funext k
      simp only [F]
      have hne0 : (-((k : ℤ) + 1)) ≠ 0 := by omega
      have hne1 : (-((k : ℤ) + 1)) ≠ 1 := by omega
      rw [ite_eq_right (fun h => h.elim hne0 hne1)]
      push_cast
      rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
        sub_neg_eq_add, add_comm 1, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    rw [heq]; exact sn13TelHasSum
  have htot := hnat.of_nat_of_neg_add_one hneg
  rwa [show (1 : ℝ) + 1 = 2 by norm_num] at htot

private lemma sn13Large (C10 ε : ℝ) (hC10 : 0 < C10) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 200 ≤ N ∧
      let A := (N : ℝ) ^ (1 / 4 : ℝ)
      let X := (N : ℝ) / 2
      let η := (N : ℝ) ^ (-1 / 10 : ℝ)
      10 ≤ A ∧ 12 ≤ Real.log A ∧ A + 10 ≤ Real.sqrt (N : ℝ) / 4 ∧
      4 ≤ X ∧ 4 ≤ Real.log X ∧ 1 ≤ Real.log (N : ℝ) ∧ η ≤ 1 / 4 ∧ 1 ≤ η * X ∧
      (10000 * (2 * C10 + 10 ^ 12)) * η * Real.log (N : ℝ) ^ 6 ≤ ε / 2 := by
  have hCm : 0 < 2 * C10 + 10 ^ 12 := by positivity
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hA : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn
  have hx : Tendsto (fun N : ℕ => (N : ℝ) / 2) atTop atTop :=
    hn.atTop_div_const (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hn
  have hηX : Tendsto (fun N : ℕ => (N : ℝ) ^ (9 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 6 (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by positivity : 0 < (ε / 2) / (10000 * (2 * C10 + 10 ^ 12)))
  filter_upwards [eventually_ge_atTop 200, hA.eventually_ge_atTop 12,
    hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12),
    hx.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 4),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hηX.eventually_ge_atTop 2,
    hn.eventually hs] with N hN ha hal hxl hnl het hxp h
  have h0 : (0 : ℝ) < N := by positivity
  have h1 : (200 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_mul_natCast h0.le, Real.sqrt_eq_rpow]
    norm_num
  refine ⟨hN, by linarith, hal, by nlinarith, by linarith, hxl, hnl, ?_, ?_, ?_⟩
  · rw [neg_div]
    exact le_of_lt het
  · have hmul : (N : ℝ) ^ (-1 / 10 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) ^ (9 / 10 : ℝ) / 2 := by
      have hpow : (N : ℝ) ^ (-1 / 10 : ℝ) * (N : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add h0]
        norm_num
      linarith
    rw [hmul]
    linarith
  simp only [Real.norm_eq_abs, show Real.log (N : ℝ) ^ (6 : ℝ) = Real.log (N : ℝ) ^ (6 : ℕ) by
      simpa using Real.rpow_natCast (Real.log (N : ℝ)) 6,
    abs_of_pos (by positivity : 0 < Real.log (N : ℝ) ^ 6),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h
  rw [neg_div, Real.rpow_neg h0.le, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  linarith

set_option maxHeartbeats 1500000 in
private lemma sn13ParsevalTailBound (I : Finset ℕ) (N : ℕ) (V0 : ℝ → ℕ → ℂ) (Vhat : ℤ → ℕ → ℂ)
    {K₀ Cm η L ε : ℝ}
    (hVhat_def : ∀ k n, Vhat k n = ∫ c in Set.Icc (0 : ℝ) 1, V0 c n * sn13E (-2 * Real.pi * (k : ℝ) * c))
    (hm_V0 : ∀ n, Measurable (fun c => V0 c n))
    (hK₀_nn : 0 ≤ K₀) (hbd_V0 : ∀ c n, ‖V0 c n‖ ≤ K₀)
    (hVhat_odd : ∀ p : ℤ, ∀ n, Vhat (2 * p + 1) n = 0)
    (hD_even_bd : ∀ p : ℤ, ‖sn13D I N (Vhat (2 * p)) (Vhat (2 - 2 * p))‖ ≤
      if p = 0 ∨ p = 1 then 1920 * Cm * η * (N : ℝ) * Real.log (N : ℝ) ^ 9 / L
      else 4800 * Cm * η ^ 2 / (L ^ 2 * (|(p : ℝ)| * |(1 - p : ℝ)|)) * (N : ℝ) * Real.log (N : ℝ) ^ 9)
    (hCm_pos : 0 < Cm) (hL4 : 4 ≤ L) (hlN : 1 ≤ Real.log (N : ℝ))
    (he0 : 0 < η) (he1 : η ≤ 1 / 4)
    (hε_bd : 10000 * Cm * η * Real.log (N : ℝ) ^ 6 ≤ ε / 2) :
    ‖2 * sn13D I N (Vhat 0) (Vhat 2)‖ +
      ‖(∫ c in Set.Icc (0 : ℝ) 1, sn13D I N (V0 c) (V0 c) * sn13E (-4 * Real.pi * c)) -
        2 * sn13D I N (Vhat 0) (Vhat 2)‖ ≤ ε * (N : ℝ) * Real.log (N : ℝ) ^ 3 := by
  let Λ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  have hY_norm : ‖2 * sn13D I N (Vhat 0) (Vhat 2)‖ ≤ (ε / 2) * (N : ℝ) * Real.log (N : ℝ) ^ 3 := by
    rw [norm_mul, Complex.norm_ofNat]
    have h0 := hD_even_bd 0
    rw [ite_eq_left (Or.inl rfl), mul_zero, sub_zero] at h0
    have hinvL : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hlog3 : 1 ≤ Real.log (N : ℝ) ^ 3 := one_le_pow₀ hlN
    have h3840 : 3840 * Cm * η * Real.log (N : ℝ) ^ 6 ≤ ε / 2 := by
      have h1 : 3840 * Cm * η * Real.log (N : ℝ) ^ 6 ≤ 10000 * Cm * η * Real.log (N : ℝ) ^ 6 := by
        nlinarith [show 0 ≤ Cm * η * Real.log (N : ℝ) ^ 6 by positivity]
      linarith
    calc
      2 * ‖sn13D I N (Vhat 0) (Vhat 2)‖
          ≤ 2 * (1920 * Cm * η * (N : ℝ) * Real.log (N : ℝ) ^ 9 / L) := by linarith
      _ = 3840 * Cm * η * (N : ℝ) * Real.log (N : ℝ) ^ 9 * (1 / L) := by ring
      _ ≤ 3840 * Cm * η * (N : ℝ) * Real.log (N : ℝ) ^ 9 * 1 := by
          exact mul_le_mul_of_nonneg_left hinvL (by positivity)
      _ = (3840 * Cm * η * Real.log (N : ℝ) ^ 6) * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by ring
      _ ≤ (ε / 2) * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
          exact mul_le_mul_of_nonneg_right h3840 (by positivity)
      _ = (ε / 2) * (N : ℝ) * Real.log (N : ℝ) ^ 3 := by ring
  have hHasSum_all :
      HasSum (fun k : ℤ => sn13D I N (Vhat k) (Vhat (2 - k)))
        (∫ c in Set.Icc (0 : ℝ) 1, sn13D I N (V0 c) (V0 c) * sn13E (-4 * Real.pi * c)) := by
    let term_nm : ℕ → ℕ → ℤ → ℂ := fun n m k =>
      if n + m ≤ N then ((Λ n * Λ m : ℝ) : ℂ) * Vhat k n * Vhat (2 - k) m else 0
    let int_nm : ℕ → ℕ → ℂ := fun n m =>
      if n + m ≤ N then ((Λ n * Λ m : ℝ) : ℂ) *
        ∫ c in Set.Icc (0 : ℝ) 1, V0 c n * V0 c m * sn13E (-4 * Real.pi * c) else 0
    have hnm_sum (n m : ℕ) : HasSum (term_nm n m) (int_nm n m) := by
      by_cases hnm : n + m ≤ N
      · simp only [term_nm, int_nm, hnm, ↓reduceIte]
        have hp := sn13Parseval (fun c => V0 c n) (fun c => V0 c m) (hm_V0 n) (hm_V0 m)
          (fun c _ => hbd_V0 c n) (fun c _ => hbd_V0 c m)
        simp_rw [← hVhat_def] at hp
        simpa only [mul_assoc] using hp.mul_left (((Λ n * Λ m : ℝ) : ℂ))
      · simp only [term_nm, int_nm, hnm, ↓reduceIte]
        exact hasSum_zero
    have htot : HasSum (fun k => ∑ n ∈ I, ∑ m ∈ I, term_nm n m k) (∑ n ∈ I, ∑ m ∈ I, int_nm n m) :=
      hasSum_sum fun n _ => hasSum_sum fun m _ => hnm_sum n m
    have hL_eq : (∑ n ∈ I, ∑ m ∈ I, int_nm n m) =
        ∫ c in Set.Icc (0 : ℝ) 1, sn13D I N (V0 c) (V0 c) * sn13E (-4 * Real.pi * c) := by
      have hInt_nm (n m : ℕ) :
          IntegrableOn (fun c => (if n + m ≤ N then ((Λ n * Λ m : ℝ) : ℂ) * V0 c n * V0 c m else 0) *
            sn13E (-4 * Real.pi * c)) (Set.Icc (0 : ℝ) 1) := by
        by_cases hnm : n + m ≤ N
        · simp only [hnm, ↓reduceIte]
          have hm : Measurable (fun c => ((Λ n * Λ m : ℝ) : ℂ) * V0 c n * V0 c m *
              sn13E (-4 * Real.pi * c)) :=
            (((measurable_const.mul (hm_V0 n)).mul (hm_V0 m)).mul (by unfold sn13E; fun_prop))
          refine IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable
            (|Λ n * Λ m| * K₀ ^ 2) ?_
          filter_upwards with c
          rw [norm_mul, sn13En, mul_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc
            |Λ n * Λ m| * ‖V0 c n‖ * ‖V0 c m‖
                ≤ |Λ n * Λ m| * K₀ * K₀ :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hbd_V0 c n) (abs_nonneg _))
                    (hbd_V0 c m) (norm_nonneg _) (by positivity)
            _ = |Λ n * Λ m| * K₀ ^ 2 := by ring
        · simp only [hnm, ↓reduceIte, zero_mul, integrableOn_zero]
      unfold sn13D
      dsimp only [Λ] at hInt_nm
      simp_rw [sum_mul]
      rw [integral_finsetSum I fun n _ => integrable_finsetSum I fun m _ => hInt_nm n m]
      refine sum_congr rfl fun n _ => ?_
      rw [integral_finsetSum I fun m _ => hInt_nm n m]
      refine sum_congr rfl fun m _ => ?_
      unfold int_nm Λ
      by_cases hnm : n + m ≤ N
      · simp only [hnm, ↓reduceIte, mul_assoc, integral_const_mul]
      · simp only [hnm, ↓reduceIte, zero_mul, integral_zero]
    rw [hL_eq] at htot
    simpa only [sn13D, Λ, term_nm] using htot
  have hEven_hasSum :
      HasSum (fun p : ℤ => sn13D I N (Vhat (2 * p)) (Vhat (2 - 2 * p)))
        (∫ c in Set.Icc (0 : ℝ) 1, sn13D I N (V0 c) (V0 c) * sn13E (-4 * Real.pi * c)) := by
    have hinj : Function.Injective (fun p : ℤ => 2 * p) :=
      fun a b (h : 2 * a = 2 * b) => Int.eq_of_mul_eq_mul_left (by norm_num) h
    refine (hinj.hasSum_iff ?_).mpr hHasSum_all
    intro k hk
    have hne : ∀ q : ℤ, 2 * q ≠ k := fun q hq => hk ⟨q, hq⟩
    have hmod := hne (k / 2)
    have hodd : ∃ q : ℤ, k = 2 * q + 1 := ⟨k / 2, by omega⟩
    rcases hodd with ⟨q, rfl⟩
    unfold sn13D
    refine sum_eq_zero fun n _ => sum_eq_zero fun m _ => ?_
    rw [hVhat_odd q n]
    split_ifs <;> simp
  have htsum_eq :
      (∫ c in Set.Icc (0 : ℝ) 1, sn13D I N (V0 c) (V0 c) * sn13E (-4 * Real.pi * c)) =
      ∑' p : ℤ, sn13D I N (Vhat (2 * p)) (Vhat (2 - 2 * p)) := hEven_hasSum.tsum_eq.symm
  have hD_symm (f g : ℕ → ℂ) : sn13D I N f g = sn13D I N g f := by
    unfold sn13D
    rw [sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    rw [add_comm m n]
    split_ifs <;> ring
  have hY_sum :
      2 * sn13D I N (Vhat 0) (Vhat 2) =
      sn13D I N (Vhat (2 * 0)) (Vhat (2 - 2 * 0)) + sn13D I N (Vhat (2 * 1)) (Vhat (2 - 2 * 1)) := by
    have h1 : sn13D I N (Vhat 2) (Vhat 0) = sn13D I N (Vhat 0) (Vhat 2) := hD_symm _ _
    simp only [mul_zero, sub_zero, mul_one, show (2 : ℤ) - 2 = 0 by norm_num, h1]
    ring
  have hdiff_eq :
      (∫ c in Set.Icc (0 : ℝ) 1, sn13D I N (V0 c) (V0 c) * sn13E (-4 * Real.pi * c)) -
        2 * sn13D I N (Vhat 0) (Vhat 2) =
      ∑' p : ℤ, if p = 0 ∨ p = 1 then (0 : ℂ) else sn13D I N (Vhat (2 * p)) (Vhat (2 - 2 * p)) := by
    let g : ℤ → ℂ := fun p => sn13D I N (Vhat (2 * p)) (Vhat (2 - 2 * p))
    let g' : ℤ → ℂ := fun p => if p = 0 ∨ p = 1 then 0 else g p
    have hg_sum : Summable g := hEven_hasSum.summable
    have hsub_fin : (fun p : ℤ => g p - g' p) =
        fun p : ℤ => if p = 0 then g 0 else if p = 1 then g 1 else 0 := by
      funext p
      dsimp only [g']
      by_cases h0 : p = 0
      · subst p; simp
      · by_cases h1 : p = 1
        · subst p; simp
        · simp [h0, h1]
    have hg'_sum : Summable g' := by
      refine Summable.of_norm_bounded (sn13InvProdHasSum.summable.mul_left
          (4800 * Cm * η ^ 2 / L ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 9)) (fun p => ?_)
      dsimp only [g', g]
      by_cases hp01 : p = 0 ∨ p = 1
      · simp [hp01]
      · rw [ite_eq_right hp01, ite_eq_right hp01]
        exact (hD_even_bd p).trans (by rw [ite_eq_right hp01]; exact le_of_eq (by ring))
    have hsub_tsum := hg_sum.tsum_sub hg'_sum
    have hfin_eq : ∑' p : ℤ, (g p - g' p) = g 0 + g 1 := by
      rw [tsum_congr fun p => congrFun hsub_fin p]
      have hsplit : (∑' p : ℤ, if p = 0 then g 0 else if p = 1 then g 1 else 0) = g 0 + g 1 := by
        have hadd := ((hasSum_ite_eq (0 : ℤ) (g 0)).add (hasSum_ite_eq (1 : ℤ) (g 1))).tsum_eq
        have heq_f : (fun p : ℤ => (if p = 0 then g 0 else 0) + (if p = 1 then g 1 else 0)) =
            fun p : ℤ => if p = 0 then g 0 else if p = 1 then g 1 else 0 := by
          funext p
          by_cases h0 : p = 0 <;> by_cases h1 : p = 1 <;> simp [h0, h1]
        rwa [← heq_f]
      exact hsplit
    rw [htsum_eq, hY_sum]
    change ∑' p, g p - (g 0 + g 1) = ∑' p, g' p
    rw [← hfin_eq, hsub_tsum]
    ring
  have hRem_norm :
      ‖(∫ c in Set.Icc (0 : ℝ) 1, sn13D I N (V0 c) (V0 c) * sn13E (-4 * Real.pi * c)) -
        2 * sn13D I N (Vhat 0) (Vhat 2)‖ ≤ (ε / 2) * (N : ℝ) * Real.log (N : ℝ) ^ 3 := by
    rw [hdiff_eq]
    let M_tail : ℝ := 4800 * Cm * η ^ 2 / L ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 9
    have hM_tail_nn : 0 ≤ M_tail := by positivity
    have hMaj : HasSum (fun p : ℤ => M_tail *
        (if p = 0 ∨ p = 1 then (0 : ℝ) else 1 / (|(p : ℝ)| * |(1 - p : ℝ)|))) (M_tail * 2) :=
      sn13InvProdHasSum.mul_left M_tail
    have hnorm_sum : Summable (fun p : ℤ =>
        ‖if p = 0 ∨ p = 1 then (0 : ℂ) else sn13D I N (Vhat (2 * p)) (Vhat (2 - 2 * p))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hMaj.summable
      by_cases hp01 : p = 0 ∨ p = 1
      · simp [hp01]
      · rw [ite_eq_right hp01, ite_eq_right hp01]
        exact (hD_even_bd p).trans (by rw [ite_eq_right hp01]; exact le_of_eq (by dsimp [M_tail]; ring))
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
    have htsum_bd : ∑' p : ℤ,
        ‖if p = 0 ∨ p = 1 then (0 : ℂ) else sn13D I N (Vhat (2 * p)) (Vhat (2 - 2 * p))‖ ≤ M_tail * 2 := by
      rw [← hMaj.tsum_eq]
      refine hnorm_sum.tsum_le_tsum (fun p => ?_) hMaj.summable
      by_cases hp01 : p = 0 ∨ p = 1
      · simp [hp01]
      · rw [ite_eq_right hp01, ite_eq_right hp01]
        exact (hD_even_bd p).trans (by rw [ite_eq_right hp01]; exact le_of_eq (by dsimp [M_tail]; ring))
    refine htsum_bd.trans ?_
    have hinvL : 1 / L ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hη_sq : η ^ 2 ≤ η := by nlinarith
    have h9600 : 9600 * Cm * η * Real.log (N : ℝ) ^ 6 ≤ ε / 2 := by
      have h1 : 9600 * Cm * η * Real.log (N : ℝ) ^ 6 ≤ 10000 * Cm * η * Real.log (N : ℝ) ^ 6 := by
        nlinarith [show 0 ≤ Cm * η * Real.log (N : ℝ) ^ 6 by positivity]
      linarith
    calc
      M_tail * 2 = 9600 * Cm * η ^ 2 * (1 / L ^ 2) * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by
          dsimp [M_tail]; ring
      _ ≤ 9600 * Cm * η * 1 * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hη_sq (by positivity)) hinvL (by positivity) (by positivity))
              (by positivity))
            (by positivity)
      _ = (9600 * Cm * η * Real.log (N : ℝ) ^ 6) * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by ring
      _ ≤ (ε / 2) * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
          exact mul_le_mul_of_nonneg_right h9600 (by positivity)
      _ = (ε / 2) * (N : ℝ) * Real.log (N : ℝ) ^ 3 := by ring
  linarith

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN13 : (RiemannHypothesis →
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let X := (N:ℝ)/2
let L := Real.log X
let η := (N:ℝ)^(-1/10:ℝ)
let A := (N:ℝ)^(1/4:ℝ)
let cap := ⌊Real.sqrt (X*(1-η))/4⌋₊
∀ (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ), 0 < W → t 0 = A →
let B := t W
(∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i + Real.log N^2*Real.sqrt (t i))) →
(∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < mult y) → B ∈ Γ →
let M := ∑ y ∈ Γ, mult y
M ≤ cap → (∀ y : ℝ, B < y → 0 < mult y →
  (∀ z : ℝ, B < z → z < y → mult z = 0) → cap < M+mult y) →
let J : ℕ → Finset ℝ := fun i => Γ.filter (fun y => t i < y ∧ y ≤ t (i+1))
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let δ := 2*Real.pi/L
let s : ℝ → ℝ → ℝ := fun y c => δ*((⌊y/δ-c+1/2⌋:ℤ)+c)
let d : ℕ → ℕ → ℝ → ℕ → ℂ := fun r i c n =>
  ∑ y ∈ J i, let m := (mult y:ℝ)
             let v := Real.log n
             let u := s y c
             let b := 2*m^2/(n:ℝ)*(1-Real.cos ((u-y)*v))
             ((-2*m/Real.sqrt n*(Real.cos (u*v)-Real.cos (y*v)) + (if r = 1 then b else 0):ℝ):ℂ)
let P : ℕ → ℕ → ℕ → ℝ → ℕ → ℂ := fun r k i c n =>
  (d r i c n + (if k = 0 then 1 else -1)*d r i (c+1/2) n)/2
let V : ℕ → ℕ → ℝ → ℕ → ℂ := fun r k c n => ∑ i ∈ Finset.range W, P r k i c n
let H : (ℝ → ℂ) → ℂ := fun f => ∫ c in Set.Icc (0:ℝ) 1, f c*e (-4*Real.pi*c)
let Λ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
let I := (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
let D : (ℕ → ℂ) → (ℕ → ℂ) → ℂ := fun f g =>
 ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then ((Λ n*Λ m:ℝ):ℂ)*f n*g m else 0
let F : ℕ → ℂ := fun n => ∫ c in Set.Icc (0:ℝ) 1, V 0 0 c n
let G : ℕ → ℂ := fun n => H (fun c => V 0 0 c n)
let Y := 2*D F G
‖Y‖ + ‖H (fun c => D (V 0 0 c) (V 0 0 c))-Y‖ ≤ ε*(N:ℝ)*Real.log N^3) := by
  intro rh ε hε
  obtain ⟨C9, hC9, hSN9_raw⟩ := Conjectures.TriangleLogSaving.SN9 rh
  obtain ⟨C10, hC10, hSN10_raw⟩ := Conjectures.TriangleLogSaving.SN10 ⟨C9, hC9, hSN9_raw⟩
  have hSN10 : sn13SN10Hyp C10 := by
    intro X t a b hX ha hab hb ht
    exact (hSN10_raw X t t a b hX ⟨ha, hab, hb, ht⟩ ⟨ha, hab, hb, ht⟩).1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (sn13Large C10 ε hC10 hε)
  refine ⟨max N₀ 100, by omega, ?_⟩
  intro N hN mult X L η A cap W t Γ hw ht0 B hstep hg hBΓ M hm _ J e δ s d P V H Λ I D F G Y
  obtain ⟨hN200, ha, hla, hc, hx, hL4, hlN, he1, hηX, hε'⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have he0 : 0 < η := by unfold η; positivity
  have he1' : η ≤ 1 / 4 := he1
  have hL4' : 4 ≤ L := hL4
  have hN100 : 100 ≤ N := by omega
  have hXeq : X = (N : ℝ) / 2 := rfl
  have hLX : L = Real.log X := rfl
  -- Partition of Γ into J i
  have hmono : ∀ i j : ℕ, i ≤ j → j ≤ W → t i ≤ t j := by
    intro i j hij hjW
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j h1 ih => exact (ih (by omega)).trans (hstep j (by omega)).1.le
  have hAB : A ≤ B := ht0 ▸ hmono 0 W (Nat.zero_le W) le_rfl
  have hcap_sqrt : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / 4 := by
    have hM_cap : (M : ℝ) ≤ cap := by exact_mod_cast hm
    have hcap_le : (cap : ℝ) ≤ Real.sqrt (X * (1 - η)) / 4 := Nat.floor_le (by positivity)
    have hsq_le : Real.sqrt (X * (1 - η)) ≤ Real.sqrt (N : ℝ) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hMeq : (M : ℝ) = ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) := rfl
    linarith
  have hBN_sqrt : B ≤ Real.sqrt (N : ℝ) :=
    sn13YnCap Conjectures.Goldbach.ZetaZeroCountExplicit rh Γ ha hla hAB hg hcap_sqrt hc
  have hBN : B ≤ (N : ℝ) :=
    hBN_sqrt.trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N)]⟩)
  have ⟨hJ_disj, hJ_union⟩ := sn13J_partition ht0 hmono (fun y hy => ⟨((hg y).mp hy).1, ((hg y).mp hy).2.1⟩) J (fun _ => rfl)
  -- Interval I = Icc a₀ b₀
  obtain ⟨ha1, hab₀, hbN, hIeq, ha₀_ge, hb₀_le⟩ := sn13I_eq (show (N : ℝ) = 2 * X by dsimp [X]; ring) hx he0 he1 hηX
  let a₀ := ⌈X * (1 - η)⌉₊
  let b₀ := ⌊X * (1 + η)⌋₊
  change I = Icc a₀ b₀ at hIeq
  -- Simplification of V 0 0 c n
  have hs_per (y c : ℝ) : s y (c + 1) = s y c := by
    unfold s
    have hfl : ⌊y / δ - (c + 1) + 1 / 2⌋ = ⌊y / δ - c + 1 / 2⌋ + (-1 : ℤ) := by
      rw [show y / δ - (c + 1) + 1 / 2 = (y / δ - c + 1 / 2) + ((-1 : ℤ) : ℝ) by push_cast; ring,
        Int.floor_add_intCast]
    rw [hfl]
    push_cast; ring
  have hd_per (i : ℕ) (c : ℝ) (n : ℕ) : d 0 i (c + 1) n = d 0 i c n := by
    unfold d
    refine sum_congr rfl fun y _ => ?_
    simp only [hs_per]
  have hV_half_per (c : ℝ) (n : ℕ) : V 0 0 (c + 1 / 2) n = V 0 0 c n := by
    unfold V P
    refine sum_congr rfl fun i _ => ?_
    simp only [↓reduceIte, one_mul, show c + 1 / 2 + 1 / 2 = c + 1 by ring, hd_per]
    ring
  have hV_sum (c : ℝ) (n : ℕ) :
      V 0 0 c n = ((1 / 2 : ℝ) : ℂ) * (∑ y ∈ Γ, ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
        (Real.cos (s y c * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) +
        ∑ y ∈ Γ, ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
        (Real.cos (s y (c + 1 / 2) * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ)) := by
    unfold V P d
    simp only [↓reduceIte, zero_ne_one, one_mul, add_zero]
    have hsum1 : (∑ i ∈ range W, ∑ y ∈ J i, ((-2 * (mult y : ℝ) / Real.sqrt n *
        (Real.cos (s y c * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ)) =
        ∑ y ∈ Γ, ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
          (Real.cos (s y c * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) := by
      conv_rhs => rw [← hJ_union, sum_biUnion hJ_disj]
      rfl
    have hsum2 : (∑ i ∈ range W, ∑ y ∈ J i, ((-2 * (mult y : ℝ) / Real.sqrt n *
        (Real.cos (s y (c + 1 / 2) * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ)) =
        ∑ y ∈ Γ, ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
          (Real.cos (s y (c + 1 / 2) * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) := by
      conv_rhs => rw [← hJ_union, sum_biUnion hJ_disj]
      rfl
    rw [← sum_div, sum_add_distrib, hsum1, hsum2, div_eq_mul_inv]
    push_cast
    ring
  -- Measurability & uniform bound of V 0 0 · n on Set.Icc 0 1
  have hm_d0 (i : ℕ) (c₀ : ℝ) (n : ℕ) : Measurable (fun c : ℝ => d 0 i (c + c₀) n) := by
    refine Finset.measurable_sum _ fun y _ => Complex.measurable_ofReal.comp ?_
    have hs_m : Measurable (fun c : ℝ => sn13S L y (c + c₀)) := sn13S_measurable L y c₀
    have hs_eq (c : ℝ) : s y (c + c₀) = sn13S L y (c + c₀) := rfl
    simp_rw [hs_eq]
    have hcos1 : Measurable (fun c : ℝ => Real.cos (sn13S L y (c + c₀) * Real.log n)) :=
      Real.measurable_cos.comp (hs_m.mul_const _)
    exact (measurable_const.mul (hcos1.sub_const _)).add measurable_const
  have hm_V0 (n : ℕ) : Measurable (fun c : ℝ => V 0 0 c n) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have h1 : Measurable (fun c : ℝ => d 0 i (c + 0) n) := hm_d0 i 0 n
    simp only [add_zero] at h1
    exact (h1.add (measurable_const.mul (hm_d0 i (1 / 2) n))).div_const 2
  let K₀ : ℝ := (W : ℝ) * ∑ y ∈ Γ, 4 * (sn13ZnM y : ℝ)
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hbd_V0 (c : ℝ) (n : ℕ) : ‖V 0 0 c n‖ ≤ K₀ := by
    have hbd_d (i : ℕ) (σ : ℝ) : ‖d 0 i σ n‖ ≤ ∑ y ∈ Γ, 4 * (sn13ZnM y : ℝ) := by
      calc
        ‖d 0 i σ n‖ ≤ ∑ y ∈ J i, ‖((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
            (Real.cos (s y σ * Real.log n) - Real.cos (y * Real.log n)) + 0 : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ y ∈ J i, 4 * (sn13ZnM y : ℝ) := by
            refine sum_le_sum fun y _ => ?_
            rw [add_zero, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
              abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), neg_neg, abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (Real.sqrt_nonneg _)]
            have hcos : |Real.cos (s y σ * Real.log n) - Real.cos (y * Real.log n)| ≤ 2 :=
              (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (s y σ * Real.log n), Real.abs_cos_le_one (y * Real.log n)])
            by_cases hn0 : Real.sqrt n = 0
            · simp [hn0]
            · have hn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr
                (by exact_mod_cast Nat.pos_of_ne_zero fun h => by simp [h] at hn0)
              calc
                2 * (sn13ZnM y : ℝ) / Real.sqrt n * |Real.cos (s y σ * Real.log n) - Real.cos (y * Real.log n)|
                    ≤ 2 * (sn13ZnM y : ℝ) / 1 * 2 :=
                      mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by norm_num) hn1) hcos
                        (abs_nonneg _) (by positivity)
                _ = 4 * (sn13ZnM y : ℝ) := by ring
        _ ≤ ∑ y ∈ Γ, 4 * (sn13ZnM y : ℝ) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            rw [show J i = Γ.filter (fun y => t i < y ∧ y ≤ t (i + 1)) from rfl]
            exact filter_subset _ _
    calc
      ‖V 0 0 c n‖ ≤ ∑ i ∈ range W, ‖P 0 0 i c n‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range W, (∑ y ∈ Γ, 4 * (sn13ZnM y : ℝ)) := by
          refine sum_le_sum fun i _ => ?_
          simp only [P, ↓reduceIte, one_mul, norm_div, Complex.norm_ofNat]
          linarith [norm_add_le (d 0 i c n) (d 0 i (c + 1 / 2) n), hbd_d i c, hbd_d i (c + 1 / 2)]
      _ = K₀ := by rw [sum_const, card_range, nsmul_eq_mul]
  -- Fourier coefficients Vhat k n
  let Vhat : ℤ → ℕ → ℂ := fun k n => ∫ c in Set.Icc (0 : ℝ) 1, V 0 0 c n * sn13E (-2 * Real.pi * (k : ℝ) * c)
  have hF_eq (n : ℕ) : F n = Vhat 0 n := by
    simp [F, Vhat, sn13E]
  have hG_eq (n : ℕ) : G n = Vhat 2 n := by
    simp only [G, H, Vhat, e, sn13E]
    refine setIntegral_congr_fun measurableSet_Icc fun c _ => ?_
    push_cast
    ring_nf
  have hInt_V0 (a b : ℝ) (n : ℕ) (k : ℤ) :
      IntervalIntegrable (fun c => V 0 0 c n * sn13E (-2 * Real.pi * (k : ℝ) * c)) volume a b := by
    have hm_prod : Measurable (fun c => V 0 0 c n * sn13E (-2 * Real.pi * (k : ℝ) * c)) :=
      (hm_V0 n).mul (by unfold sn13E; fun_prop)
    have hbd_all : ∀ c : ℝ, ‖V 0 0 c n * sn13E (-2 * Real.pi * (k : ℝ) * c)‖ ≤ K₀ := fun c => by
      rw [norm_mul, sn13En, mul_one]; exact hbd_V0 c n
    refine intervalIntegrable_iff.mpr ?_
    exact IntegrableOn.of_bound (measure_Ioc_lt_top) hm_prod.aestronglyMeasurable K₀
      (ae_of_all _ fun c => hbd_all c)
  have hVhat_odd (p : ℤ) (n : ℕ) : Vhat (2 * p + 1) n = 0 := by
    unfold Vhat
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hInt_V0 0 (1 / 2) n (2 * p + 1)) (hInt_V0 (1 / 2) 1 n (2 * p + 1))
    rw [← hsplit]
    have hshift : (∫ c in (1 / 2 : ℝ)..1, V 0 0 c n * sn13E (-2 * Real.pi * ((2 * p + 1 : ℤ) : ℝ) * c)) =
        -(∫ c in (0 : ℝ)..(1 / 2), V 0 0 c n * sn13E (-2 * Real.pi * ((2 * p + 1 : ℤ) : ℝ) * c)) := by
      have hsh := intervalIntegral.integral_comp_add_right
        (fun c => V 0 0 c n * sn13E (-2 * Real.pi * ((2 * p + 1 : ℤ) : ℝ) * c)) (1 / 2)
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      rw [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hsh
      rw [← hsh, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun c _ => ?_
      rw [hV_half_per c n]
      have he_neg : sn13E (-2 * Real.pi * ((2 * p + 1 : ℤ) : ℝ) * (c + 1 / 2)) =
          -sn13E (-2 * Real.pi * ((2 * p + 1 : ℤ) : ℝ) * c) := by
        unfold sn13E
        have hpi : sn13E (-((2 * p + 1 : ℤ) : ℝ) * Real.pi) = -1 := by
          unfold sn13E
          rw [show Complex.I * ((-((2 * p + 1 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) =
              Complex.I * ((((-2 * p : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) + (-(Real.pi * Complex.I)) by
            push_cast; ring]
          rw [Complex.exp_add,
            show Complex.I * ((((-2 * p : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) =
              ((-p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
          norm_num
        calc
          Complex.exp (Complex.I * ((-2 * Real.pi * ((2 * p + 1 : ℤ) : ℝ) * (c + 1 / 2) : ℝ) : ℂ))
              = Complex.exp (Complex.I * ((-2 * Real.pi * ((2 * p + 1 : ℤ) : ℝ) * c : ℝ) : ℂ)) *
                  sn13E (-((2 * p + 1 : ℤ) : ℝ) * Real.pi) := by
                unfold sn13E
                rw [← Complex.exp_add]
                congr 1; push_cast; ring
          _ = -Complex.exp (Complex.I * ((-2 * Real.pi * ((2 * p + 1 : ℤ) : ℝ) * c : ℝ) : ℂ)) := by
                rw [hpi]; ring
      rw [he_neg]; ring
    rw [hshift, add_neg_cancel]
  -- Exact formula for Vhat (2 * p) n for n ∈ I
  let u_fn : ℕ → ℝ := fun n => Real.pi * Real.log ((n : ℝ) / X) / L
  let α₀ : ℕ → ℝ := fun n => 1 + Real.sin (u_fn n) / (Real.pi + u_fn n)
  let αP : ℤ → ℝ → ℕ → ℝ := fun p σ n => Real.sin (u_fn n) / (Real.pi * (1 - 2 * σ * (p : ℝ)) + u_fn n)
  let f₀ : ℕ → ℂ := fun n =>
    (α₀ n : ℂ) * ∑ y ∈ Γ, ((sn13ZnM y : ℝ) : ℂ) * sn13E (y * L) * sn13P y ((n : ℝ) / X) / (Real.sqrt n : ℂ) +
    (α₀ n : ℂ) * ∑ y ∈ Γ, ((sn13ZnM y : ℝ) : ℂ) * sn13E (-y * L) * sn13P (-y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)
  let fP : ℤ → ℕ → ℂ := fun p n =>
    (αP p 1 n : ℂ) * ∑ y ∈ Γ, ((sn13ZnM y : ℝ) : ℂ) * sn13E ((1 - 2 * (p : ℝ)) * y * L) *
        sn13P y ((n : ℝ) / X) / (Real.sqrt n : ℂ) +
    (αP p (-1) n : ℂ) * ∑ y ∈ Γ, ((sn13ZnM y : ℝ) : ℂ) * sn13E ((-1 - 2 * (p : ℝ)) * y * L) *
        sn13P (-y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)
  have hu_half (n : ℕ) (hn : n ∈ I) : |u_fn n| ≤ Real.pi / 2 := by
    have hn' := (mem_Icc.mp (hIeq ▸ hn))
    have hXp : 0 < X := by dsimp [X]; linarith
    have hlog_bd : |Real.log ((n : ℝ) / X)| ≤ 2 * η := by
      have hn_lo : 1 - η ≤ (n : ℝ) / X := by
        rw [le_div_iff₀ hXp, mul_comm]; exact ha₀_ge.trans (Nat.cast_le.mpr hn'.1)
      have hn_hi : (n : ℝ) / X ≤ 1 + η := by
        rw [div_le_iff₀ hXp, mul_comm]; exact (Nat.cast_le.mpr hn'.2).trans hb₀_le
      have hpos : 0 < (n : ℝ) / X := lt_of_lt_of_le (by linarith [he1']) hn_lo
      rw [abs_le]
      constructor
      · have h1 := Real.one_sub_inv_le_log_of_pos hpos
        have hdiff : ((n : ℝ) / X)⁻¹ ≤ 1 + 2 * η := by rw [← one_div, div_le_iff₀ hpos]; nlinarith [he1']
        linarith
      · exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    have hLp : 0 < L := by linarith [hL4']
    unfold u_fn
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hLp]
    calc
      Real.pi * |Real.log ((n : ℝ) / X)| / L ≤ Real.pi * (2 * η) / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_bd Real.pi_pos.le) hLp.le
      _ ≤ Real.pi / 2 := by rw [div_le_iff₀ hLp]; nlinarith [Real.pi_pos, he1', hL4']
  have hVhat_even (p : ℤ) (n : ℕ) (hn : n ∈ I) :
      Vhat (2 * p) n = if p = 0 then f₀ n else fP p n := by
    have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (mem_Icc.mp (hIeq ▸ hn)).1
    have hInt_d_shift (y : ℝ) (c₀ : ℝ) :
        IntegrableOn (fun c : ℝ => ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
          (Real.cos (s y (c + c₀) * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) *
          sn13E (-4 * Real.pi * (p : ℝ) * c)) (Set.Icc 0 1) := by
      have hm_d_y : Measurable (fun c : ℝ => ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
          (Real.cos (s y (c + c₀) * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) *
          sn13E (-4 * Real.pi * (p : ℝ) * c)) := by
        have hs_m : Measurable (fun c : ℝ => sn13S L y (c + c₀)) := sn13S_measurable L y c₀
        have hs_eq (c : ℝ) : s y (c + c₀) = sn13S L y (c + c₀) := rfl
        simp_rw [hs_eq]
        exact (Complex.measurable_ofReal.comp (measurable_const.mul
          ((Real.measurable_cos.comp (hs_m.mul_const _)).sub_const _))).mul (by unfold sn13E; fun_prop)
      refine IntegrableOn.of_bound measure_Icc_lt_top hm_d_y.aestronglyMeasurable (4 * (sn13ZnM y : ℝ)) ?_
      filter_upwards with c
      rw [norm_mul, sn13En, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
        abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), neg_neg, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hcos : |Real.cos (s y (c + c₀) * Real.log n) - Real.cos (y * Real.log n)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (s y (c + c₀) * Real.log n), Real.abs_cos_le_one (y * Real.log n)])
      have hn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn_pos)
      calc
        2 * (sn13ZnM y : ℝ) / Real.sqrt n * |Real.cos (s y (c + c₀) * Real.log n) - Real.cos (y * Real.log n)|
            ≤ 2 * (sn13ZnM y : ℝ) / 1 * 2 :=
              mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by norm_num) hn1) hcos (abs_nonneg _) (by positivity)
        _ = 4 * (sn13ZnM y : ℝ) := by ring
    have hshift_eq (y : ℝ) :
        (∫ c in Set.Icc (0 : ℝ) 1,
          ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
            (Real.cos (s y (c + 1 / 2) * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) *
            sn13E (-4 * Real.pi * (p : ℝ) * c)) =
        (∫ c in Set.Icc (0 : ℝ) 1,
          ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
            (Real.cos (s y c * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) *
            sn13E (-4 * Real.pi * (p : ℝ) * c)) := by
      let ψ : ℝ → ℂ := fun c =>
        ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
          (Real.cos (s y c * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) *
          sn13E (-4 * Real.pi * (p : ℝ) * c)
      have hper : Function.Periodic ψ 1 := by
        intro c
        have hs1 : s y (c + 1) = s y c := hs_per y c
        have he1 : sn13E (-4 * Real.pi * (p : ℝ) * (c + 1)) = sn13E (-4 * Real.pi * (p : ℝ) * c) := by
          unfold sn13E
          rw [show Complex.I * ((-4 * Real.pi * (p : ℝ) * (c + 1) : ℝ) : ℂ) =
              Complex.I * ((-4 * Real.pi * (p : ℝ) * c : ℝ) : ℂ) + (((-2 * p : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
            push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        unfold ψ
        rw [hs1, he1]
      have hper_int := hper.intervalIntegral_add_eq (1 / 2) 0
      rw [zero_add] at hper_int
      have he_half (c : ℝ) : sn13E (-4 * Real.pi * (p : ℝ) * (c + 1 / 2)) = sn13E (-4 * Real.pi * (p : ℝ) * c) := by
        unfold sn13E
        rw [show Complex.I * ((-4 * Real.pi * (p : ℝ) * (c + 1 / 2) : ℝ) : ℂ) =
            Complex.I * ((-4 * Real.pi * (p : ℝ) * c : ℝ) : ℂ) + (((-p : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hcomp : (∫ c in (0 : ℝ)..1, ψ (c + 1 / 2)) = ∫ c in (1 / 2 : ℝ)..(1 / 2 + 1), ψ c := by
        simpa [zero_add, add_comm] using intervalIntegral.integral_comp_add_right ψ (1 / 2) (a := (0 : ℝ)) (b := (1 : ℝ))
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      calc
        ∫ c in (0 : ℝ)..1, ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
            (Real.cos (s y (c + 1 / 2) * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) *
            sn13E (-4 * Real.pi * (p : ℝ) * c)
            = ∫ c in (0 : ℝ)..1, ψ (c + 1 / 2) := by
              refine intervalIntegral.integral_congr fun c _ => ?_
              unfold ψ; rw [← he_half c]
        _ = ∫ c in (1 / 2 : ℝ)..(1 / 2 + 1), ψ c := hcomp
        _ = ∫ c in (0 : ℝ)..1, ψ c := hper_int
    have hV_int_rew : Vhat (2 * p) n =
        ∑ y ∈ Γ, ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n : ℝ) : ℂ) *
          ∫ c in Set.Icc (0 : ℝ) 1,
            ((Real.cos (s y c * Real.log n) - Real.cos (y * Real.log n) : ℝ) : ℂ) *
            sn13E (-4 * Real.pi * (p : ℝ) * c) := by
      unfold Vhat
      have heq_f : (fun c : ℝ => V 0 0 c n * sn13E (-2 * Real.pi * ((2 * p : ℤ) : ℝ) * c)) =
          fun c => ((1 / 2 : ℝ) : ℂ) *
            ((∑ y ∈ Γ, ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
                (Real.cos (s y c * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) *
                sn13E (-4 * Real.pi * (p : ℝ) * c)) +
             (∑ y ∈ Γ, ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
                (Real.cos (s y (c + 1 / 2) * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) *
                sn13E (-4 * Real.pi * (p : ℝ) * c))) := by
        funext c
        have he : sn13E (-2 * Real.pi * ((2 * p : ℤ) : ℝ) * c) = sn13E (-4 * Real.pi * (p : ℝ) * c) := by
          unfold sn13E; push_cast; ring_nf
        rw [hV_sum c n, mul_assoc, add_mul, sum_mul, sum_mul, he]
      have hInt0 (y : ℝ) := by simpa only [add_zero] using hInt_d_shift y 0
      rw [heq_f, integral_const_mul, integral_add (integrable_finsetSum Γ fun y _ => hInt0 y)
        (integrable_finsetSum Γ fun y _ => hInt_d_shift y (1 / 2)),
        integral_finsetSum Γ fun y _ => hInt0 y,
        integral_finsetSum Γ fun y _ => hInt_d_shift y (1 / 2)]
      have heq_terms : (∑ y ∈ Γ, ∫ c in Set.Icc (0 : ℝ) 1,
          ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
            (Real.cos (s y (c + 1 / 2) * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) *
            sn13E (-4 * Real.pi * (p : ℝ) * c)) =
          ∑ y ∈ Γ, ∫ c in Set.Icc (0 : ℝ) 1,
          ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n *
            (Real.cos (s y c * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ) *
            sn13E (-4 * Real.pi * (p : ℝ) * c) :=
        sum_congr rfl fun y _ => hshift_eq y
      rw [heq_terms, ← two_mul, ← mul_assoc, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by norm_num, one_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun c _ => ?_
      push_cast; ring
    rw [hV_int_rew]
    have hfour (y : ℝ) := sn13CosShiftFourier (y := y) (by linarith [hL4'] : 0 < L) n hn_pos X (by dsimp [X]; linarith) hLX p (hu_half n hn)
    dsimp only at hfour
    by_cases hp0 : p = 0
    · subst p
      rw [ite_eq_left rfl]
      have hterm (y : ℝ) :
          ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n : ℝ) : ℂ) *
            (∫ c in Set.Icc (0 : ℝ) 1,
              ((Real.cos (s y c * Real.log n) - Real.cos (y * Real.log n) : ℝ) : ℂ) *
              sn13E (-4 * Real.pi * ((0 : ℤ) : ℝ) * c)) =
          (α₀ n : ℂ) * (((sn13ZnM y : ℝ) : ℂ) * sn13E (y * L) * sn13P y ((n : ℝ) / X) / (Real.sqrt n : ℂ)) +
          (α₀ n : ℂ) * (((sn13ZnM y : ℝ) : ℂ) * sn13E (-y * L) * sn13P (-y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) := by
        rw [hfour y, ite_eq_left rfl]
        simp only [α₀, u_fn]
        push_cast
        ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum]
      rfl
    · rw [ite_eq_right hp0]
      have hterm (y : ℝ) :
          ((-2 * (sn13ZnM y : ℝ) / Real.sqrt n : ℝ) : ℂ) *
            (∫ c in Set.Icc (0 : ℝ) 1,
              ((Real.cos (s y c * Real.log n) - Real.cos (y * Real.log n) : ℝ) : ℂ) *
              sn13E (-4 * Real.pi * (p : ℝ) * c)) =
          (αP p 1 n : ℂ) * (((sn13ZnM y : ℝ) : ℂ) * sn13E ((1 - 2 * (p : ℝ)) * y * L) *
            sn13P y ((n : ℝ) / X) / (Real.sqrt n : ℂ)) +
          (αP p (-1) n : ℂ) * (((sn13ZnM y : ℝ) : ℂ) * sn13E ((-1 - 2 * (p : ℝ)) * y * L) *
            sn13P (-y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) := by
        rw [hfour y, ite_eq_right hp0]
        simp only [αP, u_fn, mul_one, mul_neg]
        push_cast
        ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum]
      rfl
  -- Weighted energy bounds on F = Vhat 0 and Vhat (2 * p)
  let Cm := 2 * C10 + 10 ^ 12
  have hCm_pos : 0 < Cm := by positivity
  have hVhat_energy (p : ℤ) :
      (∫ r in sn13I, ‖sn13Z I (fun n => (Λ n : ℂ) * Vhat (2 * p) n) r‖ ^ 2 * sn13W X r) ≤
        if p = 0 then (256 * Cm * (N : ℝ) * Real.log (N : ℝ) ^ 9)
        else (1600 * Cm * η ^ 2 / (L ^ 2 * (p : ℝ) ^ 2) * (N : ℝ) * Real.log (N : ℝ) ^ 9) := by
    have hZ_eq : sn13Z I (fun n => (Λ n : ℂ) * Vhat (2 * p) n) =
        sn13Z I (fun n => (Λ n : ℂ) * (if p = 0 then f₀ n else fP p n)) := by
      funext r
      unfold sn13Z
      refine sum_congr rfl fun n hn => ?_
      dsimp only
      rw [hVhat_even p n hn]
    rw [hZ_eq]
    by_cases hp0 : p = 0
    · subst p
      simp only [↓reduceIte]
      let g₁ : ℕ → ℂ := fun n =>
        (α₀ n : ℂ) * ∑ y ∈ Γ, ((sn13ZnM y : ℝ) : ℂ) * sn13E (y * L) * sn13P y ((n : ℝ) / X) / (Real.sqrt n : ℂ)
      let g₂ : ℕ → ℂ := fun n =>
        (α₀ n : ℂ) * ∑ y ∈ Γ, ((sn13ZnM y : ℝ) : ℂ) * sn13E (-y * L) * sn13P (-y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)
      have hvar0 : |α₀ b₀| + ∑ j ∈ Ico a₀ b₀, |α₀ j - α₀ (j + 1)| ≤ 8 :=
        sn13Alpha0Var hx hL4 hLX he0 he1 ha₀_ge hab₀ hb₀_le
      have hE1 := sn13TermEnergy Conjectures.Goldbach.ZetaZeroCountExplicit rh Γ hC10 hSN10
        hN200 hXeq ha hla hAB hBN_sqrt he0 he1 hηX hg hcap_sqrt I rfl a₀ b₀ hIeq ha₀_ge hab₀ hb₀_le
        (fun y => ((sn13ZnM y : ℝ) : ℂ) * sn13E (y * L))
        (fun y _ => by rw [norm_mul, sn13En, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)])
        1 (Or.inl rfl) α₀ hvar0
      have hE2 := sn13TermEnergy Conjectures.Goldbach.ZetaZeroCountExplicit rh Γ hC10 hSN10
        hN200 hXeq ha hla hAB hBN_sqrt he0 he1 hηX hg hcap_sqrt I rfl a₀ b₀ hIeq ha₀_ge hab₀ hb₀_le
        (fun y => ((sn13ZnM y : ℝ) : ℂ) * sn13E (-y * L))
        (fun y _ => by rw [norm_mul, sn13En, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)])
        (-1) (Or.inr rfl) α₀ hvar0
      dsimp only at hE1 hE2
      have h1 : ∀ r, sn13Z I (fun n => (Λ n : ℂ) * f₀ n) r =
          sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r + sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r := by
        intro r
        unfold sn13Z f₀ g₁ g₂
        rw [← sum_add_distrib]
        exact sum_congr rfl fun n _ => by ring
      simp_rw [h1]
      have hZc1 : Continuous (sn13Z I (fun n => (Λ n : ℂ) * g₁ n)) := sn13Zc _ _
      have hZc2 : Continuous (sn13Z I (fun n => (Λ n : ℂ) * g₂ n)) := sn13Zc _ _
      have hintL := sn13Wint hx (fun r => sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r +
        sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r) (hZc1.add hZc2)
      have hintR1 := (sn13Wint hx _ hZc1).const_mul 2
      have hintR2 := (sn13Wint hx _ hZc2).const_mul 2
      refine (integral_mono hintL (hintR1.add hintR2) fun r => ?_).trans ?_
      · have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r) (sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r)) 2
        have htri : ‖sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r + sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r‖ ^ 2 ≤
            2 * ‖sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r‖ ^ 2 + 2 * ‖sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r‖ ^ 2 := by
          nlinarith [sq_nonneg (‖sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r‖ - ‖sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r‖)]
        simp only [Pi.add_apply]
        exact (mul_le_mul_of_nonneg_right htri (sn13W0 hx r).1).trans_eq (by ring)
      simp only [Pi.add_apply]
      rw [integral_add hintR1 hintR2, integral_const_mul, integral_const_mul]
      have he1' : (∫ r in sn13I, ‖sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r‖ ^ 2 * sn13W X r) ≤
          Cm * 64 * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by
        simpa only [g₁, one_mul, Cm, show (8 : ℝ) ^ 2 = 64 by norm_num] using hE1
      have he2' : (∫ r in sn13I, ‖sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r‖ ^ 2 * sn13W X r) ≤
          Cm * 64 * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by
        simpa only [g₂, neg_mul, one_mul, Cm, show (8 : ℝ) ^ 2 = 64 by norm_num] using hE2
      dsimp only [X] at he1' he2'
      linarith
    · simp only [hp0, ↓reduceIte]
      let g₁ : ℕ → ℂ := fun n =>
        (αP p 1 n : ℂ) * ∑ y ∈ Γ, ((sn13ZnM y : ℝ) : ℂ) * sn13E ((1 - 2 * (p : ℝ)) * y * L) *
          sn13P y ((n : ℝ) / X) / (Real.sqrt n : ℂ)
      let g₂ : ℕ → ℂ := fun n =>
        (αP p (-1) n : ℂ) * ∑ y ∈ Γ, ((sn13ZnM y : ℝ) : ℂ) * sn13E ((-1 - 2 * (p : ℝ)) * y * L) *
          sn13P (-y) ((n : ℝ) / X) / (Real.sqrt n : ℂ)
      have hvar1 := sn13AlphaPVar p hp0 1 (Or.inl rfl) hx hL4 hLX he0 he1 ha₀_ge hab₀ hb₀_le
      have hvar2 := sn13AlphaPVar p hp0 (-1) (Or.inr rfl) hx hL4 hLX he0 he1 ha₀_ge hab₀ hb₀_le
      dsimp only at hvar1 hvar2
      have hE1 := sn13TermEnergy Conjectures.Goldbach.ZetaZeroCountExplicit rh Γ hC10 hSN10
        hN200 hXeq ha hla hAB hBN_sqrt he0 he1 hηX hg hcap_sqrt I rfl a₀ b₀ hIeq ha₀_ge hab₀ hb₀_le
        (fun y => ((sn13ZnM y : ℝ) : ℂ) * sn13E ((1 - 2 * (p : ℝ)) * y * L))
        (fun y _ => by rw [norm_mul, sn13En, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)])
        1 (Or.inl rfl) (αP p 1) hvar1
      have hE2 := sn13TermEnergy Conjectures.Goldbach.ZetaZeroCountExplicit rh Γ hC10 hSN10
        hN200 hXeq ha hla hAB hBN_sqrt he0 he1 hηX hg hcap_sqrt I rfl a₀ b₀ hIeq ha₀_ge hab₀ hb₀_le
        (fun y => ((sn13ZnM y : ℝ) : ℂ) * sn13E ((-1 - 2 * (p : ℝ)) * y * L))
        (fun y _ => by rw [norm_mul, sn13En, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)])
        (-1) (Or.inr rfl) (αP p (-1)) hvar2
      dsimp only at hE1 hE2
      have h1 : ∀ r, sn13Z I (fun n => (Λ n : ℂ) * fP p n) r =
          sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r + sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r := by
        intro r
        unfold sn13Z fP g₁ g₂
        rw [← sum_add_distrib]
        exact sum_congr rfl fun n _ => by ring
      simp_rw [h1]
      have hZc1 : Continuous (sn13Z I (fun n => (Λ n : ℂ) * g₁ n)) := sn13Zc _ _
      have hZc2 : Continuous (sn13Z I (fun n => (Λ n : ℂ) * g₂ n)) := sn13Zc _ _
      have hintL := sn13Wint hx (fun r => sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r +
        sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r) (hZc1.add hZc2)
      have hintR1 := (sn13Wint hx _ hZc1).const_mul 2
      have hintR2 := (sn13Wint hx _ hZc2).const_mul 2
      refine (integral_mono hintL (hintR1.add hintR2) fun r => ?_).trans ?_
      · have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r) (sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r)) 2
        have htri : ‖sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r + sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r‖ ^ 2 ≤
            2 * ‖sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r‖ ^ 2 + 2 * ‖sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r‖ ^ 2 := by
          nlinarith [sq_nonneg (‖sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r‖ - ‖sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r‖)]
        simp only [Pi.add_apply]
        exact (mul_le_mul_of_nonneg_right htri (sn13W0 hx r).1).trans_eq (by ring)
      simp only [Pi.add_apply]
      rw [integral_add hintR1 hintR2, integral_const_mul, integral_const_mul]
      have hM_sq : (20 * η / (L * |(p : ℝ)|)) ^ 2 = 400 * η ^ 2 / (L ^ 2 * (p : ℝ) ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, sq_abs]
        ring
      have he1' : (∫ r in sn13I, ‖sn13Z I (fun n => (Λ n : ℂ) * g₁ n) r‖ ^ 2 * sn13W X r) ≤
          Cm * (400 * η ^ 2 / (L ^ 2 * (p : ℝ) ^ 2)) * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by
        rw [← hM_sq]
        simpa only [g₁, one_mul, Cm] using hE1
      have he2' : (∫ r in sn13I, ‖sn13Z I (fun n => (Λ n : ℂ) * g₂ n) r‖ ^ 2 * sn13W X r) ≤
          Cm * (400 * η ^ 2 / (L ^ 2 * (p : ℝ) ^ 2)) * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by
        rw [← hM_sq]
        simpa only [g₂, neg_mul, one_mul, Cm] using hE2
      dsimp only [X] at he1' he2'
      have he_comb : 2 * (Cm * (400 * η ^ 2 / (L ^ 2 * (p : ℝ) ^ 2)) * (N : ℝ) * Real.log (N : ℝ) ^ 9) +
          2 * (Cm * (400 * η ^ 2 / (L ^ 2 * (p : ℝ) ^ 2)) * (N : ℝ) * Real.log (N : ℝ) ^ 9) =
          1600 * Cm * η ^ 2 / (L ^ 2 * (p : ℝ) ^ 2) * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by ring
      linarith
  -- Bound on ‖D (Vhat (2 * p)) (Vhat (2 * (1 - p)))‖
  let S_N : ℝ := Real.sqrt (Cm * (N : ℝ) * Real.log (N : ℝ) ^ 9)
  have hS_pos : 0 < S_N := by unfold S_N; positivity
  have hD_even_bd (p : ℤ) :
      ‖D (Vhat (2 * p)) (Vhat (2 - 2 * p))‖ ≤
        if p = 0 ∨ p = 1 then 1920 * Cm * η * (N : ℝ) * Real.log (N : ℝ) ^ 9 / L
        else 4800 * Cm * η ^ 2 / (L ^ 2 * (|(p : ℝ)| * |(1 - p : ℝ)|)) * (N : ℝ) * Real.log (N : ℝ) ^ 9 := by
    have hD_rew : D (Vhat (2 * p)) (Vhat (2 - 2 * p)) = sn13D I N (Vhat (2 * p)) (Vhat (2 - 2 * p)) := rfl
    rw [hD_rew, show 2 - 2 * p = 2 * (1 - p) by ring]
    have hsq_S : S_N ^ 2 = Cm * (N : ℝ) * Real.log (N : ℝ) ^ 9 := Real.sq_sqrt (by positivity)
    by_cases hp01 : p = 0 ∨ p = 1
    · rw [ite_eq_left hp01]
      rcases hp01 with rfl | rfl
      · have hE0 := hVhat_energy 0
        have hE1 := hVhat_energy 1
        rw [ite_eq_left rfl] at hE0
        rw [ite_eq_right (by norm_num : (1 : ℤ) ≠ 0)] at hE1
        have h1 : (∫ r in sn13I, ‖sn13Z I (fun n => (Λ n : ℂ) * Vhat (2 * 0) n) r‖ ^ 2 * sn13W X r) ≤
            (16 * S_N) ^ 2 := by
          refine hE0.trans_eq ?_
          rw [mul_pow, hsq_S]; ring
        have h2 : (∫ r in sn13I, ‖sn13Z I (fun n => (Λ n : ℂ) * Vhat (2 * (1 - 0)) n) r‖ ^ 2 * sn13W X r) ≤
            (40 * S_N * η / L) ^ 2 := by
          rw [sub_zero]
          refine hE1.trans_eq ?_
          rw [div_pow, mul_pow, mul_pow, hsq_S]; simp; ring
        have hbd := sn13D_le_of_energy hN200 hXeq I (Vhat (2 * 0)) (Vhat (2 * (1 - 0)))
          (by positivity) (by positivity) h1 h2
        have hmul_eq : 3 * (16 * S_N) * (40 * S_N * η / L) = 1920 * S_N ^ 2 * η / L := by ring
        rw [hmul_eq, hsq_S] at hbd
        exact hbd.trans_eq (by ring)
      · have hE1 := hVhat_energy 1
        have hE0 := hVhat_energy 0
        rw [ite_eq_right (by norm_num : (1 : ℤ) ≠ 0)] at hE1
        rw [ite_eq_left rfl] at hE0
        have h1 : (∫ r in sn13I, ‖sn13Z I (fun n => (Λ n : ℂ) * Vhat (2 * 1) n) r‖ ^ 2 * sn13W X r) ≤
            (40 * S_N * η / L) ^ 2 := by
          refine hE1.trans_eq ?_
          rw [div_pow, mul_pow, mul_pow, hsq_S]; simp; ring
        have h2 : (∫ r in sn13I, ‖sn13Z I (fun n => (Λ n : ℂ) * Vhat (2 * (1 - 1)) n) r‖ ^ 2 * sn13W X r) ≤
            (16 * S_N) ^ 2 := by
          rw [sub_self]
          refine hE0.trans_eq ?_
          rw [mul_pow, hsq_S]; ring
        have hbd := sn13D_le_of_energy hN200 hXeq I (Vhat (2 * 1)) (Vhat (2 * (1 - 1)))
          (by positivity) (by positivity) h1 h2
        have hmul_eq : 3 * (40 * S_N * η / L) * (16 * S_N) = 1920 * S_N ^ 2 * η / L := by ring
        rw [hmul_eq, hsq_S] at hbd
        exact hbd.trans_eq (by ring)
    · rw [ite_eq_right hp01]
      have hp0 : p ≠ 0 := fun h => hp01 (Or.inl h)
      have h1p0 : 1 - p ≠ 0 := fun h => hp01 (Or.inr (by omega))
      have hEp := hVhat_energy p
      have hE1p := hVhat_energy (1 - p)
      rw [ite_eq_right hp0] at hEp
      rw [ite_eq_right h1p0] at hE1p
      have h1 : (∫ r in sn13I, ‖sn13Z I (fun n => (Λ n : ℂ) * Vhat (2 * p) n) r‖ ^ 2 * sn13W X r) ≤
          (40 * S_N * η / (L * |(p : ℝ)|)) ^ 2 := by
        refine hEp.trans_eq ?_
        rw [div_pow, mul_pow, mul_pow, mul_pow, sq_abs, hsq_S]; ring
      have h2 : (∫ r in sn13I, ‖sn13Z I (fun n => (Λ n : ℂ) * Vhat (2 * (1 - p)) n) r‖ ^ 2 * sn13W X r) ≤
          (40 * S_N * η / (L * |(1 - p : ℝ)|)) ^ 2 := by
        refine hE1p.trans_eq ?_
        rw [div_pow, mul_pow, mul_pow, mul_pow, sq_abs, hsq_S]
        push_cast; ring
      have hp_pos : 0 < |(p : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hp0)
      have h1p_pos : 0 < |(1 - p : ℝ)| := abs_pos.mpr (by exact_mod_cast h1p0)
      have hbd := sn13D_le_of_energy hN200 hXeq I (Vhat (2 * p)) (Vhat (2 * (1 - p)))
        (by positivity) (by positivity) h1 h2
      refine hbd.trans_eq ?_
      have hLne : L ≠ 0 := by linarith
      field_simp [hLne, hp_pos.ne', h1p_pos.ne']
      rw [hsq_S]
      ring
  have hF_fun : F = Vhat 0 := funext hF_eq
  have hG_fun : G = Vhat 2 := funext hG_eq
  have hY_eq' : Y = 2 * sn13D I N (Vhat 0) (Vhat 2) := by
    simp only [Y, hF_fun, hG_fun]; rfl
  have hH_eq : H (fun c => D (V 0 0 c) (V 0 0 c)) =
      ∫ c in Set.Icc (0 : ℝ) 1, sn13D I N (V 0 0 c) (V 0 0 c) * sn13E (-4 * Real.pi * c) := rfl
  have hε_cm : 10000 * Cm * η * Real.log (N : ℝ) ^ 6 ≤ ε / 2 := by
    simpa [Cm] using hε'
  rw [hY_eq', hH_eq]
  exact sn13ParsevalTailBound I N (V 0 0) Vhat (fun _ _ => rfl) hm_V0 hK₀_nn hbd_V0 hVhat_odd
    hD_even_bd hCm_pos hL4 hlN he0 he1 hε_cm

