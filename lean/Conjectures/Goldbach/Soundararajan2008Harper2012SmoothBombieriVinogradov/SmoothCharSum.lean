import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov.SmoothEuler
import Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov.ContourHelpers
import Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov.SmoothLindelof

namespace SoundararajanHarperBV

open Complex Filter MeasureTheory
open scoped BigOperators Classical Topology

private lemma norm_seg_inv_sq_le {g : ℝ → ℂ} {T M A : ℝ}
    (hT : 0 < T) (hM : T ≤ M) (hA : 0 ≤ A)
    (hgb : ∀ t ∈ Set.Icc T M, ‖g t‖ ≤ A / t ^ 2) :
    ‖∫ t in T..M, g t‖ ≤ A / T := by
  have hcont : ContinuousOn (fun t : ℝ => A * t ^ (-2 : ℝ)) (Set.uIcc T M) := by
    rw [Set.uIcc_of_le hM]
    refine continuousOn_const.mul ?_
    intro t ht
    exact (Real.continuousAt_rpow_const t (-2 : ℝ) (Or.inl (lt_of_lt_of_le hT ht.1).ne')).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => A * t ^ (-2 : ℝ)) volume T M :=
    hcont.intervalIntegrable
  have hle : ∀ᵐ t ∂volume, t ∈ Set.Ioc T M → ‖g t‖ ≤ A * t ^ (-2 : ℝ) := by
    filter_upwards with t ht
    have htpos : 0 < t := lt_of_lt_of_le hT ht.1.le
    have h1 := hgb t ⟨ht.1.le, ht.2⟩
    have hpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [Real.rpow_neg htpos.le, Real.rpow_two]
    rw [hpow, ← div_eq_mul_inv]
    exact h1
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hM hle hint
  have hzero_not_mem : (0 : ℝ) ∉ Set.uIcc T M := by
    rw [Set.uIcc_of_le hM]
    intro h0
    linarith [h0.1]
  have hrpow : ∫ t in T..M, t ^ (-2 : ℝ) = (M ^ ((-2 : ℝ) + 1) - T ^ ((-2 : ℝ) + 1)) / ((-2 : ℝ) + 1) :=
    integral_rpow (Or.inr ⟨by norm_num, hzero_not_mem⟩)
  have hval : ∫ t in T..M, A * t ^ (-2 : ℝ) = A * (T⁻¹ - M⁻¹) := by
    rw [intervalIntegral.integral_const_mul, hrpow]
    have hm1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [hm1, Real.rpow_neg_one, Real.rpow_neg_one]
    ring
  rw [hval] at hnorm
  have hMpos : 0 < M := lt_of_lt_of_le hT hM
  have hsub : T⁻¹ - M⁻¹ ≤ T⁻¹ := by
    have : 0 ≤ M⁻¹ := inv_nonneg.mpr hMpos.le
    linarith
  calc ‖∫ t in T..M, g t‖ ≤ A * (T⁻¹ - M⁻¹) := hnorm
    _ ≤ A * T⁻¹ := mul_le_mul_of_nonneg_left hsub hA
    _ = A / T := by rw [div_eq_mul_inv]

private lemma norm_full_sub_trunc_le_of_inv_sq {F : ℝ → ℂ} (hF : Integrable F)
    {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    (hbound : ∀ t : ℝ, T ≤ |t| → ‖F t‖ ≤ A / t ^ 2) :
    ‖(∫ t : ℝ, F t) - (∫ t in (-T)..T, F t)‖ ≤ 2 * A / T := by
  have hlim : Tendsto (fun M : ℝ => ‖(∫ t in (-M)..M, F t) - (∫ t in (-T)..T, F t)‖)
      atTop (𝓝 ‖(∫ t : ℝ, F t) - (∫ t in (-T)..T, F t)‖) :=
    ((MeasureTheory.intervalIntegral_tendsto_integral hF tendsto_neg_atTop_atBot tendsto_id).sub_const _).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop T] with M hM
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (a := -M) (b := -T)) (hF.intervalIntegrable (a := -T) (b := T))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (a := -M) (b := T)) (hF.intervalIntegrable (a := T) (b := M))
  have hdiff : (∫ t in (-M)..M, F t) - (∫ t in (-T)..T, F t) =
      (∫ t in (-M)..(-T), F t) + (∫ t in T..M, F t) := by
    rw [← h2, ← h1]; ring
  rw [hdiff]
  have hpos : ‖∫ t in T..M, F t‖ ≤ A / T :=
    norm_seg_inv_sq_le hT hM hA fun t ht => by
      have htpos : 0 < t := lt_of_lt_of_le hT ht.1
      exact hbound t (by rw [abs_of_pos htpos]; exact ht.1)
  have hneg_eq : (∫ t in (-M)..(-T), F t) = ∫ t in T..M, F (-t) :=
    (intervalIntegral.integral_comp_neg (a := T) (b := M) (f := F)).symm
  have hneg : ‖∫ t in (-M)..(-T), F t‖ ≤ A / T := by
    rw [hneg_eq]
    refine norm_seg_inv_sq_le hT hM hA fun t ht => ?_
    have htpos : 0 < t := lt_of_lt_of_le hT ht.1
    have h := hbound (-t) (by rw [abs_neg, abs_of_pos htpos]; exact ht.1)
    simpa [neg_sq] using h
  calc ‖(∫ t in (-M)..(-T), F t) + (∫ t in T..M, F t)‖
      ≤ ‖∫ t in (-M)..(-T), F t‖ + ‖∫ t in T..M, F t‖ := norm_add_le _ _
    _ ≤ A / T + A / T := add_le_add hneg hpos
    _ = 2 * A / T := by ring

private lemma norm_rpow_seg_le {g : ℝ → ℂ} {h T A η' : ℝ}
    (hh : 0 < h) (hT : h ≤ T) (hA : 0 ≤ A) (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 2)
    (hgb : ∀ t ∈ Set.Icc h T, ‖g t‖ ≤ A * t ^ (η' - 2)) :
    ‖∫ t in h..T, g t‖ ≤ 2 * A * h ^ (η' - 1) := by
  have hcont : ContinuousOn (fun t : ℝ => A * t ^ (η' - 2)) (Set.uIcc h T) := by
    rw [Set.uIcc_of_le hT]
    refine continuousOn_const.mul ?_
    intro t ht
    exact (Real.continuousAt_rpow_const t (η' - 2) (Or.inl (lt_of_lt_of_le hh ht.1).ne')).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => A * t ^ (η' - 2)) volume h T :=
    hcont.intervalIntegrable
  have hle : ∀ᵐ t ∂volume, t ∈ Set.Ioc h T → ‖g t‖ ≤ A * t ^ (η' - 2) := by
    filter_upwards with t ht
    exact hgb t ⟨ht.1.le, ht.2⟩
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hT hle hint
  have hzero_not_mem : (0 : ℝ) ∉ Set.uIcc h T := by
    rw [Set.uIcc_of_le hT]
    intro h0
    linarith [h0.1]
  have hrpow : ∫ t in h..T, t ^ (η' - 2) = (T ^ (η' - 2 + 1) - h ^ (η' - 2 + 1)) / (η' - 2 + 1) :=
    integral_rpow (Or.inr ⟨by linarith, hzero_not_mem⟩)
  have hval : ∫ t in h..T, A * t ^ (η' - 2) = A * ((h ^ (η' - 1) - T ^ (η' - 1)) / (1 - η')) := by
    rw [intervalIntegral.integral_const_mul, hrpow]
    have he1 : η' - 2 + 1 = η' - 1 := by ring
    rw [he1]
    have hne : 1 - η' ≠ 0 := by linarith
    have hne' : η' - 1 ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  rw [hval] at hnorm
  have hTpow_nn : 0 ≤ T ^ (η' - 1) := Real.rpow_nonneg (le_trans hh.le hT) _
  have h1m : 1 / 2 ≤ 1 - η' := by linarith
  have h1m_pos : 0 < 1 - η' := by linarith
  have hfrac : (h ^ (η' - 1) - T ^ (η' - 1)) / (1 - η') ≤ 2 * h ^ (η' - 1) := by
    rw [div_le_iff₀ h1m_pos]
    have hhpow_nn : 0 ≤ h ^ (η' - 1) := Real.rpow_nonneg hh.le _
    nlinarith
  calc ‖∫ t in h..T, g t‖ ≤ A * ((h ^ (η' - 1) - T ^ (η' - 1)) / (1 - η')) := hnorm
    _ ≤ A * (2 * h ^ (η' - 1)) := mul_le_mul_of_nonneg_left hfrac hA
    _ = 2 * A * h ^ (η' - 1) := by ring

private lemma norm_inv_seg_le {g : ℝ → ℂ} {h A : ℝ}
    (hh : 1 ≤ h) (_hA : 0 ≤ A)
    (hgb : ∀ t ∈ Set.Icc (1 : ℝ) h, ‖g t‖ ≤ A / t) :
    ‖∫ t in (1 : ℝ)..h, g t‖ ≤ A * Real.log h := by
  have hcont : ContinuousOn (fun t : ℝ => A * t⁻¹) (Set.uIcc 1 h) := by
    rw [Set.uIcc_of_le hh]
    refine continuousOn_const.mul ?_
    intro t ht
    exact (continuousAt_inv₀ (by linarith [ht.1] : t ≠ 0)).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => A * t⁻¹) volume 1 h := hcont.intervalIntegrable
  have hle : ∀ᵐ t ∂volume, t ∈ Set.Ioc (1 : ℝ) h → ‖g t‖ ≤ A * t⁻¹ := by
    filter_upwards with t ht
    rw [← div_eq_mul_inv]
    exact hgb t ⟨ht.1.le, ht.2⟩
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hh hle hint
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) (by linarith),
    div_one] at hnorm
  exact hnorm

private lemma abs_im_le_norm_shift (σ t : ℝ) : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
  have h := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I)
  simpa using h

private lemma abs_im_le_norm_shift_add_one (σ t : ℝ) : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
  have h := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I + 1)
  simpa using h

private lemma re_le_norm_shift (σ t : ℝ) : |σ| ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
  have h := Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * I)
  simpa using h

private lemma norm_left_vertical_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N Y : ℕ) (σ₀ η' C_L : ℝ)
    (hN16 : 16 ≤ N) (hqN : q ≤ N)
    (hσ1 : 1 / 2 ≤ σ₀) (hσ2 : σ₀ ≤ 1)
    (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 16) (hCL : 0 < C_L)
    (hL : ∀ t : ℝ, |t| ≤ (N : ℝ) ^ (3 : ℕ) →
      ‖smoothL χ Y ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ C_L * ((q : ℝ) * (2 + |t|)) ^ η') :
    ‖∫ t in (-((N : ℝ) ^ (3 : ℕ)))..((N : ℝ) ^ (3 : ℕ)),
        smoothL χ Y ((σ₀ : ℂ) + (t : ℂ) * I) *
          GoldbachSmoothing.kernel (N : ℝ) (Real.sqrt (N : ℝ)) ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
      132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by
  set h : ℝ := Real.sqrt (N : ℝ) with hh_def
  set T : ℝ := (N : ℝ) ^ (3 : ℕ) with hT_def
  set F : ℝ → ℂ := fun t =>
    smoothL χ Y ((σ₀ : ℂ) + (t : ℂ) * I) *
      GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + (t : ℂ) * I) with hF_def
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hqR : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hN_pos
  have hh4 : 4 ≤ h := by
    rw [hh_def, show (4 : ℝ) = Real.sqrt 16 by norm_num]
    exact Real.sqrt_le_sqrt hN16R
  have hh1 : 1 ≤ h := by linarith
  have hh_le_N : h ≤ (N : ℝ) := by
    rw [hh_def]
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq hN_pos.le
  have hNh : (N : ℝ) + h ≤ 2 * (N : ℝ) := by linarith
  have hN_le_T : (N : ℝ) ≤ T := by
    rw [hT_def]
    nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have hh_le_T : h ≤ T := le_trans hh_le_N hN_le_T
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlog1 : 1 ≤ Real.log (N : ℝ) + 1 := by linarith
  have h3pow : (3 : ℝ) ^ η' ≤ 3 := by
    calc (3 : ℝ) ^ η' ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 3 := Real.rpow_one 3
  have h2powσ : (2 : ℝ) ^ σ₀ ≤ 2 := by
    calc (2 : ℝ) ^ σ₀ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ2
      _ = 2 := Real.rpow_one 2
  have h2powσ1 : (2 : ℝ) ^ (σ₀ + 1) ≤ 4 := by
    calc (2 : ℝ) ^ (σ₀ + 1) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hF_cont : Continuous F := by
    have hline : Continuous (fun t : ℝ => (σ₀ : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have hre : ∀ t : ℝ, 0 < ((σ₀ : ℂ) + (t : ℂ) * I).re := fun t => by simp; linarith
    have h1 : Continuous (fun t : ℝ => smoothL χ Y ((σ₀ : ℂ) + (t : ℂ) * I)) :=
      (smoothL_continuousOn χ Y).comp_continuous hline hre
    have h2 : Continuous (fun t : ℝ => GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + (t : ℂ) * I)) :=
      (GoldbachSmoothing.kernel_analytic hN_pos hh_pos).continuousOn.comp_continuous hline hre
    exact h1.mul h2
  have hint : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hF_cont.intervalIntegrable a b
  have hsplit : (∫ t in (-T)..T, F t) =
      (∫ t in (-T)..(-h), F t) + (∫ t in (-h)..(-1), F t) + (∫ t in (-1 : ℝ)..1, F t) +
      (∫ t in (1 : ℝ)..h, F t) + (∫ t in h..T, F t) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) (-h)) (hint (-h) (-1))
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) (-1)) (hint (-1) 1)
    have s3 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) 1) (hint 1 h)
    have s4 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) h) (hint h T)
    rw [← s4, ← s3, ← s2, ← s1]
  have hmid : ‖∫ t in (-1 : ℝ)..1, F t‖ ≤
      24 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by
    have hb : ∀ t ∈ Set.uIoc (-1 : ℝ) 1, ‖F t‖ ≤ 12 * C_L * (N : ℝ) ^ (σ₀ + η') := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have htT : |t| ≤ T := le_trans ht1 (by linarith)
      have hL1 := hL t htT
      have hq3 : (q : ℝ) * (2 + |t|) ≤ 3 * (N : ℝ) := by nlinarith
      have hL2 : ‖smoothL χ Y ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ 3 * C_L * (N : ℝ) ^ η' := by
        calc ‖smoothL χ Y ((σ₀ : ℂ) + (t : ℂ) * I)‖
            ≤ C_L * ((q : ℝ) * (2 + |t|)) ^ η' := hL1
          _ ≤ C_L * (3 * (N : ℝ)) ^ η' := by gcongr
          _ = C_L * ((3 : ℝ) ^ η' * (N : ℝ) ^ η') := by
              rw [Real.mul_rpow (by norm_num) hN_pos.le]
          _ ≤ C_L * (3 * (N : ℝ) ^ η') := by
              gcongr
          _ = 3 * C_L * (N : ℝ) ^ η' := by ring
      have hK1 := GoldbachSmoothing.norm_kernel_le hN_pos hh_pos
        (s := (σ₀ : ℂ) + (t : ℂ) * I) (by simp; linarith)
      have hre_eq : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
      rw [hre_eq] at hK1
      have hnorm_ge : 1 / 2 ≤ ‖(σ₀ : ℂ) + (t : ℂ) * I‖ := by
        have := re_le_norm_shift σ₀ t
        rw [abs_of_pos (by linarith)] at this
        linarith
      have hK2 : ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ 4 * (N : ℝ) ^ σ₀ := by
        calc ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + (t : ℂ) * I)‖
            ≤ ((N : ℝ) + h) ^ σ₀ / ‖(σ₀ : ℂ) + (t : ℂ) * I‖ := hK1
          _ ≤ (2 * (N : ℝ)) ^ σ₀ / (1 / 2) := by
              apply div_le_div₀ (by positivity)
              · exact Real.rpow_le_rpow (by positivity) hNh (by linarith)
              · norm_num
              · exact hnorm_ge
          _ = 2 * ((2 : ℝ) ^ σ₀ * (N : ℝ) ^ σ₀) := by
              rw [Real.mul_rpow (by norm_num) hN_pos.le]; ring
          _ ≤ 2 * (2 * (N : ℝ) ^ σ₀) := by gcongr
          _ = 4 * (N : ℝ) ^ σ₀ := by ring
      rw [hF_def, norm_mul]
      calc ‖smoothL χ Y ((σ₀ : ℂ) + (t : ℂ) * I)‖ *
            ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + (t : ℂ) * I)‖
          ≤ (3 * C_L * (N : ℝ) ^ η') * (4 * (N : ℝ) ^ σ₀) :=
            mul_le_mul hL2 hK2 (norm_nonneg _) (by positivity)
        _ = 12 * C_L * ((N : ℝ) ^ σ₀ * (N : ℝ) ^ η') := by ring
        _ = 12 * C_L * (N : ℝ) ^ (σ₀ + η') := by rw [← Real.rpow_add hN_pos]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hi
    have hpow : (N : ℝ) ^ (σ₀ + η') ≤ (N : ℝ) ^ (σ₀ + 3 / 2 * η') :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc ‖∫ t in (-1 : ℝ)..1, F t‖ ≤ 12 * C_L * (N : ℝ) ^ (σ₀ + η') * 2 := hi
      _ = 24 * C_L * (N : ℝ) ^ (σ₀ + η') * 1 := by ring
      _ ≤ 24 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by
          gcongr
  have hlog_piece : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ t in (1 : ℝ)..h, F (sgn * t)‖ ≤
        6 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by
    intro sgn hsgn
    have hseg := norm_inv_seg_le (g := fun t => F (sgn * t)) (h := h)
      (A := 6 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η')) hh1 (by positivity) (fun t ht => ?_)
    · have hlogh : Real.log h ≤ Real.log (N : ℝ) + 1 := by
        have := Real.log_le_log hh_pos hh_le_N
        linarith
      calc ‖∫ t in (1 : ℝ)..h, F (sgn * t)‖
          ≤ 6 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * Real.log h := hseg
        _ ≤ 6 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by gcongr
    · have htpos : 0 < t := by linarith [ht.1]
      have habs : |sgn * t| = t := by rw [abs_mul, hsgn, one_mul, abs_of_pos htpos]
      have htT : |sgn * t| ≤ T := by rw [habs]; exact le_trans ht.2 hh_le_T
      have hL1 := hL (sgn * t) htT
      rw [habs] at hL1
      have hNh_eq : (N : ℝ) * h = (N : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [hh_def, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hN_pos.le (by norm_num)]
        norm_num
      have hq3h : (q : ℝ) * (2 + t) ≤ 3 * ((N : ℝ) * h) := by nlinarith [ht.1, ht.2]
      have hL2 : ‖smoothL χ Y ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
          3 * C_L * (N : ℝ) ^ (3 / 2 * η') := by
        calc ‖smoothL χ Y ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖
            ≤ C_L * ((q : ℝ) * (2 + t)) ^ η' := hL1
          _ ≤ C_L * (3 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ η' := by
              rw [hNh_eq] at hq3h
              gcongr
          _ = C_L * ((3 : ℝ) ^ η' * ((N : ℝ) ^ ((3 : ℝ) / 2)) ^ η') := by
              rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _)]
          _ = C_L * ((3 : ℝ) ^ η' * (N : ℝ) ^ (3 / 2 * η')) := by
              rw [← Real.rpow_mul hN_pos.le]
          _ ≤ C_L * (3 * (N : ℝ) ^ (3 / 2 * η')) := by gcongr
          _ = 3 * C_L * (N : ℝ) ^ (3 / 2 * η') := by ring
      have hK1 := GoldbachSmoothing.norm_kernel_le hN_pos hh_pos
        (s := (σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I) (by simp; linarith)
      have hre_eq : ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I).re = σ₀ := by simp
      rw [hre_eq] at hK1
      have hnorm_ge : t ≤ ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I‖ := by
        simpa [habs] using abs_im_le_norm_shift σ₀ (sgn * t)
      have hK2 : ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
          2 * (N : ℝ) ^ σ₀ / t := by
        calc ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖
            ≤ ((N : ℝ) + h) ^ σ₀ / ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I‖ := hK1
          _ ≤ (2 * (N : ℝ)) ^ σ₀ / t := by
              apply div_le_div₀ (by positivity)
              · exact Real.rpow_le_rpow (by positivity) hNh (by linarith)
              · exact htpos
              · exact hnorm_ge
          _ = ((2 : ℝ) ^ σ₀ * (N : ℝ) ^ σ₀) / t := by
              rw [Real.mul_rpow (by norm_num) hN_pos.le]
          _ ≤ (2 * (N : ℝ) ^ σ₀) / t := by gcongr
      rw [hF_def, norm_mul]
      calc ‖smoothL χ Y ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ *
            ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖
          ≤ (3 * C_L * (N : ℝ) ^ (3 / 2 * η')) * (2 * (N : ℝ) ^ σ₀ / t) :=
            mul_le_mul hL2 hK2 (norm_nonneg _) (by positivity)
        _ = 6 * C_L * ((N : ℝ) ^ σ₀ * (N : ℝ) ^ (3 / 2 * η')) / t := by ring
        _ = 6 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') / t := by rw [← Real.rpow_add hN_pos]
  have htail_piece : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ t in h..T, F (sgn * t)‖ ≤
        48 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by
    intro sgn hsgn
    have hseg := norm_rpow_seg_le (g := fun t => F (sgn * t)) (h := h) (T := T)
      (A := 24 * C_L * (N : ℝ) ^ (σ₀ + 1 + η') / h) (η' := η')
      hh_pos hh_le_T (by positivity) hη'0 (by linarith) (fun t ht => ?_)
    · have hexp : (N : ℝ) ^ (σ₀ + 1 + η') / h * h ^ (η' - 1) = (N : ℝ) ^ (σ₀ + 3 / 2 * η') := by
        rw [hh_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hN_pos.le, mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        congr 1; ring
      calc ‖∫ t in h..T, F (sgn * t)‖
          ≤ 2 * (24 * C_L * (N : ℝ) ^ (σ₀ + 1 + η') / h) * h ^ (η' - 1) := hseg
        _ = 48 * C_L * ((N : ℝ) ^ (σ₀ + 1 + η') / h * h ^ (η' - 1)) * 1 := by ring
        _ = 48 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * 1 := by rw [hexp]
        _ ≤ 48 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by gcongr
    · have htpos : 0 < t := lt_of_lt_of_le hh_pos ht.1
      have ht1 : 1 ≤ t := le_trans hh1 ht.1
      have habs : |sgn * t| = t := by rw [abs_mul, hsgn, one_mul, abs_of_pos htpos]
      have htT : |sgn * t| ≤ T := by rw [habs]; exact ht.2
      have hL1 := hL (sgn * t) htT
      rw [habs] at hL1
      have hq3t : (q : ℝ) * (2 + t) ≤ 3 * (N : ℝ) * t := by nlinarith
      have hL2 : ‖smoothL χ Y ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
          3 * C_L * (N : ℝ) ^ η' * t ^ η' := by
        calc ‖smoothL χ Y ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖
            ≤ C_L * ((q : ℝ) * (2 + t)) ^ η' := hL1
          _ ≤ C_L * ((3 * (N : ℝ)) * t) ^ η' := by gcongr
          _ = C_L * (((3 : ℝ) ^ η' * (N : ℝ) ^ η') * t ^ η') := by
              rw [Real.mul_rpow (by positivity) htpos.le, Real.mul_rpow (by norm_num) hN_pos.le]
          _ ≤ C_L * ((3 * (N : ℝ) ^ η') * t ^ η') := by gcongr
          _ = 3 * C_L * (N : ℝ) ^ η' * t ^ η' := by ring
      have hK1 := GoldbachSmoothing.norm_kernel_le_tail hN_pos hh_pos
        (s := (σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)
      have hre_eq : ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I).re = σ₀ := by simp
      rw [hre_eq] at hK1
      have hn1 : t ≤ ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I‖ := by
        simpa [habs] using abs_im_le_norm_shift σ₀ (sgn * t)
      have hn2 : t ≤ ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I + 1‖ := by
        simpa [habs] using abs_im_le_norm_shift_add_one σ₀ (sgn * t)
      have hnum : ((N : ℝ) + h) ^ (σ₀ + 1) + (N : ℝ) ^ (σ₀ + 1) ≤ 8 * (N : ℝ) ^ (σ₀ + 1) := by
        have h1 : ((N : ℝ) + h) ^ (σ₀ + 1) ≤ 4 * (N : ℝ) ^ (σ₀ + 1) := by
          calc ((N : ℝ) + h) ^ (σ₀ + 1) ≤ (2 * (N : ℝ)) ^ (σ₀ + 1) :=
                Real.rpow_le_rpow (by positivity) hNh (by linarith)
            _ = (2 : ℝ) ^ (σ₀ + 1) * (N : ℝ) ^ (σ₀ + 1) :=
                Real.mul_rpow (by norm_num) hN_pos.le
            _ ≤ 4 * (N : ℝ) ^ (σ₀ + 1) := by gcongr
        have h2 : (N : ℝ) ^ (σ₀ + 1) ≤ 4 * (N : ℝ) ^ (σ₀ + 1) := by
          have : 0 ≤ (N : ℝ) ^ (σ₀ + 1) := Real.rpow_nonneg hN_pos.le _
          linarith
        linarith
      have hden : h * t * t ≤
          h * ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I‖ *
            ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I + 1‖ := by
        have h1 : h * t ≤ h * ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I‖ :=
          mul_le_mul_of_nonneg_left hn1 hh_pos.le
        exact mul_le_mul h1 hn2 htpos.le (by positivity)
      have hK2 : ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
          8 * (N : ℝ) ^ (σ₀ + 1) / h * t ^ (-2 : ℝ) := by
        have hpow : t ^ (-2 : ℝ) = (t * t)⁻¹ := by
          rw [Real.rpow_neg htpos.le, Real.rpow_two, sq]
        calc ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖
            ≤ (((N : ℝ) + h) ^ (σ₀ + 1) + (N : ℝ) ^ (σ₀ + 1)) /
                (h * ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I‖ *
                  ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I + 1‖) := hK1
          _ ≤ (8 * (N : ℝ) ^ (σ₀ + 1)) / (h * t * t) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 8 * (N : ℝ) ^ (σ₀ + 1) / h * (t * t)⁻¹ := by ring
          _ = 8 * (N : ℝ) ^ (σ₀ + 1) / h * t ^ (-2 : ℝ) := by rw [hpow]
      rw [hF_def, norm_mul]
      calc ‖smoothL χ Y ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ *
            ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖
          ≤ (3 * C_L * (N : ℝ) ^ η' * t ^ η') * (8 * (N : ℝ) ^ (σ₀ + 1) / h * t ^ (-2 : ℝ)) :=
            mul_le_mul hL2 hK2 (norm_nonneg _) (by positivity)
        _ = 24 * C_L * ((N : ℝ) ^ (σ₀ + 1) * (N : ℝ) ^ η') / h * (t ^ η' * t ^ (-2 : ℝ)) := by ring
        _ = 24 * C_L * (N : ℝ) ^ (σ₀ + 1 + η') / h * t ^ (η' - 2) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add htpos, show η' + (-2 : ℝ) = η' - 2 by ring]
  have hneg_tail : (∫ t in (-T)..(-h), F t) = ∫ t in h..T, F ((-1 : ℝ) * t) := by
    simp
  have hneg_log : (∫ t in (-h)..(-1), F t) = ∫ t in (1 : ℝ)..h, F ((-1 : ℝ) * t) := by
    simp
  have hpos_log : (∫ t in (1 : ℝ)..h, F t) = ∫ t in (1 : ℝ)..h, F ((1 : ℝ) * t) := by simp
  have hpos_tail : (∫ t in h..T, F t) = ∫ t in h..T, F ((1 : ℝ) * t) := by simp
  have hnt := htail_piece (-1) (by norm_num)
  have hpt := htail_piece 1 (by norm_num)
  have hnl := hlog_piece (-1) (by norm_num)
  have hpl := hlog_piece 1 (by norm_num)
  rw [← hneg_tail] at hnt
  rw [← hpos_tail] at hpt
  rw [← hneg_log] at hnl
  rw [← hpos_log] at hpl
  rw [hsplit]
  calc ‖(∫ t in (-T)..(-h), F t) + (∫ t in (-h)..(-1), F t) + (∫ t in (-1 : ℝ)..1, F t) +
          (∫ t in (1 : ℝ)..h, F t) + (∫ t in h..T, F t)‖
      ≤ ‖∫ t in (-T)..(-h), F t‖ + ‖∫ t in (-h)..(-1), F t‖ + ‖∫ t in (-1 : ℝ)..1, F t‖ +
        ‖∫ t in (1 : ℝ)..h, F t‖ + ‖∫ t in h..T, F t‖ := by
          linarith [norm_add_le ((∫ t in (-T)..(-h), F t) + (∫ t in (-h)..(-1), F t) +
            (∫ t in (-1 : ℝ)..1, F t) + (∫ t in (1 : ℝ)..h, F t)) (∫ t in h..T, F t),
            norm_add_le ((∫ t in (-T)..(-h), F t) + (∫ t in (-h)..(-1), F t) +
            (∫ t in (-1 : ℝ)..1, F t)) (∫ t in (1 : ℝ)..h, F t),
            norm_add_le ((∫ t in (-T)..(-h), F t) + (∫ t in (-h)..(-1), F t))
            (∫ t in (-1 : ℝ)..1, F t),
            norm_add_le (∫ t in (-T)..(-h), F t) (∫ t in (-h)..(-1), F t)]
    _ ≤ 48 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) +
        6 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) +
        24 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) +
        6 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) +
        48 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by linarith
    _ = 132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by ring

private lemma norm_horiz_seg_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N Y : ℕ) (σ₀ η' C_L t : ℝ)
    (hN16 : 16 ≤ N) (hqN : q ≤ N)
    (hσ1 : 1 / 2 ≤ σ₀) (hσ2 : σ₀ ≤ 1)
    (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 16) (hCL : 0 < C_L)
    (ht : |t| = (N : ℝ) ^ (3 : ℕ))
    (hL : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 2 →
      ‖smoothL χ Y ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_L * ((q : ℝ) * (2 + |t|)) ^ η') :
    ‖∫ σ in σ₀..2,
        smoothL χ Y ((σ : ℂ) + (t : ℂ) * I) *
          GoldbachSmoothing.kernel (N : ℝ) (Real.sqrt (N : ℝ)) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      96 * C_L := by
  set h : ℝ := Real.sqrt (N : ℝ) with hh_def
  set T : ℝ := (N : ℝ) ^ (3 : ℕ) with hT_def
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hqR : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hN_pos
  have hh1 : 1 ≤ h := by
    rw [hh_def, show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt hN1
  have hh_le_N : h ≤ (N : ℝ) := by
    rw [hh_def]
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq hN_pos.le
  have hNh : (N : ℝ) + h ≤ 2 * (N : ℝ) := by linarith
  have hT_pos : 0 < T := pow_pos hN_pos 3
  have h1T : 1 ≤ T := one_le_pow₀ hN1
  have h3pow : (3 : ℝ) ^ η' ≤ 3 := by
    calc (3 : ℝ) ^ η' ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 3 := Real.rpow_one 3
  have hb : ∀ σ ∈ Set.uIoc σ₀ 2,
      ‖smoothL χ Y ((σ : ℂ) + (t : ℂ) * I) *
        GoldbachSmoothing.kernel (N : ℝ) h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 48 * C_L := by
    intro σ hσ
    rw [Set.uIoc_of_le (by linarith : σ₀ ≤ 2)] at hσ
    have hL1 := hL σ hσ.1.le hσ.2
    rw [ht] at hL1
    have hqT : (q : ℝ) * (2 + T) ≤ 3 * (N : ℝ) ^ (4 : ℕ) := by
      have : (N : ℝ) * (3 * (N : ℝ) ^ (3 : ℕ)) = 3 * (N : ℝ) ^ (4 : ℕ) := by ring
      nlinarith [hT_def]
    have hL2 : ‖smoothL χ Y ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 3 * C_L * (N : ℝ) ^ (3 : ℕ) := by
      have hN4 : ((N : ℝ) ^ (4 : ℕ)) ^ η' ≤ (N : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hN_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; linarith)
      calc ‖smoothL χ Y ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ C_L * ((q : ℝ) * (2 + T)) ^ η' := hL1
        _ ≤ C_L * (3 * (N : ℝ) ^ (4 : ℕ)) ^ η' := by gcongr
        _ = C_L * ((3 : ℝ) ^ η' * ((N : ℝ) ^ (4 : ℕ)) ^ η') := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
        _ ≤ C_L * (3 * (N : ℝ) ^ (3 : ℕ)) := by gcongr
        _ = 3 * C_L * (N : ℝ) ^ (3 : ℕ) := by ring
    have hK1 := GoldbachSmoothing.norm_kernel_le_tail hN_pos hh_pos (s := (σ : ℂ) + (t : ℂ) * I)
    have hre_eq : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    rw [hre_eq] at hK1
    have hn1 : T ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
      rw [← ht]; exact abs_im_le_norm_shift σ t
    have hn2 : T ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
      rw [← ht]; exact abs_im_le_norm_shift_add_one σ t
    have hnum : ((N : ℝ) + h) ^ (σ + 1) + (N : ℝ) ^ (σ + 1) ≤ 16 * (N : ℝ) ^ (3 : ℕ) := by
      have h1 : ((N : ℝ) + h) ^ (σ + 1) ≤ (2 * (N : ℝ)) ^ (3 : ℝ) := by
        calc ((N : ℝ) + h) ^ (σ + 1) ≤ (2 * (N : ℝ)) ^ (σ + 1) :=
              Real.rpow_le_rpow (by positivity) hNh (by linarith [hσ.1])
          _ ≤ (2 * (N : ℝ)) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ.2])
      have h2 : (N : ℝ) ^ (σ + 1) ≤ (2 * (N : ℝ)) ^ (3 : ℝ) := by
        calc (N : ℝ) ^ (σ + 1) ≤ (2 * (N : ℝ)) ^ (σ + 1) :=
              Real.rpow_le_rpow hN_pos.le (by linarith) (by linarith [hσ.1])
          _ ≤ (2 * (N : ℝ)) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ.2])
      have h3 : (2 * (N : ℝ)) ^ (3 : ℝ) = 8 * (N : ℝ) ^ (3 : ℕ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h3] at h1 h2
      linarith
    have hden : 1 * T * T ≤
        h * ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
      have h1 : 1 * T ≤ h * ‖(σ : ℂ) + (t : ℂ) * I‖ := mul_le_mul hh1 hn1 hT_pos.le hh_pos.le
      exact mul_le_mul h1 hn2 hT_pos.le (by positivity)
    have hK2 : ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        16 / (N : ℝ) ^ (3 : ℕ) := by
      calc ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ (((N : ℝ) + h) ^ (σ + 1) + (N : ℝ) ^ (σ + 1)) /
              (h * ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖) := hK1
        _ ≤ (16 * (N : ℝ) ^ (3 : ℕ)) / (1 * T * T) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 16 / (N : ℝ) ^ (3 : ℕ) := by
            rw [hT_def]
            have hN3ne : (N : ℝ) ^ (3 : ℕ) ≠ 0 := pow_ne_zero 3 hN_pos.ne'
            field_simp [hN3ne]
    rw [norm_mul]
    calc ‖smoothL χ Y ((σ : ℂ) + (t : ℂ) * I)‖ *
          ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ (3 * C_L * (N : ℝ) ^ (3 : ℕ)) * (16 / (N : ℝ) ^ (3 : ℕ)) :=
          mul_le_mul hL2 hK2 (norm_nonneg _) (by positivity)
      _ = 48 * C_L := by
          have hN3ne : (N : ℝ) ^ (3 : ℕ) ≠ 0 := pow_ne_zero 3 hN_pos.ne'
          field_simp [hN3ne]; ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hlen : |2 - σ₀| ≤ 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  calc ‖∫ σ in σ₀..2,
        smoothL χ Y ((σ : ℂ) + (t : ℂ) * I) *
          GoldbachSmoothing.kernel (N : ℝ) h ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ 48 * C_L * |2 - σ₀| := hi
    _ ≤ 48 * C_L * 2 := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 96 * C_L := by ring

private lemma sum_Icc_smooth_eq_range {q : ℕ} (χ : DirichletCharacter ℂ q) (N Y : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ Y), χ (n : ZMod q)) =
      ∑ n ∈ Finset.range (N + 1), smoothCoeff χ Y n := by
  rw [Finset.sum_filter]
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), smoothCoeff_zero, zero_add]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  simp [smoothCoeff, hn1]

/-- GRH bound on character sums over `Y`-smooth integers up to `N`. -/
theorem smooth_char_sum_bound (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ (N Y q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        X₀ ≤ N → (N : ℝ) ^ δ ≤ (Y : ℝ) → Y ≤ N → q ≤ N → χ ≠ 1 →
          ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ Y),
              χ (n : ZMod q)‖ ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
  set η : ℝ := min (1 / 8) (ε / 16) with hη_def
  set η' : ℝ := ε / 16 with hη'_def
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hη_eps : η ≤ ε / 16 := min_le_right _ _
  have hη' : 0 < η' := by linarith
  have hη'16 : η' ≤ 1 / 16 := by linarith
  set σ₀ : ℝ := 1 / 2 + 2 * η with hσ₀_def
  have hσ1 : 1 / 2 ≤ σ₀ := by linarith
  have hσ2 : σ₀ ≤ 1 := by linarith
  set γ : ℝ := ε / 2 - (2 * η + 3 / 2 * η') with hγ_def
  have hγ : 0 < γ := by linarith
  obtain ⟨c_r, hc_r, hR⟩ := norm_smoothL_right_le
  obtain ⟨C_L, hCL, X₁, hX₁16, hLind⟩ := smoothL_lindelof δ η η' hδ hη hη8 hη'
  have hlog_ev : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) + 1 ≤ (N : ℝ) ^ γ := by
    have h1 := (isLittleO_log_rpow_atTop hγ).bound (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ γ := (tendsto_rpow_atTop hγ).eventually_ge_atTop 2
    have h3 : ∀ᶠ x : ℝ in atTop, Real.log x + 1 ≤ x ^ γ := by
      filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hx1'
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1'
      have hpow_nn : 0 ≤ x ^ γ := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hpow_nn] at hx1
      linarith
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h3
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp hlog_ev
  refine ⟨1 + 32 * c_r + 324 * C_L, by positivity, max X₁ X₂,
    le_trans hX₁16 (le_max_left _ _), ?_⟩
  intro N Y q _ χ hN hYN hYleN hqN hχ
  have hNX₁ : X₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNX₂ : X₂ ≤ N := le_trans (le_max_right _ _) hN
  have hN16 : 16 ≤ N := le_trans hX₁16 hNX₁
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  set h : ℝ := Real.sqrt (N : ℝ) with hh_def
  set T : ℝ := (N : ℝ) ^ (3 : ℕ) with hT_def
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hN_pos
  have hh1 : 1 ≤ h := by
    rw [hh_def, show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt hN1
  have hh_le_N : h ≤ (N : ℝ) := by
    rw [hh_def]
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq hN_pos.le
  have hT_pos : 0 < T := pow_pos hN_pos 3
  have hT_le_N4 : T ≤ (N : ℝ) ^ (4 : ℕ) := by
    rw [hT_def]
    have hpow : (N : ℝ) ^ (4 : ℕ) = (N : ℝ) ^ (3 : ℕ) * (N : ℝ) := by ring
    nlinarith [pow_nonneg hN_pos.le 3]
  rw [sum_Icc_smooth_eq_range]
  have hsmooth_err := GoldbachSmoothing.norm_cutoff_sub_sharp (smoothCoeff χ Y) N hh_pos
    zero_le_one (fun n _ => norm_smoothCoeff_le_one χ Y n)
  rw [mul_one] at hsmooth_err
  have hAbs : Summable (fun n => ‖LSeries.term (smoothCoeff χ Y) (2 : ℂ) n‖) :=
    summable_norm_smoothCoeff χ Y (by norm_num)
  have hvert := GoldbachSmoothing.cutoff_tsum_eq_vertical (smoothCoeff χ Y)
    (smoothCoeff_zero χ Y) hN_pos hh_pos (σ := 2) (by norm_num) hAbs
  have hEq2 : ∀ t : ℝ, LSeries (smoothCoeff χ Y) ((2 : ℂ) + (t : ℂ) * I) =
      smoothL χ Y ((2 : ℂ) + (t : ℂ) * I) :=
    fun t => LSeries_smoothCoeff_eq_smoothL χ Y (by simp)
  have hInt : Integrable (fun t : ℝ => smoothL χ Y ((2 : ℂ) + (t : ℂ) * I) *
      GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I)) := by
    have h0 := GoldbachSmoothing.integrable_LSeries_mul_kernel (smoothCoeff χ Y)
      hN_pos hh_pos (σ := 2) (by norm_num) hAbs
    simpa only [Complex.ofReal_ofNat, hEq2] using h0
  have hvert' : (∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n) =
      (1 / (2 * Real.pi)) • ∫ t : ℝ, smoothL χ Y ((2 : ℂ) + (t : ℂ) * I) *
        GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I) := by
    simpa only [Complex.ofReal_ofNat, hEq2] using hvert
  have htail2 : ‖(∫ t : ℝ, smoothL χ Y ((2 : ℂ) + (t : ℂ) * I) *
        GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I)) -
      (∫ t in (-T)..T, smoothL χ Y ((2 : ℂ) + (t : ℂ) * I) *
        GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I))‖ ≤ 32 * c_r := by
    have hbd := norm_full_sub_trunc_le_of_inv_sq hInt hT_pos
      (A := 16 * c_r * (N : ℝ) ^ (3 : ℕ)) (by positivity) (fun t ht => ?_)
    · calc _ ≤ 2 * (16 * c_r * (N : ℝ) ^ (3 : ℕ)) / T := hbd
        _ = 32 * c_r := by
            rw [hT_def]
            have hN3ne : (N : ℝ) ^ (3 : ℕ) ≠ 0 := pow_ne_zero 3 hN_pos.ne'
            field_simp [hN3ne]; ring
    · have hL2 : ‖smoothL χ Y ((2 : ℂ) + (t : ℂ) * I)‖ ≤ c_r := hR q χ Y _ (by simp; norm_num)
      have hK1 := GoldbachSmoothing.norm_kernel_le_tail hN_pos hh_pos (s := (2 : ℂ) + (t : ℂ) * I)
      have hre2 : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by simp
      rw [hre2] at hK1
      have ht_pos : 0 < |t| := lt_of_lt_of_le hT_pos ht
      have hn1 : |t| ≤ ‖(2 : ℂ) + (t : ℂ) * I‖ := by
        simpa using abs_im_le_norm_shift 2 t
      have hn2 : |t| ≤ ‖(2 : ℂ) + (t : ℂ) * I + 1‖ := by
        simpa using abs_im_le_norm_shift_add_one 2 t
      have hnum : ((N : ℝ) + h) ^ ((2 : ℝ) + 1) + (N : ℝ) ^ ((2 : ℝ) + 1) ≤
          16 * (N : ℝ) ^ (3 : ℕ) := by
        have h3eq : (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) := by norm_num
        rw [h3eq, Real.rpow_natCast, Real.rpow_natCast]
        have h1 : ((N : ℝ) + h) ^ (3 : ℕ) ≤ (2 * (N : ℝ)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        have h2 : (2 * (N : ℝ)) ^ (3 : ℕ) = 8 * (N : ℝ) ^ (3 : ℕ) := by ring
        have h3 : (N : ℝ) ^ (3 : ℕ) ≤ 8 * (N : ℝ) ^ (3 : ℕ) := by
          have : 0 ≤ (N : ℝ) ^ (3 : ℕ) := pow_nonneg hN_pos.le 3
          linarith
        linarith
      have hden : 1 * |t| * |t| ≤
          h * ‖(2 : ℂ) + (t : ℂ) * I‖ * ‖(2 : ℂ) + (t : ℂ) * I + 1‖ := by
        have h1 : 1 * |t| ≤ h * ‖(2 : ℂ) + (t : ℂ) * I‖ := mul_le_mul hh1 hn1 ht_pos.le hh_pos.le
        exact mul_le_mul h1 hn2 ht_pos.le (by positivity)
      have hK2 : ‖GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I)‖ ≤
          16 * (N : ℝ) ^ (3 : ℕ) / t ^ 2 := by
        calc ‖GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I)‖
            ≤ (((N : ℝ) + h) ^ ((2 : ℝ) + 1) + (N : ℝ) ^ ((2 : ℝ) + 1)) /
                (h * ‖(2 : ℂ) + (t : ℂ) * I‖ * ‖(2 : ℂ) + (t : ℂ) * I + 1‖) := hK1
          _ ≤ (16 * (N : ℝ) ^ (3 : ℕ)) / (1 * |t| * |t|) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 16 * (N : ℝ) ^ (3 : ℕ) / t ^ 2 := by rw [one_mul, ← sq, sq_abs]
      rw [norm_mul]
      calc ‖smoothL χ Y ((2 : ℂ) + (t : ℂ) * I)‖ *
            ‖GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I)‖
          ≤ c_r * (16 * (N : ℝ) ^ (3 : ℕ) / t ^ 2) :=
            mul_le_mul hL2 hK2 (norm_nonneg _) (by positivity)
        _ = 16 * c_r * (N : ℝ) ^ (3 : ℕ) / t ^ 2 := by ring
  set g : ℂ → ℂ := fun z => smoothL χ Y z * GoldbachSmoothing.kernel (N : ℝ) h z with hg_def
  have hg_rect_zero : Goldbach.rectBoundaryIntegral g σ₀ 2 (-T) T = 0 := by
    have hrect := Goldbach.rectBoundaryIntegral_eq_sum_residues (a := σ₀) (b := 2) (c := -T) (d := T)
      (by linarith) (by linarith) g g ∅ (fun _ => 0)
      (by simp)
      (by
        have hsub : (Set.Icc σ₀ 2 ×ℂ Set.Icc (-T) T) ⊆ {z : ℂ | 0 < z.re} := by
          intro z hz
          have := (Complex.mem_reProdIm.mp hz).1.1
          change 0 < z.re
          linarith
        exact ((smoothL_continuousOn χ Y).mul
          (GoldbachSmoothing.kernel_analytic hN_pos hh_pos).continuousOn).mono hsub)
      (by
        intro z hz
        have hre : 0 < z.re := by
          have := (Complex.mem_reProdIm.mp hz.1).1.1
          linarith
        exact (smoothL_differentiableAt χ Y hre).mul
          ((GoldbachSmoothing.kernel_analytic hN_pos hh_pos z hre).differentiableAt))
      (by
        intro z _
        simp)
    simpa using hrect
  have hshift := Goldbach.right_vertical_integral_of_rect (f := g) (a := σ₀) (b := 2)
    (c := -T) (d := T) (R := 0) (by simpa using hg_rect_zero)
  simp only [mul_zero, add_zero] at hshift
  have hleft := norm_left_vertical_le χ N Y σ₀ η' C_L hN16 hqN hσ1 hσ2 hη' hη'16 hCL
    (fun t ht => by
      simpa using hLind N Y q χ hNX₁ hYN hYleN hqN hχ ((σ₀ : ℂ) + (t : ℂ) * I)
        (by simp [hσ₀_def]) (by simpa using le_trans ht hT_le_N4))
  have hbot := norm_horiz_seg_le χ N Y σ₀ η' C_L (-T) hN16 hqN hσ1 hσ2 hη' hη'16 hCL
    (by rw [abs_neg, abs_of_pos hT_pos])
    (fun σ hσa _ => by
      simpa using hLind N Y q χ hNX₁ hYN hYleN hqN hχ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)
        (by simp; linarith) (by simpa [abs_of_pos hT_pos] using hT_le_N4))
  have htop := norm_horiz_seg_le χ N Y σ₀ η' C_L T hN16 hqN hσ1 hσ2 hη' hη'16 hCL
    (by rw [abs_of_pos hT_pos])
    (fun σ hσa _ => by
      simpa using hLind N Y q χ hNX₁ hYN hYleN hqN hχ ((σ : ℂ) + (T : ℂ) * I)
        (by simp; linarith) (by simpa [abs_of_pos hT_pos] using hT_le_N4))
  have htrunc : ‖∫ y in (-T)..T, g ((2 : ℂ) + (y : ℂ) * I)‖ ≤
      132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) + 192 * C_L := by
    have hshift' : (∫ y in (-T)..T, g ((2 : ℂ) + (y : ℂ) * I)) =
        (∫ y in (-T)..T, g ((σ₀ : ℂ) + (y : ℂ) * I)) +
          I * ((∫ x in σ₀..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
            (∫ x in σ₀..2, g ((x : ℂ) + (T : ℂ) * I))) := by
      simpa only [Complex.ofReal_ofNat] using hshift
    rw [hshift']
    have hI : ‖I * ((∫ x in σ₀..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in σ₀..2, g ((x : ℂ) + (T : ℂ) * I)))‖ ≤ 192 * C_L := by
      rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖(∫ x in σ₀..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
            (∫ x in σ₀..2, g ((x : ℂ) + (T : ℂ) * I))‖
          ≤ ‖∫ x in σ₀..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
            ‖∫ x in σ₀..2, g ((x : ℂ) + (T : ℂ) * I)‖ := norm_sub_le _ _
        _ ≤ 96 * C_L + 96 * C_L := add_le_add hbot htop
        _ = 192 * C_L := by ring
    exact (norm_add_le _ _).trans (add_le_add hleft hI)
  have hfull : ‖∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * I)‖ ≤
      32 * c_r + 132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) + 192 * C_L := by
    have heq : (∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * I)) =
        ((∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * I)) - (∫ t in (-T)..T, g ((2 : ℂ) + (t : ℂ) * I))) +
          (∫ t in (-T)..T, g ((2 : ℂ) + (t : ℂ) * I)) := by ring
    rw [heq]
    have hadd := (norm_add_le _ _).trans (add_le_add htail2 htrunc)
    linarith
  have hinv_pi : 1 / (2 * Real.pi) ≤ 1 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_le_one (by linarith)]
    linarith
  have htsum_bd : ‖∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n‖ ≤
      32 * c_r + 132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) + 192 * C_L := by
    rw [hvert', norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (1 / (2 * Real.pi)) * ‖∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * I)‖ ≤
        1 * ‖∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * I)‖ :=
      mul_le_mul_of_nonneg_right hinv_pi (norm_nonneg _)
    linarith
  have hsharp : ‖∑ n ∈ Finset.range (N + 1), smoothCoeff χ Y n‖ ≤
      h + (32 * c_r + 132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) +
        192 * C_L) := by
    have heq : (∑ n ∈ Finset.range (N + 1), smoothCoeff χ Y n) =
        (∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n) -
          ((∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n) -
            ∑ n ∈ Finset.range (N + 1), smoothCoeff χ Y n) := by ring
    rw [heq]
    have hsub := norm_sub_le
      (∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n)
      ((∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n) -
        ∑ n ∈ Finset.range (N + 1), smoothCoeff χ Y n)
    linarith
  have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) :=
    Real.one_le_rpow hN1 (by linarith)
  have hh_le_pow : h ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
    rw [hh_def, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hmain_le : (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) ≤
      (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
    calc (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1)
        ≤ (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (N : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_left (hX₂ N hNX₂) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (σ₀ + 3 / 2 * η' + γ) := (Real.rpow_add hN_pos _ _).symm
      _ = (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
          congr 1; rw [hσ₀_def, hγ_def]; ring
  calc ‖∑ n ∈ Finset.range (N + 1), smoothCoeff χ Y n‖
      ≤ h + (32 * c_r + 132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) +
          192 * C_L) := hsharp
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) +
        (32 * c_r * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) +
          132 * C_L * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) +
          192 * C_L * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)) := by
          have h1 : 32 * c_r ≤ 32 * c_r * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) :=
            le_mul_of_one_le_right (by positivity) hNpow_ge1
          have h2 : 192 * C_L ≤ 192 * C_L * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) :=
            le_mul_of_one_le_right (by positivity) hNpow_ge1
          have h3 : 132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) ≤
              132 * C_L * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
            rw [mul_assoc (132 * C_L)]
            exact mul_le_mul_of_nonneg_left hmain_le (by positivity)
          linarith only [hh_le_pow, h1, h2, h3]
    _ = (1 + 32 * c_r + 324 * C_L) * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by ring

end SoundararajanHarperBV
