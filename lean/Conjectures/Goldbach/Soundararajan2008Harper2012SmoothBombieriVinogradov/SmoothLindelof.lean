import Mathlib
import Main
import Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency.Core
import Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov.SmoothEuler
import Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov.ContourHelpers

namespace SoundararajanHarperBV

open Complex Filter
open scoped BigOperators Classical

private noncomputable def hpathS (t u : ℝ) : ℂ :=
  ((3 / 2 - u : ℝ) : ℂ) + (t : ℂ) * I

private lemma hpathS_re (t u : ℝ) : (hpathS t u).re = 3 / 2 - u := by
  simp [hpathS]

private lemma hpathS_im (t u : ℝ) : (hpathS t u).im = t := by
  simp [hpathS]

private lemma hpathS_hasDerivAt (t u : ℝ) :
    HasDerivAt (hpathS t) (((-1 : ℝ) : ℂ)) u := by
  have h1 : HasDerivAt (fun y : ℝ => (3 / 2 : ℝ) - y) (-1 : ℝ) u :=
    (hasDerivAt_id u).const_sub (3 / 2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => ((3 / 2 - y : ℝ) : ℂ)) (((-1 : ℝ) : ℂ)) u :=
    h1.ofReal_comp
  have h3 := h2.add_const ((t : ℂ) * I)
  exact h3

private theorem smoothL_horizontal_gronwall {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ)
    (c K σ t : ℝ) (hσ1 : 0 < σ) (hσ2 : σ ≤ 3 / 2)
    (hc : ‖smoothL χ Y (hpathS t 0)‖ ≤ c)
    (hK : ∀ y : ℝ, 0 ≤ y → y ≤ 3 / 2 - σ →
      ‖logDeriv (smoothL χ Y) (hpathS t y)‖ ≤ K) :
    ‖smoothL χ Y (hpathS t (3 / 2 - σ))‖ ≤ c * Real.exp (K * (3 / 2 - σ)) := by
  have hder : ∀ y ∈ Set.Icc (0 : ℝ) (3 / 2 - σ),
      HasDerivAt (smoothL χ Y ∘ hpathS t)
        (((-1 : ℝ) : ℂ) • deriv (smoothL χ Y) (hpathS t y)) y := by
    intro y hy
    have hre : 0 < (hpathS t y).re := by
      rw [hpathS_re]; linarith [hy.2]
    have hout : HasDerivAt (smoothL χ Y) (deriv (smoothL χ Y) (hpathS t y)) (hpathS t y) :=
      (smoothL_differentiableAt χ Y hre).hasDerivAt
    exact HasDerivAt.scomp (h := hpathS t) (g₁ := smoothL χ Y) y hout (hpathS_hasDerivAt t y)
  have hcont : ContinuousOn (smoothL χ Y ∘ hpathS t) (Set.Icc 0 (3 / 2 - σ)) :=
    fun y hy => (hder y hy).continuousAt.continuousWithinAt
  have ha : ‖(smoothL χ Y ∘ hpathS t) 0‖ ≤ c := by
    rw [Function.comp_apply]; exact hc
  have hbd : ∀ y ∈ Set.Ico (0 : ℝ) (3 / 2 - σ),
      ‖((-1 : ℝ) : ℂ) • deriv (smoothL χ Y) (hpathS t y)‖ ≤
        K * ‖(smoothL χ Y ∘ hpathS t) y‖ + 0 := by
    intro y hy
    have hk := hK y hy.1 hy.2.le
    have hre : 0 < (hpathS t y).re := by
      rw [hpathS_re]; linarith [hy.2]
    have hne := smoothL_ne_zero χ Y hre
    have hd : deriv (smoothL χ Y) (hpathS t y) =
        logDeriv (smoothL χ Y) (hpathS t y) * smoothL χ Y (hpathS t y) := by
      rw [logDeriv_apply, div_mul_cancel₀ _ hne]
    rw [Function.comp_apply, norm_smul, hd, norm_mul, add_zero]
    have h1 : ‖((-1 : ℝ) : ℂ)‖ = 1 := by simp
    rw [h1, one_mul]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := smoothL χ Y ∘ hpathS t)
    (f' := fun y => ((-1 : ℝ) : ℂ) • deriv (smoothL χ Y) (hpathS t y))
    (δ := c) (K := K) (ε := 0) (a := 0) (b := 3 / 2 - σ)
    hcont (fun y hy => (hder y ⟨hy.1, hy.2.le⟩).hasDerivWithinAt) ha hbd
    (3 / 2 - σ) ⟨by linarith, le_refl _⟩
  rw [gronwallBound_ε0, sub_zero, Function.comp_apply] at hgron
  exact hgron

private theorem eventually_tail_small (δ η C_co : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hC : 0 < C_co) :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ N : ℕ, X₀ ≤ N →
      (2 : ℝ) ≤ (N : ℝ) ^ δ ∧
      C_co * ((N : ℝ) ^ (-(δ * η))) *
        (Real.log (3 * (N : ℝ) ^ (5 : ℕ)) + Real.log (N : ℝ) + 1) *
        (Real.log (N : ℝ) + 1) ≤ 1 := by
  have h1 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ δ :=
    (tendsto_rpow_atTop hδ).eventually_ge_atTop 2
  have h2 : ∀ᶠ x : ℝ in atTop,
      C_co * (x ^ (-(δ * η))) * (7 * Real.log x + 3) * (Real.log x + 1) ≤ 1 := by
    have h_o := (isLittleO_log_rpow_rpow_atTop 2 (show 0 < δ * η by positivity)).bound
      (show 0 < 1 / (80 * C_co) by positivity)
    filter_upwards [h_o, eventually_ge_atTop (Real.exp 1)] with x hx hxe
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
    have hlog_nn : 0 ≤ Real.log x := by linarith
    have hxpow_pos : 0 < x ^ (δ * η) := Real.rpow_pos_of_pos hxpos _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hxpow_pos.le] at hx
    have hfac : (7 * Real.log x + 3) * (Real.log x + 1) ≤ 20 * (Real.log x) ^ 2 := by nlinarith
    have hneg : x ^ (-(δ * η)) = (x ^ (δ * η))⁻¹ := Real.rpow_neg hxpos.le _
    rw [hneg]
    calc C_co * (x ^ (δ * η))⁻¹ * (7 * Real.log x + 3) * (Real.log x + 1)
        = C_co * (x ^ (δ * η))⁻¹ * ((7 * Real.log x + 3) * (Real.log x + 1)) := by ring
      _ ≤ C_co * (x ^ (δ * η))⁻¹ * (20 * (Real.log x) ^ 2) := by gcongr
      _ = 20 * C_co * ((Real.log x) ^ 2 * (x ^ (δ * η))⁻¹) := by ring
      _ ≤ 20 * C_co * ((1 / (80 * C_co) * x ^ (δ * η)) * (x ^ (δ * η))⁻¹) := by
          have hx' : (Real.log x) ^ 2 ≤ 1 / (80 * C_co) * x ^ (δ * η) := by
            simpa [Real.rpow_ofNat] using hx
          gcongr
      _ = 1 / 4 := by field_simp [hC.ne', hxpow_pos.ne']; ring
      _ ≤ 1 := by norm_num
  have h3 : ∀ᶠ N : ℕ in atTop,
      16 ≤ N ∧ (2 : ℝ) ≤ (N : ℝ) ^ δ ∧
      C_co * ((N : ℝ) ^ (-(δ * η))) * (7 * Real.log (N : ℝ) + 3) * (Real.log (N : ℝ) + 1) ≤ 1 := by
    have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [eventually_ge_atTop 16, hnat.eventually h1, hnat.eventually h2] with N hN hN1 hN2
    exact ⟨hN, hN1, hN2⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h3
  refine ⟨max 16 X₀, le_max_left _ _, fun N hN => ?_⟩
  obtain ⟨hN16, hN2, hNtail⟩ := hX₀ N (le_trans (le_max_right _ _) hN)
  refine ⟨hN2, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlog3N5 : Real.log (3 * (N : ℝ) ^ (5 : ℕ)) ≤ 5 * Real.log (N : ℝ) + 2 := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 5 hNpos.ne'), Real.log_pow]
    push_cast; linarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  refine le_trans ?_ hNtail
  have hle : Real.log (3 * (N : ℝ) ^ (5 : ℕ)) + Real.log (N : ℝ) + 1 ≤
      7 * Real.log (N : ℝ) + 3 := by linarith
  have hnn1 : 0 ≤ C_co * (N : ℝ) ^ (-(δ * η)) := by positivity
  have hnn2 : 0 ≤ Real.log (N : ℝ) + 1 := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hnn1) hnn2

/-- Uniform GRH Lindelof bound for the smooth truncated L-function `smoothL χ Y s`. -/
theorem smoothL_lindelof (δ η η' : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hη' : 0 < η') :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ (N Y q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        X₀ ≤ N → (N : ℝ) ^ δ ≤ (Y : ℝ) → Y ≤ N → q ≤ N → χ ≠ 1 →
        ∀ s : ℂ, 1 / 2 + 2 * η ≤ s.re → |s.im| ≤ (N : ℝ) ^ (4 : ℕ) →
          ‖smoothL χ Y s‖ ≤ C * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
  obtain ⟨c_r, hc_r, hR⟩ := norm_smoothL_right_le
  obtain ⟨C_eu, hC_eu, hEu⟩ := neg_logDeriv_smoothL_sub_vonMangoldt_le η hη
  obtain ⟨C_co, hC_co, hCo⟩ := norm_shifted_vonMangoldt_sub_neg_logDeriv_le η hη hη8
  obtain ⟨A, hA1, hA⟩ := KcKer.ld_interp η hη (by linarith)
  obtain ⟨C₀, hC₀, habs⟩ := KcKer.absorb (A + C_eu + 1) η η' (by linarith) hη (by linarith) hη'
  obtain ⟨X₀, hX₀16, hX₀⟩ := eventually_tail_small δ η C_co hδ hη hC_co
  refine ⟨c_r * Real.exp (η' + C₀), by positivity, X₀, hX₀16, ?_⟩
  intro N Y q _ χ hN hYN hYleN hqN hχ s hsre hsim
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hbase : 1 ≤ (q : ℝ) * (2 + |s.im|) := KcKer.one_le_qt _ hq1 _ (abs_nonneg _)
  have hbase0 : 0 < (q : ℝ) * (2 + |s.im|) := by linarith
  have hpow1 : 1 ≤ ((q : ℝ) * (2 + |s.im|)) ^ η' := Real.one_le_rpow hbase hη'.le
  have hexp1 : 1 ≤ Real.exp (η' + C₀) := Real.one_le_exp (by linarith)
  by_cases h32 : 3 / 2 ≤ s.re
  · have h1 := hR q χ Y s h32
    have h2 : c_r ≤ c_r * Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
      have : c_r * 1 * 1 ≤ c_r * Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (by linarith)) hpow1 (by norm_num) (by positivity)
      linarith
    linarith
  · have hlt : s.re ≤ 3 / 2 := le_of_lt (not_le.mp h32)
    obtain ⟨hN2, hNtail⟩ := hX₀ N hN
    have hY2 : 2 ≤ Y := by
      have : (2 : ℝ) ≤ (Y : ℝ) := le_trans hN2 hYN
      exact_mod_cast this
    have hN16 : 16 ≤ N := le_trans hX₀16 hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have hYneg : (Y : ℝ) ^ (-η) ≤ (N : ℝ) ^ (-(δ * η)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos δ) hYN (by linarith : -η ≤ 0)
      rw [← Real.rpow_mul hNpos.le] at h1
      simpa only [mul_neg] using h1
    have hqt_le : (q : ℝ) * (2 + |s.im|) ≤ 3 * (N : ℝ) ^ (5 : ℕ) := by
      have hqR : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
      have h1N4 : (1 : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
      calc (q : ℝ) * (2 + |s.im|) ≤ (N : ℝ) * (2 + (N : ℝ) ^ (4 : ℕ)) := by gcongr
        _ ≤ (N : ℝ) * (3 * (N : ℝ) ^ (4 : ℕ)) := by nlinarith
        _ = 3 * (N : ℝ) ^ (5 : ℕ) := by ring
    have hlog_qt : Real.log ((q : ℝ) * (2 + |s.im|)) ≤ Real.log (3 * (N : ℝ) ^ (5 : ℕ)) :=
      Real.log_le_log hbase0 hqt_le
    have hlog_Y : Real.log (Y : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hYpos (by exact_mod_cast hYleN)
    have hlog_qt_nn : 0 ≤ Real.log ((q : ℝ) * (2 + |s.im|)) := Real.log_nonneg hbase
    have hlog_Y_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
    have htail_le_one :
        C_co * (Y : ℝ) ^ (-η) *
          (Real.log ((q : ℝ) * (2 + |s.im|)) + Real.log (Y : ℝ) + 1) *
          (Real.log (Y : ℝ) + 1) ≤ 1 := by
      have hlog3N5_nn : 0 ≤ Real.log (3 * (N : ℝ) ^ (5 : ℕ)) := le_trans hlog_qt_nn hlog_qt
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := le_trans hlog_Y_nn hlog_Y
      have h1 : C_co * (Y : ℝ) ^ (-η) ≤ C_co * (N : ℝ) ^ (-(δ * η)) :=
        mul_le_mul_of_nonneg_left hYneg hC_co.le
      have h2 : Real.log ((q : ℝ) * (2 + |s.im|)) + Real.log (Y : ℝ) + 1 ≤
          Real.log (3 * (N : ℝ) ^ (5 : ℕ)) + Real.log (N : ℝ) + 1 := by linarith
      have h3 : Real.log (Y : ℝ) + 1 ≤ Real.log (N : ℝ) + 1 := by linarith
      have h12 : C_co * (Y : ℝ) ^ (-η) *
          (Real.log ((q : ℝ) * (2 + |s.im|)) + Real.log (Y : ℝ) + 1) ≤
          C_co * (N : ℝ) ^ (-(δ * η)) *
          (Real.log (3 * (N : ℝ) ^ (5 : ℕ)) + Real.log (N : ℝ) + 1) :=
        mul_le_mul h1 h2 (by linarith) (by positivity)
      have h123 := mul_le_mul h12 h3 (by linarith) (by
        have : 0 ≤ C_co * (N : ℝ) ^ (-(δ * η)) := by positivity
        exact mul_nonneg this (by linarith))
      exact le_trans h123 hNtail
    set ℓ : ℝ := Real.log ((q : ℝ) * (2 + |s.im|)) with hℓ
    set K : ℝ := (A + C_eu + 1) * (ℓ + 1) ^ (1 - η) with hK
    have hℓ0 : 0 ≤ ℓ := hlog_qt_nn
    have hpow_ge1 : 1 ≤ (ℓ + 1) ^ (1 - η) := Real.one_le_rpow (by linarith) (by linarith)
    have hK0 : 0 ≤ K := by
      rw [hK]; positivity
    have hK_bd : ∀ y : ℝ, 0 ≤ y → y ≤ 3 / 2 - s.re →
        ‖logDeriv (smoothL χ Y) (hpathS s.im y)‖ ≤ K := by
      intro y hy1 hy2
      have hre1 : 1 / 2 + 2 * η ≤ (hpathS s.im y).re := by rw [hpathS_re]; linarith
      have hre2 : (hpathS s.im y).re ≤ 3 / 2 := by rw [hpathS_re]; linarith
      have him : (hpathS s.im y).im = s.im := hpathS_im s.im y
      have heu := hEu q χ Y (hpathS s.im y) hre1
      have hco := hCo q χ hχ Y hY2 (hpathS s.im y) hre1 hre2
      rw [him] at hco
      have hld := hA q χ hχ (3 / 2 - y) s.im (by linarith) (by linarith)
      have hld_eq : (((3 / 2 - y : ℝ) : ℂ) + (s.im : ℂ) * I) = hpathS s.im y := rfl
      rw [hld_eq] at hld
      have htri : ‖logDeriv (smoothL χ Y) (hpathS s.im y)‖ ≤
          ‖logDeriv χ.LFunction (hpathS s.im y)‖ + C_eu + 1 := by
        have h1 : ‖-logDeriv (smoothL χ Y) (hpathS s.im y)‖ ≤
            ‖(-logDeriv (smoothL χ Y) (hpathS s.im y)) -
              ∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathS s.im y))‖ +
            ‖(∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathS s.im y))) -
              (-logDeriv χ.LFunction (hpathS s.im y))‖ +
            ‖-logDeriv χ.LFunction (hpathS s.im y)‖ := by
          have := norm_add_le
            ((-logDeriv (smoothL χ Y) (hpathS s.im y)) -
              ∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathS s.im y)))
            ((∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathS s.im y))) -
              (-logDeriv χ.LFunction (hpathS s.im y)) + (-logDeriv χ.LFunction (hpathS s.im y)))
          have h2 := norm_add_le
            ((∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathS s.im y))) -
              (-logDeriv χ.LFunction (hpathS s.im y)))
            (-logDeriv χ.LFunction (hpathS s.im y))
          have heq : ((-logDeriv (smoothL χ Y) (hpathS s.im y)) -
              ∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathS s.im y))) +
            ((∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathS s.im y))) -
              (-logDeriv χ.LFunction (hpathS s.im y)) + (-logDeriv χ.LFunction (hpathS s.im y))) =
            -logDeriv (smoothL χ Y) (hpathS s.im y) := by ring
          rw [heq] at this
          linarith
        rw [norm_neg, norm_neg] at h1
        linarith
      calc ‖logDeriv (smoothL χ Y) (hpathS s.im y)‖
          ≤ A * (ℓ + 1) ^ (1 - η) + C_eu + 1 := by linarith
        _ ≤ A * (ℓ + 1) ^ (1 - η) + (C_eu + 1) * (ℓ + 1) ^ (1 - η) := by nlinarith
        _ = K := by rw [hK]; ring
    have hs_eq : hpathS s.im (3 / 2 - s.re) = s := by
      have h0 : (3 / 2 - (3 / 2 - s.re) : ℝ) = s.re := by ring
      rw [hpathS, h0]
      exact Complex.re_add_im s
    have hgron := smoothL_horizontal_gronwall χ Y c_r K s.re s.im (by linarith) hlt
      (hR q χ Y _ (by rw [hpathS_re]; linarith)) hK_bd
    rw [hs_eq] at hgron
    have h2 : K * (3 / 2 - s.re) ≤ η' * ℓ + (η' + C₀) := by
      have h3 : K * (3 / 2 - s.re) ≤ K * 1 := mul_le_mul_of_nonneg_left (by linarith) hK0
      have h4 := habs (ℓ + 1) (by linarith)
      rw [hK] at h3 ⊢
      linarith
    have h5 : Real.exp (K * (3 / 2 - s.re)) ≤
        Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
      calc Real.exp (K * (3 / 2 - s.re)) ≤ Real.exp (η' * ℓ + (η' + C₀)) := Real.exp_le_exp.mpr h2
        _ = Real.exp (η' + C₀) * Real.exp (ℓ * η') := by rw [Real.exp_add]; ring_nf
        _ = Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
            rw [Real.rpow_def_of_pos hbase0]
    calc ‖smoothL χ Y s‖ ≤ c_r * Real.exp (K * (3 / 2 - s.re)) := hgron
      _ ≤ c_r * (Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η') :=
          mul_le_mul_of_nonneg_left h5 (by linarith)
      _ = c_r * Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by ring

end SoundararajanHarperBV
