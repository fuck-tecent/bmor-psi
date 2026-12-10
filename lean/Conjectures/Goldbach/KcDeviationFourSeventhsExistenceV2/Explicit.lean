import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.Core

/-!
Smooth-window circle method under GRH for short windows of length W = M^beta
(beta > 11/20, covering 5/8 < beta < 1) along shifted prime powers M +- 2 r^d.
-/

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase unitMean coefficient)
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace KcWPM


-- =========================================================================
-- Section 3: Short-interval smoothed exponential sum bound under GRH
-- =========================================================================

lemma sharp_step_ibp {a b x₀ : ℝ} (hab : a ≤ b) (hx0 : x₀ < a)
    {g g' : ℝ → ℂ} (hg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hga : g a = 0) (hgb : g b = 0) (n : ℕ) :
    (∫ t in a..b, (-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0)) =
      if a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b then g (n : ℝ) else 0 := by
  have hint_ind : ∀ u v : ℝ, IntervalIntegrable
      (fun t => (-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0)) volume u v := by
    intro u v
    have heq : (fun t => (-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0)) =
        Set.indicator {t : ℝ | x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t} (fun t => -g' t) := by
      funext t
      by_cases h : x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
    rw [heq]
    have hms : MeasurableSet {t : ℝ | x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t} :=
      (MeasurableSet.const (x₀ < (n : ℝ))).inter measurableSet_Ici
    have hc := (hg'.neg).intervalIntegrable (μ := volume) u v
    exact ⟨hc.1.indicator hms, hc.2.indicator hms⟩
  by_cases hlo : (n : ℝ) < a
  · have hnot : ¬ (a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) := fun h => by linarith [h.1]
    rw [ite_eq_right hnot]
    by_cases hnx0 : x₀ < (n : ℝ)
    · have hcongr : (∫ t in a..b, (-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0)) =
          ∫ t in a..b, (-g' t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hab] at ht
        rw [ite_eq_left ⟨hnx0, by linarith [ht.1]⟩, mul_one]
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -g t) (f' := fun t => -g' t) (fun t ht => (hg t ht).neg)
        (hg'.neg.intervalIntegrable (μ := volume) a b)
      rw [hftc, hga, hgb]; simp
    · apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall fun t _ => ?_
      rw [ite_eq_right (fun h => hnx0 h.1), mul_zero]
  · push Not at hlo
    by_cases hhi : (n : ℝ) ≤ b
    · rw [ite_eq_left ⟨hlo, hhi⟩]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_ind a (n : ℝ)) (hint_ind (n : ℝ) b)]
      have hL : (∫ t in a..(n : ℝ), (-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0)) = 0 := by
        apply intervalIntegral.integral_zero_ae
        have hae : ∀ᵐ t ∂volume, t ≠ (n : ℝ) :=
          compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (n : ℝ))
        filter_upwards [hae] with t htne ht
        rw [Set.uIoc_of_le hlo] at ht
        have hlt : t < (n : ℝ) := lt_of_le_of_ne ht.2 htne
        rw [ite_eq_right (fun h => by linarith [h.2]), mul_zero]
      have hR : (∫ t in (n : ℝ)..b, (-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0)) =
          g (n : ℝ) := by
        have hcongr : (∫ t in (n : ℝ)..b,
            (-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0)) =
            ∫ t in (n : ℝ)..b, (-g' t) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hhi] at ht
          rw [ite_eq_left ⟨by linarith, ht.1⟩, mul_one]
        rw [hcongr]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => -g t) (f' := fun t => -g' t)
          (fun t ht => by
            rw [Set.uIcc_of_le hhi] at ht
            exact (hg t (by rw [Set.uIcc_of_le hab]; exact ⟨by linarith [ht.1], ht.2⟩)).neg)
          (hg'.neg.intervalIntegrable (μ := volume) (n : ℝ) b)
        rw [hftc, hgb]; simp
      rw [hL, hR, zero_add]
    · push Not at hhi
      have hnot : ¬ (a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) := fun h => by linarith [h.2]
      rw [ite_eq_right hnot]
      apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le hab] at ht
      rw [ite_eq_right (fun h => by linarith [h.2, ht.2]), mul_zero]

lemma hasDerivAt_ofReal_cpow_pos {t : ℝ} (ht : 0 < t) (ρ : ℂ) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ ρ) (ρ * (t : ℂ) ^ (ρ - 1)) t := by
  have heq : (fun u : ℝ => (u : ℂ) ^ ρ) =ᶠ[nhds t] fun u : ℝ => Complex.exp ((Real.log u : ℂ) * ρ) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hupos : 0 < u := Set.mem_Ioi.mp hu
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hupos.ne'),
      ← Complex.ofReal_log hupos.le]
  have hlog : HasDerivAt (fun u : ℝ => (Real.log u : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
    (Real.hasDerivAt_log ht.ne').ofReal_comp
  have hmul : HasDerivAt (fun u : ℝ => (Real.log u : ℂ) * ρ) (((t⁻¹ : ℝ) : ℂ) * ρ) t :=
    hlog.mul_const ρ
  have hexp : HasDerivAt (fun u : ℝ => Complex.exp ((Real.log u : ℂ) * ρ))
      (Complex.exp ((Real.log t : ℂ) * ρ) * (((t⁻¹ : ℝ) : ℂ) * ρ)) t := hmul.cexp
  refine (hexp.congr_of_eventuallyEq heq).congr_deriv ?_
  have hcp1 : (t : ℂ) ^ (ρ - 1) = Complex.exp ((Real.log t : ℂ) * ρ) * ((t⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      ← Complex.ofReal_log ht.le, mul_sub, mul_one, Complex.exp_sub,
      ← Complex.ofReal_exp, Real.exp_log ht, Complex.ofReal_inv, div_eq_mul_inv]
  rw [hcp1]; ring

lemma ibp_cpow_zero {a b x₀ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g g' : ℝ → ℂ} (hg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hga : g a = 0) (hgb : g b = 0)
    {ρ : ℂ} (hρ : ρ ≠ 0) :
    (∫ t in a..b, (-g' t) * ((((t : ℂ) ^ ρ - (x₀ : ℂ) ^ ρ) / ρ))) =
      ∫ t in a..b, g t * (t : ℂ) ^ (ρ - 1) := by
  have hv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => ((u : ℂ) ^ ρ - (x₀ : ℂ) ^ ρ) / ρ) ((t : ℂ) ^ (ρ - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have hdiv := ((hasDerivAt_ofReal_cpow_pos htpos ρ).sub_const ((x₀ : ℂ) ^ ρ)).div_const ρ
    refine hdiv.congr_deriv ?_
    field_simp [hρ]
  have hv'_cont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (ρ - 1)) (Set.Icc a b) := fun t ht =>
    (hasDerivAt_ofReal_cpow_pos (lt_of_lt_of_le ha ht.1) (ρ - 1)).continuousAt.continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g) (u' := g')
    (v := fun u : ℝ => ((u : ℂ) ^ ρ - (x₀ : ℂ) ^ ρ) / ρ)
    (v' := fun u : ℝ => (u : ℂ) ^ (ρ - 1))
    hg hv (hg'.intervalIntegrable (μ := volume) a b)
    (hv'_cont.intervalIntegrable_of_Icc hab)
  rw [hga, hgb, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hneg : (∫ t in a..b, (-g' t) * (((t : ℂ) ^ ρ - (x₀ : ℂ) ^ ρ) / ρ)) =
      -(∫ t in a..b, g' t * (((t : ℂ) ^ ρ - (x₀ : ℂ) ^ ρ) / ρ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hneg, hibp]

lemma ibp_linear_zero {a b x₀ : ℝ}
    {g g' : ℝ → ℂ} (hg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hga : g a = 0) (hgb : g b = 0) :
    (∫ t in a..b, (-g' t) * ((t - x₀ : ℝ) : ℂ)) = ∫ t in a..b, g t := by
  have hv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun u : ℝ => ((u - x₀ : ℝ) : ℂ)) (1 : ℂ) t := by
    intro t _
    exact ((hasDerivAt_id t).sub_const x₀).ofReal_comp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g) (u' := g') (v := fun u : ℝ => ((u - x₀ : ℝ) : ℂ)) (v' := fun _ => (1 : ℂ))
    hg hv (hg'.intervalIntegrable (μ := volume) a b) intervalIntegrable_const
  simp only [mul_one, hga, hgb, zero_mul, sub_self, zero_sub] at hibp
  have hneg : (∫ t in a..b, (-g' t) * ((t - x₀ : ℝ) : ℂ)) =
      -(∫ t in a..b, g' t * ((t - x₀ : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hneg, hibp]

set_option maxHeartbeats 1200000 in
lemma primitive_smoothed_char_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {M : ℕ} (hMeven : Even M) {W η : ℝ}
    (hx : 16 ≤ (M : ℝ) / 2) (hWsq : Real.sqrt ((M : ℝ) / 2) ≤ W)
    (hWx : W ≤ (M : ℝ) / 10) (hqx : (q : ℝ) ≤ (M : ℝ) / 2) (hη : |η| ≤ 1 / 2) :
    ‖DigitGoldbachInducedCharacter.centeredPrime χ (winI M W)
      (fun t p => (bumpW ((M : ℝ) / 2) W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * t))
      (VΦ M W) η‖ ≤
      200000 * Real.sqrt ((M : ℝ) / 2) * (1 + 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2)) *
        (zetaLowZeroConst + 6 * Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2) := by
  classical
  set x : ℝ := (M : ℝ) / 2 with hx_def
  have hxpos : 0 < x := by linarith
  have hsqx : 4 ≤ Real.sqrt x := by
    have : Real.sqrt 16 = 4 := by norm_num
    rw [← this]; exact Real.sqrt_le_sqrt hx
  have hsqx_pos : 0 < Real.sqrt x := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hWpos : 0 < W := by linarith
  have hWx5 : W ≤ x / 5 := by linarith
  have hWx4 : W ≤ x / 4 := by linarith
  have hWM : W + 2 ≤ x := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set x₀ : ℝ := x - 2 * W
  have hx0_ge : 4 ≤ x₀ := by linarith
  have hx0_lt : x₀ < x - W := by linarith
  set δ : ℝ := 1 / (100 * x)
  have hδpos : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := by dsimp only [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  set T : ℝ := x ^ 4
  have hT2 : 2 ≤ T := by
    have : (16 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    linarith
  set Nmax : ℕ := ⌊4 * x⌋₊
  -- Smooth test function g(t) = bump((t-x)/W) * phase(η * t)
  let g : ℝ → ℂ := fun t => (bumpW x W t : ℂ) * phase (η * t)
  let g' : ℝ → ℂ := fun t =>
    ((bump' ((t - x) / W) / W : ℝ) : ℂ) * phase (η * t) +
    (bumpW x W t : ℂ) * (((2 * Real.pi * η : ℝ) : ℂ) * Complex.I * phase (η * t))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ => (u - x) / W) (1 / W) t := by
      simpa using ((hasDerivAt_id t).sub_const x).div_const W
    have hb : HasDerivAt (fun u : ℝ => bumpW x W u) (bump' ((t - x) / W) / W) t := by
      have hc := (hasDerivAt_bump ((t - x) / W)).comp t hlin
      rw [Function.comp_def] at hc
      exact hc.congr_deriv (by ring)
    have hph : HasDerivAt (fun u : ℝ => phase (η * u))
        (((2 * Real.pi * η : ℝ) : ℂ) * Complex.I * phase (η * t)) t := by
      have hl : HasDerivAt (fun u : ℝ => (((2 * Real.pi * (η * u) : ℝ) : ℂ)) * Complex.I)
          (((2 * Real.pi * η : ℝ) : ℂ) * Complex.I) t := by
        have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * (η * u)) (2 * Real.pi * η) t := by
          have := ((hasDerivAt_id t).const_mul η).const_mul (2 * Real.pi)
          exact this.congr_deriv (by ring)
        exact h1.ofReal_comp.mul_const Complex.I
      have hce := hl.cexp
      exact hce.congr_deriv (by unfold phase; ring)
    exact hb.ofReal_comp.mul hph
  have hg'_cont : Continuous g' := by
    dsimp only [g', bumpW, phase]
    have c1 : Continuous (fun t : ℝ => (((bump' ((t - x) / W) / W : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp ((continuous_bump'.comp (by fun_prop)).div_const W)
    have c2 : Continuous (fun t : ℝ => (bump ((t - x) / W) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_bump.comp (by fun_prop))
    have c3 : Continuous (fun t : ℝ => Complex.exp (((2 * Real.pi * (η * t) : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact (c1.mul c3).add (c2.mul (continuous_const.mul c3))
  have hg_end : g (x - W) = 0 ∧ g (x + W) = 0 := by
    dsimp only [g, bumpW]
    rw [show (x - W - x) / W = -1 by field_simp [hWpos.ne']; ring,
      show (x + W - x) / W = 1 by field_simp [hWpos.ne']; ring,
      bump_eq_zero_of_abs_ge (by norm_num), bump_eq_zero_of_abs_ge (by norm_num)]
    simp
  have hg'_norm : ∀ t : ℝ, ‖g' t‖ ≤ 8 / W + 2 * Real.pi * |η| := by
    intro t
    dsimp only [g', bumpW]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖((bump' ((t - x) / W) / W : ℝ) : ℂ) * phase (η * t)‖ ≤ 8 / W := by
      rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hWpos]
      exact div_le_div_of_nonneg_right (abs_bump'_le _) hWpos.le
    have h2 : ‖(bump ((t - x) / W) : ℂ) * (((2 * Real.pi * η : ℝ) : ℂ) * Complex.I * phase (η * t))‖ ≤
        2 * Real.pi * |η| := by
      rw [norm_mul, norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      calc |bump ((t - x) / W)| * (2 * Real.pi * |η|) ≤ 1 * (2 * Real.pi * |η|) :=
            mul_le_mul_of_nonneg_right (abs_bump_le_one _) (by positivity)
        _ = 2 * Real.pi * |η| := one_mul _
    linarith
  -- Canonical zero finset Z for height T = x^4
  obtain ⟨Z, hZspec⟩ := exists_nontrivial_character_zero_finset χ T
  have hZre : ∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0 := by
    intro ρ hρ
    have hs := (hZspec ρ).mp hρ
    exact ⟨LFunction_eq_zero_re q χ ρ hs.1 hs.2.1 hs.2.2.2, hs.2.2.1, hs.2.2.2⟩
  -- Define sharp sum, main term, and zero sum as functions of t ∈ [x - W, x + W]
  let S_sharp : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc 1 Nmax,
      if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0
  let MainT : ℝ → ℂ := fun t => if q = 1 then ((t - x₀ : ℝ) : ℂ) * mellin δ 1 else 0
  let ZeroT : ℝ → ℂ := fun t =>
    ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
      ((((t : ℂ) ^ ρ - (x₀ : ℂ) ^ ρ) * mellin δ ρ) / ρ)
  -- Pointwise bound on ‖S_sharp t - (MainT t - ZeroT t)‖ for t ∈ [x - W, x + W]
  set Llog : ℝ := Real.log (96 * (q : ℝ) * (T + 4))
  have hLlog_ge : 1 ≤ Llog := by
    dsimp only [Llog]
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [hT2, hq1]
  have hpt_err : ∀ t ∈ Set.Icc (x - W) (x + W),
      ‖S_sharp t - (MainT t - ZeroT t)‖ ≤ 13 * Llog + 15 := by
    intro t ht
    have hh_pos : 0 < t - x₀ := by linarith [ht.1]
    have hh_le : t - x₀ ≤ x₀ := by linarith [ht.2]
    have hxh : x₀ + (t - x₀) ≤ 3 * x := by linarith [ht.2]
    have hcomp := norm_mangoldtSum_diff_sub_sharp_le χ (X := x) (x := x₀) (h := t - x₀) (δ := δ)
      (by linarith) hx0_ge hh_pos hxh rfl
    have heq_t : x₀ + (t - x₀) = t := by ring
    rw [heq_t] at hcomp
    obtain ⟨Zt, hZtspec, hef⟩ := smoothed_diff_explicit_formula LFunction_eq_zero_re χ hχ
      hx0_ge hh_pos hh_le hδpos hδ4 hT2
    rw [heq_t] at hef
    have hZt_eq : Zt = Z := by
      ext s; rw [hZtspec s, hZspec s]
    rw [hZt_eq] at hef
    have htri : ‖S_sharp t - (MainT t - ZeroT t)‖ ≤
        ‖mangoldtSum χ (difference (Real.log t) δ (Real.log x₀) δ) - S_sharp t‖ +
        ‖mangoldtSum χ (difference (Real.log t) δ (Real.log x₀) δ) - (MainT t - ZeroT t)‖ := by
      have h1 := norm_sub_le
        (mangoldtSum χ (difference (Real.log t) δ (Real.log x₀) δ) - (MainT t - ZeroT t))
        (mangoldtSum χ (difference (Real.log t) δ (Real.log x₀) δ) - S_sharp t)
      have h2 : (mangoldtSum χ (difference (Real.log t) δ (Real.log x₀) δ) - (MainT t - ZeroT t)) -
          (mangoldtSum χ (difference (Real.log t) δ (Real.log x₀) δ) - S_sharp t) =
          S_sharp t - (MainT t - ZeroT t) := by ring
      rw [h2] at h1
      linarith
    -- Bound the pieces of hcomp and hef
    have h4x_le : Real.log (4 * x) ≤ Llog := by
      apply Real.log_le_log (by positivity)
      have h1 : x ≤ x ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      dsimp only [T]; nlinarith [hq1, h1]
    have ht_le : Real.log t ≤ Llog := by
      apply Real.log_le_log (by linarith [ht.1])
      have h1 : t ≤ 4 * x := by linarith [ht.2]
      have h2 : x ≤ x ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      dsimp only [T]; nlinarith [hq1, h1, h2]
    have hqT_le : Real.log ((q : ℝ) * T) ≤ Llog := by
      apply Real.log_le_log (by positivity)
      dsimp only [T]; nlinarith [hq1, hT2]
    have hexp_δ : Real.exp (δ / 2) ≤ 2 := by
      have h1 : δ / 2 ≤ 1 / 2 := by linarith
      calc Real.exp (δ / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h1
        _ ≤ 2 := by
            have := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 1) (by norm_num) (by norm_num)
            simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
              pow_one, Nat.factorial_one, mul_one] at this
            norm_num at this; linarith [(abs_le.mp this).2]
    have htail_small : (8 * Real.sqrt t * Real.exp (δ / 2) / δ ^ 2) *
        (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) ≤ Llog + 6 := by
      have hsqt : Real.sqrt t ≤ 2 * Real.sqrt x := by
        have ht4 : t ≤ 4 * x := by linarith [ht.2]
        calc Real.sqrt t ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt ht4
          _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      have hδ2 : 1 / δ ^ 2 = 10000 * x ^ 2 := by dsimp only [δ]; field_simp [hxpos.ne']; ring
      have hT2_eq : T ^ 2 = x ^ 8 := by dsimp only [T]; ring
      have hcoef : (8 * Real.sqrt t * Real.exp (δ / 2) / δ ^ 2) * (8 / T ^ 2) ≤ 1 := by
        have hnum : 8 * Real.sqrt t * Real.exp (δ / 2) ≤ 32 * Real.sqrt x := by
          calc 8 * Real.sqrt t * Real.exp (δ / 2)
              ≤ 8 * (2 * Real.sqrt x) * 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hsqt (by norm_num)) hexp_δ
                  (Real.exp_pos _).le (by positivity)
            _ = 32 * Real.sqrt x := by ring
        have hx11 : 2560000 * Real.sqrt x ≤ x ^ 6 := by
          have hsqle : Real.sqrt x ≤ x := by
            calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
              _ = x := Real.sqrt_sq hxpos.le
          have hx5 : (16 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
          have h165 : (1048576 : ℝ) ≤ x ^ 5 := by norm_num at hx5; linarith
          have h4 : 2560000 ≤ x ^ 5 * Real.sqrt x := by nlinarith [h165, hsqx]
          have hx11_2 : 2560000 * Real.sqrt x ≤ x ^ 5 * Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_right h4 hsqx_pos.le
          have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
          have : x ^ 5 * Real.sqrt x * Real.sqrt x = x ^ 6 := by
            calc x ^ 5 * Real.sqrt x * Real.sqrt x = x ^ 5 * (Real.sqrt x * Real.sqrt x) := by ring
              _ = x ^ 5 * x := by rw [hxx]
              _ = x ^ 6 := by ring
          linarith
        have hrewrite : (8 * Real.sqrt t * Real.exp (δ / 2) / δ ^ 2) * (8 / T ^ 2) =
            (8 * Real.sqrt t * Real.exp (δ / 2)) * (1 / δ ^ 2) * (8 / T ^ 2) := by ring
        rw [hrewrite, hδ2, hT2_eq]
        calc (8 * Real.sqrt t * Real.exp (δ / 2)) * (10000 * x ^ 2) * (8 / x ^ 8)
            ≤ (32 * Real.sqrt x) * (10000 * x ^ 2) * (8 / x ^ 8) := by gcongr
          _ = 2560000 * Real.sqrt x / x ^ 6 := by field_simp [hxpos.ne']; ring
          _ ≤ 1 := (div_le_one (pow_pos hxpos 6)).mpr hx11
      have hlog_pos : 0 ≤ Real.log ((q : ℝ) * T) + 6 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (q : ℝ) * T by nlinarith [hq1, hT2])
        linarith
      calc (8 * Real.sqrt t * Real.exp (δ / 2) / δ ^ 2) * (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2)
          = ((8 * Real.sqrt t * Real.exp (δ / 2) / δ ^ 2) * (8 / T ^ 2)) * (Real.log ((q : ℝ) * T) + 6) := by ring
        _ ≤ 1 * (Real.log ((q : ℝ) * T) + 6) := mul_le_mul_of_nonneg_right hcoef hlog_pos
        _ ≤ Llog + 6 := by linarith
    have hcomp' : ‖mangoldtSum χ (difference (Real.log t) δ (Real.log x₀) δ) - S_sharp t‖ ≤ 6 * Real.log (4 * x) :=
      hcomp
    have hef' : ‖mangoldtSum χ (difference (Real.log t) δ (Real.log x₀) δ) - (MainT t - ZeroT t)‖ ≤
        5 * (Real.log t + δ - 1 / 8) +
        (8 * Real.sqrt t * Real.exp (δ / 2) / δ ^ 2) * (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) := hef
    linarith
  -- Integrate (-g' t) * (S_sharp t - (MainT t - ZeroT t)) over [x - W, x + W]
  have hint_S : IntervalIntegrable (fun t => (-g' t) * S_sharp t) volume (x - W) (x + W) := by
    have heq : (fun t => (-g' t) * S_sharp t) = ∑ n ∈ Finset.Icc 1 Nmax, fun t =>
        (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        ((-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0)) := by
      funext t; rw [Finset.sum_apply]; dsimp only [S_sharp]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [heq]
    refine IntervalIntegrable.sum _ fun n _ => ?_
    have hind : IntervalIntegrable
        (fun t => (-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0))
        volume (x - W) (x + W) := by
      have he : (fun t => (-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0)) =
          Set.indicator {t : ℝ | x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t} (fun t => -g' t) := by
        funext t; by_cases h : x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t <;> simp [Set.indicator, h]
      rw [he]
      have hms : MeasurableSet {t : ℝ | x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t} :=
        (MeasurableSet.const _).inter measurableSet_Ici
      have hc := hg'_cont.neg.intervalIntegrable (μ := volume) (x - W) (x + W)
      exact ⟨hc.1.indicator hms, hc.2.indicator hms⟩
    exact hind.const_mul _
  have hint_M : IntervalIntegrable (fun t => (-g' t) * MainT t) volume (x - W) (x + W) := by
    dsimp only [MainT]
    by_cases hqeq : q = 1
    · simp only [hqeq, ↓reduceIte]
      have hc : Continuous (fun t : ℝ => (-g' t) * (((t - x₀ : ℝ) : ℂ) * mellin δ 1)) :=
        hg'_cont.neg.mul ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
      exact hc.intervalIntegrable (μ := volume) (x - W) (x + W)
    · simp only [hqeq, ↓reduceIte, mul_zero]; exact intervalIntegrable_const
  have hint_Z : IntervalIntegrable (fun t => (-g' t) * ZeroT t) volume (x - W) (x + W) := by
    have hcont : ContinuousOn (fun t => (-g' t) * ZeroT t) (Set.Icc (x - W) (x + W)) := by
      refine hg'_cont.neg.continuousOn.mul ?_
      refine continuousOn_finsetSum _ fun ρ _ => ?_
      refine continuousOn_const.mul (((ContinuousOn.sub ?_ continuousOn_const).mul continuousOn_const).div_const ρ)
      intro t ht
      exact (hasDerivAt_ofReal_cpow_pos (by linarith [ht.1]) ρ).continuousAt.continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc (by linarith)
  -- Evaluate the three integrals
  have hMhalf : ((M / 2 : ℕ) : ℝ) = x := by
    obtain ⟨k, rfl⟩ := hMeven
    have : (k + k) / 2 = k := by omega
    rw [this]; dsimp only [x]; push_cast; ring
  have hval_S : (∫ t in (x - W)..(x + W), (-g' t) * S_sharp t) =
      ∑ n ∈ winI M W, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * g (n : ℝ) := by
    have heq : (fun t => (-g' t) * S_sharp t) = fun t => ∑ n ∈ Finset.Icc 1 Nmax,
        (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        ((-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0)) := by
      funext t; dsimp only [S_sharp]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> ring
    rw [heq, intervalIntegral.integral_finsetSum]
    swap
    · intro n _
      have he : (fun t => (-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0)) =
          Set.indicator {t : ℝ | x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t} (fun t => -g' t) := by
        funext t; by_cases h : x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t <;> simp [Set.indicator, h]
      have hms : MeasurableSet {t : ℝ | x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t} :=
        (MeasurableSet.const _).inter measurableSet_Ici
      have hc := hg'_cont.neg.intervalIntegrable (μ := volume) (x - W) (x + W)
      have hind : IntervalIntegrable
          (fun t => (-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0))
          volume (x - W) (x + W) := by rw [he]; exact ⟨hc.1.indicator hms, hc.2.indicator hms⟩
      exact hind.const_mul _
    have hterm : ∀ n ∈ Finset.Icc 1 Nmax,
        (∫ t in (x - W)..(x + W),
          (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
          ((-g' t) * (if x₀ < (n : ℝ) ∧ (n : ℝ) ≤ t then (1 : ℂ) else 0))) =
        if x - W ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + W then
          χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * g (n : ℝ) else 0 := by
      intro n _
      rw [intervalIntegral.integral_const_mul,
        sharp_step_ibp (by linarith) hx0_lt (fun t _ => hg_deriv t) hg'_cont hg_end.1 hg_end.2 n]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 Nmax).filter (fun n : ℕ => x - W ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + W) =
        winI M W := by
      have hF_le : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hWpos.le
      have hF_gt : W < (⌊W⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one W
      have hM2F : ⌊W⌋₊ + 1 ≤ M / 2 := by
        have : ((⌊W⌋₊ + 1 : ℕ) : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by rw [hMhalf]; push_cast; linarith
        exact_mod_cast this
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, winI]
      constructor
      · intro ⟨_, h1, h2⟩
        have hlo : M / 2 - ⌊W⌋₊ ≤ n := by
          by_contra hlt
          have : n + ⌊W⌋₊ + 1 ≤ M / 2 := by omega
          have : (n : ℝ) + (⌊W⌋₊ : ℝ) + 1 ≤ x := by rw [← hMhalf]; exact_mod_cast this
          linarith
        have hhi : n ≤ M / 2 + ⌊W⌋₊ := by
          by_contra hlt
          have : M / 2 + ⌊W⌋₊ + 1 ≤ n := by omega
          have : x + (⌊W⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by rw [← hMhalf]; exact_mod_cast this
          linarith
        exact ⟨hlo, hhi⟩
      · intro ⟨h1, h2⟩
        have hn1 : 1 ≤ n := by omega
        have hlo : x - W ≤ (n : ℝ) := by
          have : ((M / 2 - ⌊W⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
          rw [Nat.cast_sub (by omega), hMhalf] at this; linarith
        have hhi : (n : ℝ) ≤ x + W := by
          have : (n : ℝ) ≤ ((M / 2 + ⌊W⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
          rw [Nat.cast_add, hMhalf] at this; linarith
        have hnN : n ≤ Nmax := Nat.le_floor (by linarith)
        exact ⟨⟨hn1, hnN⟩, hlo, hhi⟩
    rw [hfilt]
  have hval_M : (∫ t in (x - W)..(x + W), (-g' t) * MainT t) =
      if q = 1 then mellin δ 1 * Vint x W η else 0 := by
    dsimp only [MainT]
    by_cases hqeq : q = 1
    · simp only [hqeq, ↓reduceIte]
      have hcongr : (∫ t in (x - W)..(x + W), (-g' t) * (((t - x₀ : ℝ) : ℂ) * mellin δ 1)) =
          mellin δ 1 * ∫ t in (x - W)..(x + W), (-g' t) * ((t - x₀ : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => by ring
      have hlin_int := ibp_linear_zero (a := x - W) (b := x + W) (x₀ := x₀)
        (g := g) (g' := g') (fun t _ => hg_deriv t) hg'_cont hg_end.1 hg_end.2
      rw [hcongr, hlin_int]
      exact congrArg (mellin δ 1 * ·) (by
        unfold Vint
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp only [g]; rw [mul_comm η t])
    · simp only [hqeq, ↓reduceIte, mul_zero, intervalIntegral.integral_zero]
  have hval_Z : (∫ t in (x - W)..(x + W), (-g' t) * ZeroT t) =
      ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * mellin δ ρ * oscInt x W η ρ := by
    have heq : (fun t => (-g' t) * ZeroT t) = fun t => ∑ ρ ∈ Z,
        (((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * mellin δ ρ) *
        ((-g' t) * (((t : ℂ) ^ ρ - (x₀ : ℂ) ^ ρ) / ρ)) := by
      funext t; dsimp only [ZeroT]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [heq, intervalIntegral.integral_finsetSum]
    swap
    · intro ρ _
      have hc : ContinuousOn (fun t : ℝ => (-g' t) * (((t : ℂ) ^ ρ - (x₀ : ℂ) ^ ρ) / ρ))
          (Set.Icc (x - W) (x + W)) := by
        refine hg'_cont.neg.continuousOn.mul ((ContinuousOn.sub ?_ continuousOn_const).div_const ρ)
        intro t ht
        exact (hasDerivAt_ofReal_cpow_pos (by linarith [ht.1]) ρ).continuousAt.continuousWithinAt
      exact (hc.intervalIntegrable_of_Icc (by linarith)).const_mul _
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρne : ρ ≠ 0 := fun h0 => by have := (hZre ρ hρ).1; simp [h0] at this
    have hcp_int := ibp_cpow_zero (a := x - W) (b := x + W) (x₀ := x₀) (by linarith) (by linarith)
      (g := g) (g' := g') (fun t _ => hg_deriv t) hg'_cont hg_end.1 hg_end.2 hρne
    rw [intervalIntegral.integral_const_mul, hcp_int]
    exact congrArg ((((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * mellin δ ρ) * ·) rfl
  -- Bound the integral of the explicit-formula error
  have hint_err : ‖(∫ t in (x - W)..(x + W), (-g' t) * S_sharp t) -
      ((∫ t in (x - W)..(x + W), (-g' t) * MainT t) -
       (∫ t in (x - W)..(x + W), (-g' t) * ZeroT t))‖ ≤
      (16 + 4 * Real.pi * W * |η|) * (13 * Llog + 15) := by
    rw [← intervalIntegral.integral_sub hint_M hint_Z,
      ← intervalIntegral.integral_sub hint_S (hint_M.sub hint_Z)]
    have heq : (fun t => (-g' t) * S_sharp t - ((-g' t) * MainT t - (-g' t) * ZeroT t)) =
        fun t => (-g' t) * (S_sharp t - (MainT t - ZeroT t)) := by funext t; ring
    rw [heq]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - W) (b := x + W)
      (f := fun t => -g' t * (S_sharp t - (MainT t - ZeroT t)))
      (C := (8 / W + 2 * Real.pi * |η|) * (13 * Llog + 15)) fun t ht => by
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [norm_mul, norm_neg]
        exact mul_le_mul (hg'_norm t) (hpt_err t ⟨ht.1.le, ht.2⟩) (norm_nonneg _) (by positivity)
    refine hbd.trans_eq ?_
    rw [show x + W - (x - W) = 2 * W by ring, show |2 * W| = 2 * W from abs_of_pos (by positivity)]
    field_simp [hWpos.ne']; ring
  -- Bound the zero integral sum
  have hZ_bd : ‖∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * mellin δ ρ * oscInt x W η ρ‖ ≤
      120000 * Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x) * (zetaLowZeroConst + 5 * Llog) := by
    calc ‖∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * mellin δ ρ * oscInt x W η ρ‖
        ≤ ∑ ρ ∈ Z, ‖((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * mellin δ ρ * oscInt x W η ρ‖ :=
          norm_sum_le _ _
      _ = ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * ‖mellin δ ρ‖ * ‖oscInt x W η ρ‖ := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast]
      _ ≤ _ := sum_zero_oscInt_le χ hχ hx hW1 hWx4 hδpos hδ4 hT2 Z hZre
  -- Prime-power difference: ∑_{n ∈ winI} χ(n) Λ(n) g(n) vs ∑_{p ∈ (winI).filter Prime} χ(p) g(p) log p
  have hpp_bd : ‖(∑ p ∈ (winI M W).filter Nat.Prime,
        χ (p : ZMod q) * ((bumpW x W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * η)) *
          (Real.log (p : ℝ) : ℂ)) -
      (∑ n ∈ winI M W, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * g (n : ℝ))‖ ≤
      2 * Real.sqrt (2 * x) * Real.log (2 * x) := by
    have heq_p : (∑ p ∈ (winI M W).filter Nat.Prime,
        χ (p : ZMod q) * ((bumpW x W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * η)) *
          (Real.log (p : ℝ) : ℂ)) =
        ∑ n ∈ winI M W, χ (n : ZMod q) * (KcNPS.w n : ℂ) * g (n : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold KcNPS.w
      split_ifs with hp
      · dsimp only [g, DigitGoldbachPrimeGrid.phase, phase]
        rw [mul_comm (n : ℝ) η]; ring
      · simp
    rw [heq_p, ← Finset.sum_sub_distrib]
    set Xtop : ℕ := ⌊2 * x⌋₊
    have hsubX : winI M W ⊆ Finset.range (Xtop + 1) := by
      intro n hn
      rw [Finset.mem_range]
      have h2 := (Finset.mem_Icc.mp hn).2
      have hnr : (n : ℝ) ≤ x + W := by
        have hF : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hWpos.le
        have : (n : ℝ) ≤ ((M / 2 + ⌊W⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
        rw [Nat.cast_add, hMhalf] at this; linarith
      have : n ≤ Xtop := Nat.le_floor (by linarith)
      omega
    have hXtop_ge : (1 : ℝ) ≤ (Xtop : ℝ) := by
      have : 1 ≤ Xtop := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    have hXtop_le : (Xtop : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
    calc ‖∑ n ∈ winI M W, (χ (n : ZMod q) * (KcNPS.w n : ℂ) * g (n : ℝ) -
            χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * g (n : ℝ))‖
        ≤ ∑ n ∈ winI M W, ‖χ (n : ZMod q) * (KcNPS.w n : ℂ) * g (n : ℝ) -
            χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * g (n : ℝ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ winI M W, (ArithmeticFunction.vonMangoldt n - KcNPS.w n) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hfac : χ (n : ZMod q) * (KcNPS.w n : ℂ) * g (n : ℝ) -
              χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * g (n : ℝ) =
              -(χ (n : ZMod q) * g (n : ℝ) * (((ArithmeticFunction.vonMangoldt n - KcNPS.w n : ℝ) : ℂ))) := by
            push_cast; ring
          have hle_w : KcNPS.w n ≤ ArithmeticFunction.vonMangoldt n := KcSq.primepower_kW_le n
          rw [hfac, norm_neg, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr hle_w)]
          have hg1 : ‖g (n : ℝ)‖ ≤ 1 := by
            dsimp only [g]; rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact abs_bump_le_one _
          have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          have h1 : ‖χ (n : ZMod q)‖ * ‖g (n : ℝ)‖ ≤ 1 :=
            (mul_le_mul hχ1 hg1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          exact mul_le_of_le_one_left (sub_nonneg.mpr (KcSq.primepower_kW_le n)) h1
      _ ≤ ∑ n ∈ Finset.range (Xtop + 1), (ArithmeticFunction.vonMangoldt n - KcNPS.w n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubX fun n _ _ =>
            sub_nonneg.mpr (KcSq.primepower_kW_le n)
      _ = Chebyshev.psi (Xtop : ℝ) - Chebyshev.theta (Xtop : ℝ) := KcSq.primepower_np_sum Xtop
      _ ≤ 2 * Real.sqrt (Xtop : ℝ) * Real.log (Xtop : ℝ) := Chebyshev.psi_sub_theta_le hXtop_ge
      _ ≤ 2 * Real.sqrt (2 * x) * Real.log (2 * x) := by
          have h1 : Real.sqrt (Xtop : ℝ) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hXtop_le
          have h2 : Real.log (Xtop : ℝ) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hXtop_le
          have h3 : 0 ≤ Real.log (Xtop : ℝ) := Real.log_nonneg hXtop_ge
          gcongr
  -- Main term comparison: (if q = 1 then mellin δ 1 * Vint else 0) vs (if χ = 1 then VΦ else 0)
  have hχ1_iff : χ = 1 ↔ q = 1 := by
    constructor
    · intro h; subst h; simpa only [DirichletCharacter.conductor_one] using hχ.symm
    · intro h; subst h; exact Subsingleton.elim χ 1
  have hmain_bd : ‖(if q = 1 then mellin δ 1 * Vint x W η else 0) -
      (if χ = 1 then VΦ M W η else 0)‖ ≤ 33 + 28 * W * |η| := by
    by_cases hqeq : q = 1
    · have hχeq : χ = 1 := hχ1_iff.mpr hqeq
      rw [ite_eq_left hqeq, ite_eq_left hχeq]
      have hsp : mellin δ 1 * Vint x W η - VΦ M W η =
          (mellin δ 1 - 1) * Vint x W η - (VΦ M W η - Vint x W η) := by ring
      rw [hsp]
      refine (norm_sub_le _ _).trans ?_
      have hVint_bd : ‖Vint x W η‖ ≤ 2 * W := by
        unfold Vint
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ => ?_).trans_eq ?_
        · rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact abs_bump_le_one _
        · rw [show x + W - (x - W) = 2 * W by ring, abs_of_pos (by linarith), one_mul]
      have hm1 : ‖(mellin δ 1 - 1) * Vint x W η‖ ≤ 1 := by
        rw [norm_mul]
        calc ‖mellin δ 1 - 1‖ * ‖Vint x W η‖ ≤ (2 * δ) * (2 * W) :=
              mul_le_mul (norm_mellin_one_sub_one_le hδpos hδ4) hVint_bd (norm_nonneg _) (by positivity)
          _ = 4 * W / (100 * x) := by dsimp only [δ]; ring
          _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hvdiff := norm_VΦ_sub_Vint hMeven hW1 hWM η
      linarith
    · have hχne : χ ≠ 1 := fun h => hqeq (hχ1_iff.mp h)
      rw [ite_eq_right hqeq, ite_eq_right hχne, sub_self, norm_zero]
      positivity
  -- Combine all 4 error bounds via triangle inequality
  unfold DigitGoldbachInducedCharacter.centeredPrime
  set A1 : ℂ := ∑ p ∈ (winI M W).filter Nat.Prime,
      χ (p : ZMod q) * ((bumpW x W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * η)) *
        (Real.log (p : ℝ) : ℂ)
  set A2 : ℂ := ∑ n ∈ winI M W, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * g (n : ℝ)
  set M1 : ℂ := if q = 1 then mellin δ 1 * Vint x W η else 0
  set M2 : ℂ := if χ = 1 then VΦ M W η else 0
  set Z1 : ℂ := ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * mellin δ ρ * oscInt x W η ρ
  have hnorm_all : ‖(A1 - A2) + (A2 - (M1 - Z1)) + (M1 - M2) - Z1‖ ≤
      ‖A1 - A2‖ + ‖A2 - (M1 - Z1)‖ + ‖M1 - M2‖ + ‖Z1‖ := by
    have h1 := norm_sub_le ((A1 - A2) + (A2 - (M1 - Z1)) + (M1 - M2)) Z1
    have h2 := norm_add_le ((A1 - A2) + (A2 - (M1 - Z1))) (M1 - M2)
    have h3 := norm_add_le (A1 - A2) (A2 - (M1 - Z1))
    linarith
  suffices hgoal : ‖(A1 - A2) + (A2 - (M1 - Z1)) + (M1 - M2) - Z1‖ ≤
      200000 * Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x) * (zetaLowZeroConst + 6 * Llog + 2) by
    convert hgoal using 2
    dsimp only [M2]
    by_cases h : χ = 1 <;> simp [h] <;> ring
  rw [hval_S, hval_M, hval_Z] at hint_err
  -- Compare all smaller terms against √x * (1 + 2π |η| W^2 / x) * (zetaLowZeroConst + 6 Llog + 2)
  set Ffac : ℝ := Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x)
  have hFfac_ge : Real.sqrt x ≤ Ffac := by
    dsimp only [Ffac]
    have : 0 ≤ 2 * Real.pi * |η| * W ^ 2 / x := by positivity
    nlinarith
  have hWη_le : W * |η| ≤ Real.sqrt x * (|η| * W ^ 2 / x) := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
    have h1 : x * (W * |η|) ≤ Real.sqrt x * (|η| * W ^ 2) := by
      have : x * (W * |η|) = Real.sqrt x * Real.sqrt x * W * |η| := by rw [hsq]; ring
      rw [this]
      have : Real.sqrt x * W ≤ W * W := mul_le_mul_of_nonneg_right hWsq hWpos.le
      nlinarith [mul_nonneg hsqx_pos.le (abs_nonneg η)]
    rw [← mul_div_assoc, le_div_iff₀ hxpos]
    linarith
  have h16_le : 16 + 4 * Real.pi * W * |η| ≤ 16 * Ffac := by
    dsimp only [Ffac]
    have h2 : 4 * Real.pi * W * |η| ≤ 4 * Real.pi * (Real.sqrt x * (|η| * W ^ 2 / x)) := by
      have := mul_le_mul_of_nonneg_left hWη_le (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
      linarith
    have h3 : 16 ≤ 16 * Real.sqrt x := by linarith
    have h4 : 4 * Real.pi * (Real.sqrt x * (|η| * W ^ 2 / x)) ≤
        16 * Real.sqrt x * (2 * Real.pi * |η| * W ^ 2 / x) := by
      have hpos : 0 ≤ Real.pi * Real.sqrt x * (|η| * W ^ 2 / x) := by positivity
      calc 4 * Real.pi * (Real.sqrt x * (|η| * W ^ 2 / x))
          = 4 * (Real.pi * Real.sqrt x * (|η| * W ^ 2 / x)) := by ring
        _ ≤ 32 * (Real.pi * Real.sqrt x * (|η| * W ^ 2 / x)) := by linarith
        _ = 16 * Real.sqrt x * (2 * Real.pi * |η| * W ^ 2 / x) := by ring
    calc 16 + 4 * Real.pi * W * |η|
        ≤ 16 * Real.sqrt x + 16 * Real.sqrt x * (2 * Real.pi * |η| * W ^ 2 / x) := by linarith
      _ = 16 * (Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x)) := by ring
  have h33_le : 33 + 28 * W * |η| ≤ 33 * Ffac := by
    dsimp only [Ffac]
    have h2 : 28 * W * |η| ≤ 28 * (Real.sqrt x * (|η| * W ^ 2 / x)) := by linarith
    have h3 : 33 ≤ 33 * Real.sqrt x := by linarith
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h4 : 28 * (Real.sqrt x * (|η| * W ^ 2 / x)) ≤
        33 * Real.sqrt x * (2 * Real.pi * |η| * W ^ 2 / x) := by
      have hpos : 0 ≤ Real.sqrt x * (|η| * W ^ 2 / x) := by positivity
      have hcoeff : (28 : ℝ) ≤ 66 * Real.pi := by linarith
      calc 28 * (Real.sqrt x * (|η| * W ^ 2 / x))
          ≤ (66 * Real.pi) * (Real.sqrt x * (|η| * W ^ 2 / x)) :=
            mul_le_mul_of_nonneg_right hcoeff hpos
        _ = 33 * Real.sqrt x * (2 * Real.pi * |η| * W ^ 2 / x) := by ring
    calc 33 + 28 * W * |η|
        ≤ 33 * Real.sqrt x + 33 * Real.sqrt x * (2 * Real.pi * |η| * W ^ 2 / x) := by linarith
      _ = 33 * (Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x)) := by ring
  have hpp_le : 2 * Real.sqrt (2 * x) * Real.log (2 * x) ≤ 4 * Ffac * Llog := by
    have hsq2 : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
      calc Real.sqrt (2 * x) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have hlog2x : Real.log (2 * x) ≤ Llog := by
      apply Real.log_le_log (by positivity)
      have h1 : x ≤ x ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      dsimp only [T]; nlinarith [hq1, h1]
    have hlog2x0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    calc 2 * Real.sqrt (2 * x) * Real.log (2 * x)
        ≤ 2 * (2 * Real.sqrt x) * Llog :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq2 (by norm_num)) hlog2x hlog2x0 (by positivity)
      _ = 4 * Real.sqrt x * Llog := by ring
      _ ≤ 4 * Ffac * Llog := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hFfac_pos : 0 ≤ Ffac := by linarith
  have hz0 : 0 ≤ zetaLowZeroConst := zetaLowZeroConst_nonneg
  have hcomb1 : (16 + 4 * Real.pi * W * |η|) * (13 * Llog + 15) ≤ 16 * Ffac * (13 * Llog + 15) :=
    mul_le_mul_of_nonneg_right h16_le (by linarith)
  have hfinal_num : 4 * Ffac * Llog + 16 * Ffac * (13 * Llog + 15) + 33 * Ffac +
      120000 * Ffac * (zetaLowZeroConst + 5 * Llog) ≤
      200000 * Ffac * (zetaLowZeroConst + 6 * Llog + 2) := by
    have hdiff : 200000 * Ffac * (zetaLowZeroConst + 6 * Llog + 2) -
        (4 * Ffac * Llog + 16 * Ffac * (13 * Llog + 15) + 33 * Ffac +
         120000 * Ffac * (zetaLowZeroConst + 5 * Llog)) =
        Ffac * (80000 * zetaLowZeroConst + 599788 * Llog + 399727) := by ring
    have hpos : 0 ≤ Ffac * (80000 * zetaLowZeroConst + 599788 * Llog + 399727) := by
      apply mul_nonneg hFfac_pos; linarith
    linarith
  linarith [hnorm_all, hpp_bd, hint_err, hmain_bd, hZ_bd, hpp_le, hcomb1, h33_le, hfinal_num]

lemma any_char_smoothed_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {M : ℕ} (hMeven : Even M) {W η : ℝ}
    (hx : 16 ≤ (M : ℝ) / 2) (hWsq : Real.sqrt ((M : ℝ) / 2) ≤ W)
    (hWx : W ≤ (M : ℝ) / 10) (hqx : (q : ℝ) ≤ (M : ℝ) / 2) (hη : |η| ≤ 1 / 2) :
    ‖DigitGoldbachInducedCharacter.centeredPrime χ (winI M W)
      (fun t p => (bumpW ((M : ℝ) / 2) W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * t))
      (VΦ M W) η‖ ≤
      200001 * Real.sqrt ((M : ℝ) / 2) * (1 + 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2)) *
        (zetaLowZeroConst + 6 * Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2) := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hcond_le : χ.conductor ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level
  have hcond_r : (χ.conductor : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcond_le
  have hprim := primitive_smoothed_char_bound χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    hMeven hx hWsq hWx (hcond_r.trans hqx) hη
  have herr : ‖DigitGoldbachInducedCharacter.centeredPrime χ (winI M W)
        (fun t p => (bumpW ((M : ℝ) / 2) W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * t))
        (VΦ M W) η -
      DigitGoldbachInducedCharacter.centeredPrime χ.primitiveCharacter (winI M W)
        (fun t p => (bumpW ((M : ℝ) / 2) W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * t))
        (VΦ M W) η‖ ≤ Real.log (q : ℝ) := by
    have hw1 : ∀ p ∈ (winI M W).filter Nat.Prime,
        ‖(bumpW ((M : ℝ) / 2) W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * η)‖ ≤ 1 := by
      intro p _
      rw [norm_mul, show DigitGoldbachPrimeGrid.phase ((p : ℝ) * η) = phase ((p : ℝ) * η) from rfl,
        norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_bump_le_one _
    by_cases hc : χ = 1
    · have hp := (DigitGoldbachInducedCharacter.primitive_is_one_iff χ).2 hc
      simp only [DigitGoldbachInducedCharacter.centeredPrime, ite_eq_left hc, ite_eq_left hp,
        sub_sub_sub_cancel_right]
      exact DigitGoldbachInducedCharacter.prime_error χ (winI M W) _ hw1
    · have hp := mt (DigitGoldbachInducedCharacter.primitive_is_one_iff χ).1 hc
      simp only [DigitGoldbachInducedCharacter.centeredPrime, ite_eq_right hc, ite_eq_right hp,
        sub_zero]
      exact DigitGoldbachInducedCharacter.prime_error χ (winI M W) _ hw1
  have hlog_mono : Real.log (96 * (χ.conductor : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) ≤
      Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) := by
    apply Real.log_le_log
    · have hc1 : (0 : ℝ) < (χ.conductor : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
      positivity
    · gcongr
  have hlogq : Real.log (q : ℝ) ≤ Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) := by
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ (M : ℝ) / 2 by linarith) 4]
  have hsq1 : 1 ≤ Real.sqrt ((M : ℝ) / 2) := by
    have : Real.sqrt 1 ≤ Real.sqrt ((M : ℝ) / 2) := Real.sqrt_le_sqrt (by linarith)
    simpa using this
  have hfac1 : 1 ≤ Real.sqrt ((M : ℝ) / 2) * (1 + 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2)) := by
    have : 0 ≤ 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2) := by positivity
    nlinarith
  have hL0 : 0 ≤ zetaLowZeroConst + 6 * Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h1 : 0 ≤ Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) :=
      Real.log_nonneg (by nlinarith [pow_nonneg (show (0 : ℝ) ≤ (M : ℝ) / 2 by linarith) 4])
    linarith [zetaLowZeroConst_nonneg]
  have htri : ‖DigitGoldbachInducedCharacter.centeredPrime χ (winI M W)
        (fun t p => (bumpW ((M : ℝ) / 2) W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * t))
        (VΦ M W) η‖ ≤
      ‖DigitGoldbachInducedCharacter.centeredPrime χ.primitiveCharacter (winI M W)
        (fun t p => (bumpW ((M : ℝ) / 2) W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * t))
        (VΦ M W) η‖ + Real.log (q : ℝ) := by
    have h1 := norm_le_insert'
      (DigitGoldbachInducedCharacter.centeredPrime χ (winI M W)
        (fun t p => (bumpW ((M : ℝ) / 2) W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * t))
        (VΦ M W) η)
      (DigitGoldbachInducedCharacter.centeredPrime χ.primitiveCharacter (winI M W)
        (fun t p => (bumpW ((M : ℝ) / 2) W (p : ℝ) : ℂ) * DigitGoldbachPrimeGrid.phase ((p : ℝ) * t))
        (VΦ M W) η)
    linarith
  have hprim2 : 200000 * Real.sqrt ((M : ℝ) / 2) * (1 + 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2)) *
      (zetaLowZeroConst + 6 * Real.log (96 * (χ.conductor : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2) ≤
      200000 * Real.sqrt ((M : ℝ) / 2) * (1 + 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2)) *
      (zetaLowZeroConst + 6 * Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2) := by
    have hpos : 0 ≤ 200000 * Real.sqrt ((M : ℝ) / 2) * (1 + 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2)) := by
      positivity
    nlinarith
  have hlog_le_big : Real.log (q : ℝ) ≤
      Real.sqrt ((M : ℝ) / 2) * (1 + 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2)) *
        (zetaLowZeroConst + 6 * Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2) := by
    have h1 : Real.log (q : ℝ) ≤ zetaLowZeroConst + 6 * Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      have := Real.log_nonneg hq1
      linarith [zetaLowZeroConst_nonneg]
    nlinarith
  linarith

lemma WΦ_eq_sample (M : ℕ) (W α : ℝ) :
    WΦ M W α = DigitGoldbachPrimeGrid.sample (winI M W)
      (fun m => (bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ)) α := by
  unfold WΦ DigitGoldbachPrimeGrid.sample
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold KcNPS.w
  split_ifs with hp
  · dsimp only [DigitGoldbachPrimeGrid.phase, phase]; push_cast; ring
  · simp

/-- Unified short-window rational approximation under GRH, for all 1 ≤ q ≤ M/2, a < q, |η| ≤ 1/2. -/
lemma smoothed_rational_approx :
    ∃ C_exp : ℝ, 0 < C_exp ∧ ∀ (M q a : ℕ) (W η : ℝ),
      Even M → 32 ≤ (M : ℝ) → Real.sqrt ((M : ℝ) / 2) ≤ W → W ≤ (M : ℝ) / 10 →
      1 ≤ q → (q : ℝ) ≤ (M : ℝ) / 2 → a < q → |η| ≤ 1 / 2 →
      ‖WΦ M W ((a : ℝ) / q + η) - unitMean q a * VΦ M W η‖ ≤
        C_exp * Real.sqrt ((q : ℝ) * (M : ℝ)) * (1 + |η| * W ^ 2 / (M : ℝ)) *
          (Real.log ((q : ℝ) * (M : ℝ)) + 1) := by
  refine ⟨10 ^ 8 * (zetaLowZeroConst + 50), by linarith [zetaLowZeroConst_nonneg], ?_⟩
  intro M q a W η hMeven hM32 hWsq hWx hq1 hqx haq hη
  have _ : NeZero q := ⟨by omega⟩
  have hx16 : 16 ≤ (M : ℝ) / 2 := by linarith
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hMpos : (0 : ℝ) < M := by linarith
  set Bval : ℝ := 200001 * Real.sqrt ((M : ℝ) / 2) *
      (1 + 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2)) *
      (zetaLowZeroConst + 6 * Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2)
  have hB0 : 0 ≤ Bval := by
    have h1 : 0 ≤ Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) :=
      Real.log_nonneg (by nlinarith [pow_nonneg (show (0 : ℝ) ≤ (M : ℝ) / 2 by linarith) 4])
    have h2 : 0 ≤ zetaLowZeroConst + 6 * Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2 := by
      linarith [zetaLowZeroConst_nonneg]
    dsimp only [Bval]; positivity
  have hw1 : ∀ p ∈ (winI M W).filter Nat.Prime,
      ‖(bumpW ((M : ℝ) / 2) W (p : ℝ) : ℂ)‖ ≤ 1 := by
    intro p _; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_bump_le_one _
  have hgrid := DigitGoldbachPrimeGrid.prime_grid_pointwise (q := q) (winI M W)
    (fun m => (bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ)) hw1 (VΦ M W) η (Bval ^ 2)
    (fun χ => pow_le_pow_left₀ (norm_nonneg _)
      (any_char_smoothed_bound χ hMeven hx16 hWsq hWx hqx hη) 2) (a : ZMod q)
  have hval : ((a : ZMod q).val : ℝ) = (a : ℝ) := by rw [ZMod.val_natCast_of_lt haq]
  rw [hval, ← WΦ_eq_sample, DigitGoldbachGridArchive.model_eq_unitMean] at hgrid
  -- Simplify RHS: 2 * q * Bval^2 + 2 * (log q)^2 ≤ (2 * √q * Bval + 2 * log q)^2
  have hlogq : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * (M : ℝ)) + 1 := by
    have := Real.log_le_log (by positivity) (show (q : ℝ) ≤ (q : ℝ) * (M : ℝ) by nlinarith)
    linarith
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqr
  have hlogqM0 : 0 ≤ Real.log ((q : ℝ) * (M : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlog_big : Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) ≤
      5 * (Real.log ((q : ℝ) * (M : ℝ)) + 1) := by
    have harg : 96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4) ≤ ((q : ℝ) * (M : ℝ)) ^ 5 := by
      have hM4 : (32 : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hM32 4
      have h1 : ((M : ℝ) / 2) ^ 4 + 4 ≤ (M : ℝ) ^ 4 / 8 := by
        have e : (M : ℝ) ^ 4 / 8 - ((M : ℝ) / 2) ^ 4 = (M : ℝ) ^ 4 / 16 := by ring
        norm_num at hM4; linarith
      have h2 : 96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4) ≤ 12 * (q : ℝ) * (M : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 96 * (q : ℝ) by positivity)
        linarith [show 96 * (q : ℝ) * ((M : ℝ) ^ 4 / 8) = 12 * (q : ℝ) * (M : ℝ) ^ 4 by ring]
      have h3 : 12 * (q : ℝ) * (M : ℝ) ^ 4 ≤ (q : ℝ) ^ 5 * (M : ℝ) ^ 5 := by
        have hq5 : (q : ℝ) ≤ (q : ℝ) ^ 5 := le_self_pow₀ hqr (by norm_num)
        have hM5 : 12 * (M : ℝ) ^ 4 ≤ (M : ℝ) ^ 5 := by
          have : (M : ℝ) ^ 5 = (M : ℝ) * (M : ℝ) ^ 4 := by ring
          rw [this]; nlinarith [pow_pos hMpos 4]
        calc 12 * (q : ℝ) * (M : ℝ) ^ 4 = (q : ℝ) * (12 * (M : ℝ) ^ 4) := by ring
          _ ≤ (q : ℝ) ^ 5 * (M : ℝ) ^ 5 := mul_le_mul hq5 hM5 (by positivity) (by positivity)
      rw [mul_pow]; linarith
    calc Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4))
        ≤ Real.log (((q : ℝ) * (M : ℝ)) ^ 5) := Real.log_le_log (by positivity) harg
      _ = 5 * Real.log ((q : ℝ) * (M : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 5 * (Real.log ((q : ℝ) * (M : ℝ)) + 1) := by linarith
  have hB_le : Bval ≤ 200001 * 15 * (zetaLowZeroConst + 32) * Real.sqrt (M : ℝ) *
      (1 + |η| * W ^ 2 / (M : ℝ)) * (Real.log ((q : ℝ) * (M : ℝ)) + 1) := by
    dsimp only [Bval]
    have hsqM : Real.sqrt ((M : ℝ) / 2) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have h1η : 1 + 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2) ≤ 15 * (1 + |η| * W ^ 2 / (M : ℝ)) := by
      have hpi : 4 * Real.pi ≤ 15 := by linarith [Real.pi_lt_d2]
      have heq : 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2) = 4 * Real.pi * (|η| * W ^ 2 / (M : ℝ)) := by
        ring
      rw [heq]
      have h0 : 0 ≤ |η| * W ^ 2 / (M : ℝ) := by positivity
      nlinarith
    have hLz : zetaLowZeroConst + 6 * Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2 ≤
        (zetaLowZeroConst + 32) * (Real.log ((q : ℝ) * (M : ℝ)) + 1) := by
      have hz := zetaLowZeroConst_nonneg
      nlinarith only [hz, hlogqM0, hlog_big]
    have hLz0 : 0 ≤ zetaLowZeroConst + 6 * Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2 := by
      have h1 : 1 ≤ 96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4) := by
        have : 0 ≤ ((M : ℝ) / 2) ^ 4 := by positivity
        nlinarith only [hqr, this]
      linarith only [zetaLowZeroConst_nonneg, Real.log_nonneg h1]
    have h12 : 200001 * Real.sqrt ((M : ℝ) / 2) * (1 + 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2)) ≤
        200001 * Real.sqrt (M : ℝ) * (15 * (1 + |η| * W ^ 2 / (M : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqM (by norm_num)) h1η (by positivity) (by positivity)
    calc 200001 * Real.sqrt ((M : ℝ) / 2) * (1 + 2 * Real.pi * |η| * W ^ 2 / ((M : ℝ) / 2)) *
          (zetaLowZeroConst + 6 * Real.log (96 * (q : ℝ) * (((M : ℝ) / 2) ^ 4 + 4)) + 2)
        ≤ (200001 * Real.sqrt (M : ℝ) * (15 * (1 + |η| * W ^ 2 / (M : ℝ)))) *
            ((zetaLowZeroConst + 32) * (Real.log ((q : ℝ) * (M : ℝ)) + 1)) :=
          mul_le_mul h12 hLz hLz0 (by positivity)
      _ = 200001 * 15 * (zetaLowZeroConst + 32) * Real.sqrt (M : ℝ) *
            (1 + |η| * W ^ 2 / (M : ℝ)) * (Real.log ((q : ℝ) * (M : ℝ)) + 1) := by ring
  set RHS : ℝ := 10 ^ 8 * (zetaLowZeroConst + 50) * Real.sqrt ((q : ℝ) * (M : ℝ)) *
      (1 + |η| * W ^ 2 / (M : ℝ)) * (Real.log ((q : ℝ) * (M : ℝ)) + 1)
  have hRHS0 : 0 ≤ RHS := by
    have := zetaLowZeroConst_nonneg
    dsimp only [RHS]; positivity
  have hsq_rhs : 2 * (q : ℝ) * Bval ^ 2 + 2 * Real.log (q : ℝ) ^ 2 ≤ RHS ^ 2 := by
    have hqB : 2 * Real.sqrt (q : ℝ) * Bval ≤ RHS / 2 := by
      have hsq : Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) = Real.sqrt ((q : ℝ) * (M : ℝ)) :=
        (Real.sqrt_mul (by positivity) _).symm
      calc 2 * Real.sqrt (q : ℝ) * Bval
          ≤ 2 * Real.sqrt (q : ℝ) * (200001 * 15 * (zetaLowZeroConst + 32) * Real.sqrt (M : ℝ) *
              (1 + |η| * W ^ 2 / (M : ℝ)) * (Real.log ((q : ℝ) * (M : ℝ)) + 1)) :=
            mul_le_mul_of_nonneg_left hB_le (by positivity)
        _ = (6000030 * (zetaLowZeroConst + 32)) * (Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ)) *
              (1 + |η| * W ^ 2 / (M : ℝ)) * (Real.log ((q : ℝ) * (M : ℝ)) + 1) := by ring
        _ = (6000030 * (zetaLowZeroConst + 32)) * Real.sqrt ((q : ℝ) * (M : ℝ)) *
              (1 + |η| * W ^ 2 / (M : ℝ)) * (Real.log ((q : ℝ) * (M : ℝ)) + 1) := by rw [hsq]
        _ ≤ (10 ^ 8 * (zetaLowZeroConst + 50) / 2) * Real.sqrt ((q : ℝ) * (M : ℝ)) *
              (1 + |η| * W ^ 2 / (M : ℝ)) * (Real.log ((q : ℝ) * (M : ℝ)) + 1) := by
            have hz := zetaLowZeroConst_nonneg
            have h1 : 6000030 * (zetaLowZeroConst + 32) ≤ 10 ^ 8 * (zetaLowZeroConst + 50) / 2 := by
              linarith
            gcongr
        _ = RHS / 2 := by dsimp only [RHS]; ring
    have h2log : 2 * Real.log (q : ℝ) ≤ RHS / 2 := by
      have hsq1 : 1 ≤ Real.sqrt ((q : ℝ) * (M : ℝ)) := by
        have hqM1 : (1 : ℝ) ≤ (q : ℝ) * (M : ℝ) := by nlinarith only [hqr, hM32]
        simpa using Real.sqrt_le_sqrt hqM1
      have h1η : 1 ≤ 1 + |η| * W ^ 2 / (M : ℝ) := by
        have : 0 ≤ |η| * W ^ 2 / (M : ℝ) := by positivity
        linarith only [this]
      have hcoeff : (4 : ℝ) ≤ 10 ^ 8 * (zetaLowZeroConst + 50) := by
        linarith only [zetaLowZeroConst_nonneg]
      have h1 : 1 ≤ Real.sqrt ((q : ℝ) * (M : ℝ)) * (1 + |η| * W ^ 2 / (M : ℝ)) := by
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ Real.sqrt ((q : ℝ) * (M : ℝ)) * (1 + |η| * W ^ 2 / (M : ℝ)) :=
              mul_le_mul hsq1 h1η zero_le_one (by linarith only [hsq1])
      have h2 : 4 ≤ 10 ^ 8 * (zetaLowZeroConst + 50) *
          (Real.sqrt ((q : ℝ) * (M : ℝ)) * (1 + |η| * W ^ 2 / (M : ℝ))) := by
        calc (4 : ℝ) = 4 * 1 := (mul_one 4).symm
          _ ≤ (10 ^ 8 * (zetaLowZeroConst + 50)) *
              (Real.sqrt ((q : ℝ) * (M : ℝ)) * (1 + |η| * W ^ 2 / (M : ℝ))) :=
              mul_le_mul hcoeff h1 zero_le_one (by linarith only [hcoeff])
      have hprod : 4 * (Real.log ((q : ℝ) * (M : ℝ)) + 1) ≤ RHS := by
        have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ Real.log ((q : ℝ) * (M : ℝ)) + 1 by
          linarith only [hlogqM0])
        have heq : 10 ^ 8 * (zetaLowZeroConst + 50) *
            (Real.sqrt ((q : ℝ) * (M : ℝ)) * (1 + |η| * W ^ 2 / (M : ℝ))) *
            (Real.log ((q : ℝ) * (M : ℝ)) + 1) = RHS := by dsimp only [RHS]; ring
        linarith only [h3, heq]
      linarith only [hprod, hlogq]
    have hsq1 : (2 * Real.sqrt (q : ℝ) * Bval) ^ 2 ≤ (RHS / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hqB 2
    have hsq2 : (2 * Real.log (q : ℝ)) ^ 2 ≤ (RHS / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2log 2
    have he1 : (2 * Real.sqrt (q : ℝ) * Bval) ^ 2 = 4 * (q : ℝ) * Bval ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have he2 : (2 * Real.log (q : ℝ)) ^ 2 = 4 * Real.log (q : ℝ) ^ 2 := by ring
    have he3 : (RHS / 2) ^ 2 + (RHS / 2) ^ 2 = RHS ^ 2 / 2 := by ring
    rw [he1] at hsq1
    rw [he2] at hsq2
    have hqB0 : 0 ≤ (q : ℝ) * Bval ^ 2 := by positivity
    have hl0 : 0 ≤ Real.log (q : ℝ) ^ 2 := sq_nonneg _
    have hR20 : 0 ≤ RHS ^ 2 := sq_nonneg RHS
    linarith only [hsq1, hsq2, he3, hqB0, hl0, hR20]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hRHS0 (by norm_num)).mp (hgrid.trans hsq_rhs)

-- =========================================================================
-- Section 4: Circle method sup and L^1 bounds on DΦ = WΦ^2 - QmodΦ^2
-- =========================================================================

def QmodΦ (M : ℕ) (W : ℝ) (Q : ℕ) (τ α : ℝ) : ℂ := KcNPS.arcSum Q τ α (VΦ M W)

def DΦ (M : ℕ) (W : ℝ) (α : ℝ) : ℂ :=
  WΦ M W α ^ 2 - QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α ^ 2

def RΦ (M : ℕ) (W : ℝ) (n : ℕ) : ℝ :=
  ∑ m₁ ∈ winI M W, ∑ m₂ ∈ winI M W,
    if m₁ + m₂ = n then
      (bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * KcNPS.w m₁) *
      (bumpW ((M : ℝ) / 2) W (m₂ : ℝ) * KcNPS.w m₂)
    else 0

lemma eventually_const_le_rpow (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, c ≤ m ^ ε :=
  (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop c)

lemma eventually_log_pow_le_rpow (c : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, c * (Real.log m + 1) ^ k ≤ m ^ ε := by
  have hc : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  have hlo := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).bound
    (c := 1 / (max c 1 * (2 : ℝ) ^ k)) (by positivity)
  filter_upwards [hlo, eventually_ge_atTop (Real.exp 1)] with m hm hm_e
  have hm1 : 1 ≤ m := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hm_e
  have hlog1 : 1 ≤ Real.log m := (Real.le_log_iff_exp_le (by linarith)).mpr hm_e
  have hlog2 : Real.log m + 1 ≤ 2 * Real.log m := by linarith
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (by linarith) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hm
  have h1 : (Real.log m + 1) ^ k ≤ (2 : ℝ) ^ k * Real.log m ^ k := by
    calc (Real.log m + 1) ^ k ≤ (2 * Real.log m) ^ k := pow_le_pow_left₀ (by linarith) hlog2 k
      _ = (2 : ℝ) ^ k * Real.log m ^ k := mul_pow _ _ _
  calc c * (Real.log m + 1) ^ k
      ≤ max c 1 * ((2 : ℝ) ^ k * Real.log m ^ k) :=
        mul_le_mul (le_max_left c 1) h1 (by positivity) hc.le
    _ = (max c 1 * (2 : ℝ) ^ k) * Real.log m ^ k := by ring
    _ ≤ (max c 1 * (2 : ℝ) ^ k) * (1 / (max c 1 * (2 : ℝ) ^ k) * m ^ ε) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = m ^ ε := by field_simp [hc.ne']

lemma WΦ_add_int (M : ℕ) (W x : ℝ) (k : ℤ) : WΦ M W (x + k) = WΦ M W x := by
  unfold WΦ
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [KcNPS.majorQ_phase_shift]

lemma VΦ_add_int (M : ℕ) (W x : ℝ) (k : ℤ) : VΦ M W (x + k) = VΦ M W x := by
  unfold VΦ
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [KcNPS.majorQ_phase_shift]

lemma WΦ_continuous (M : ℕ) (W : ℝ) : Continuous (WΦ M W) := by
  unfold WΦ phase; fun_prop

lemma VΦ_continuous (M : ℕ) (W : ℝ) : Continuous (VΦ M W) := by
  unfold VΦ phase; fun_prop

lemma QmodΦ_measurable (M Q : ℕ) (W τ : ℝ) : Measurable (QmodΦ M W Q τ) :=
  KcNPS.l1_arcSum_meas Q τ (VΦ M W) (VΦ_continuous M W) id measurable_id

lemma DΦ_measurable (M : ℕ) (W : ℝ) : Measurable (DΦ M W) :=
  ((WΦ_continuous M W).pow 2).measurable.sub ((QmodΦ_measurable M _ W _).pow_const 2)

lemma WΦ_eq_of_addCircle_eq (M : ℕ) (W α y : ℝ)
    (he : ((α : ℝ) : AddCircle (1 : ℝ)) = ((y : ℝ) : AddCircle (1 : ℝ))) :
    WΦ M W α = WΦ M W y := by
  rw [QuotientAddGroup.eq] at he
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp he
  simp only [zsmul_eq_mul, mul_one] at hk
  have hα : α = y + ((-k : ℤ) : ℝ) := by push_cast; linarith
  rw [hα, WΦ_add_int]

set_option maxHeartbeats 800000 in
/-- Uniform sup-norm bound on WΦ - QmodΦ over all of ℝ (major and minor arcs) for 11/20 < β < 1. -/
lemma supWΦ_sub_QmodΦ (β : ℝ) (hβ1 : 11 / 20 < β) (hβ2 : β < 1) :
    ∃ M₀ : ℝ, 32 ≤ M₀ ∧ ∀ (M : ℕ) (α : ℝ), Even M → M₀ ≤ (M : ℝ) →
      ‖WΦ M ((M : ℝ) ^ β) α - QmodΦ M ((M : ℝ) ^ β) (KcNPS.Q0 M) (KcNPS.τ0 M ((M : ℝ) ^ β)) α‖ ≤
        (M : ℝ) ^ β * (M : ℝ) ^ (-(1 / 400 : ℝ)) := by
  obtain ⟨C_exp, hC_exp, hrat⟩ := smoothed_rational_approx
  obtain ⟨R_tot, hR_tot, htot⟩ := GoldbachDensity.totient_ratio_bound (show (0 : ℝ) < 1 / 10 by norm_num)
  have hgap_maj : (0 : ℝ) < β - 1 / 2 - 1 / 100 := by linarith
  have hgap_min : (0 : ℝ) < (β - 1 / 2) / 3 - 1 / 400 := by linarith
  have h4β2 : (0 : ℝ) < (4 * β - 2) / 3 := by linarith
  have h1mβ : (0 : ℝ) < 1 - β := by linarith
  have h1m4β : (0 : ℝ) < 1 - (4 * β - 2) / 3 := by linarith
  have h3β : (0 : ℝ) < β - 3 / 200 := by linarith
  have ev_all : ∀ᶠ m : ℝ in atTop,
      32 ≤ m ∧
      (10 : ℝ) ≤ m ^ (1 - β) ∧
      (4 : ℝ) ≤ m ^ (β - 3 / 200) ∧
      (4 : ℝ) ≤ m ^ ((4 * β - 2) / 3) ∧
      (4 : ℝ) ≤ m ^ (1 - (4 * β - 2) / 3) ∧
      (4 : ℝ) ≤ m ^ (1 / 200 : ℝ) ∧
      (2 : ℝ) ≤ m ^ (199 / 200 : ℝ) ∧
      (16 : ℝ) ≤ m ^ (1 / 400 : ℝ) ∧
      (6 * R_tot : ℝ) ≤ m ^ (1 / 500 : ℝ) ∧
      (4 * C_exp : ℝ) * (Real.log m + 1) ^ 1 ≤ m ^ (β - 1 / 2 - 1 / 100) ∧
      (8 * C_exp : ℝ) * (Real.log m + 1) ^ 1 ≤ m ^ ((β - 1 / 2) / 3 - 1 / 400) := by
    filter_upwards
      [eventually_ge_atTop (32 : ℝ),
       eventually_const_le_rpow 10 h1mβ,
       eventually_const_le_rpow 4 h3β,
       eventually_const_le_rpow 4 h4β2,
       eventually_const_le_rpow 4 h1m4β,
       eventually_const_le_rpow 4 (by norm_num : (0 : ℝ) < 1 / 200),
       eventually_const_le_rpow 2 (by norm_num : (0 : ℝ) < 199 / 200),
       eventually_const_le_rpow 16 (by norm_num : (0 : ℝ) < 1 / 400),
       eventually_const_le_rpow (6 * R_tot) (by norm_num : (0 : ℝ) < 1 / 500),
       eventually_log_pow_le_rpow (4 * C_exp) 1 hgap_maj,
       eventually_log_pow_le_rpow (8 * C_exp) 1 hgap_min]
      with m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp ev_all
  refine ⟨max M₀ 32, le_max_right _ _, fun M α hMeven hM => ?_⟩
  set m : ℝ := (M : ℝ)
  have hm_all := hM₀ m (le_trans (le_max_left _ _) hM)
  obtain ⟨hm32, hm1β, hm3β, hm4β, hm14β, hm200, hm199, hm400, hm500, hmaj_log, hmin_log⟩ := hm_all
  have hm0 : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  set W : ℝ := m ^ β
  have hWpos : 0 < W := Real.rpow_pos_of_pos hm0 β
  have hW1 : 1 ≤ W := Real.one_le_rpow hm1 (by linarith)
  have hWsq : Real.sqrt (m / 2) ≤ W := by
    calc Real.sqrt (m / 2) ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
      _ = m ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow m
      _ ≤ m ^ β := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hWx : W ≤ m / 10 := by
    have hmul : W * m ^ (1 - β) = m := by
      dsimp only [W]; rw [← Real.rpow_add hm0, add_sub_cancel, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hm1β hWpos.le]
  have hWM : W + 2 ≤ m / 2 := by linarith
  set Q : ℕ := KcNPS.Q0 M
  set τ : ℝ := KcNPS.τ0 M W
  have hQ_le : (Q : ℝ) ≤ m ^ (1 / 200 : ℝ) := Nat.floor_le (by positivity)
  have hQ_ge1 : 1 ≤ Q := by
    dsimp only [Q, KcNPS.Q0]; exact Nat.le_floor (by push_cast; linarith)
  have hτ_pos : 0 < τ := by dsimp only [τ, KcNPS.τ0]; positivity
  have hsep : 2 * τ * (Q : ℝ) ^ 2 < 1 := by
    have hQ2 : (Q : ℝ) ^ 2 ≤ m ^ (1 / 100 : ℝ) := by
      calc (Q : ℝ) ^ 2 ≤ (m ^ (1 / 200 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = m ^ (1 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
    have hnum : 2 * m ^ (1 / 200 : ℝ) * m ^ (1 / 100 : ℝ) = 2 * m ^ (3 / 200 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hm0]; norm_num
    have hdiv : m ^ (3 / 200 : ℝ) / W = (m ^ (β - 3 / 200))⁻¹ := by
      dsimp only [W]; rw [← Real.rpow_sub hm0, ← Real.rpow_neg hm0.le]; congr 1; ring
    dsimp only [τ, KcNPS.τ0]
    calc 2 * (m ^ (1 / 200 : ℝ) / W) * (Q : ℝ) ^ 2
        ≤ 2 * (m ^ (1 / 200 : ℝ) / W) * m ^ (1 / 100 : ℝ) := by gcongr
      _ = 2 * (m ^ (3 / 200 : ℝ) / W) := by
          rw [show 2 * (m ^ (1 / 200 : ℝ) / W) * m ^ (1 / 100 : ℝ) =
            (2 * m ^ (1 / 200 : ℝ) * m ^ (1 / 100 : ℝ)) / W by ring, hnum]; ring
      _ = 2 * (m ^ (β - 3 / 200))⁻¹ := by rw [hdiv]
      _ < 1 := by
          rw [mul_inv_lt_iff₀ (by positivity), one_mul]; linarith
  have hτ_half : τ ≤ 1 / 2 := by
    have hQ1r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
    have hQ2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQ1r
    nlinarith
  by_cases hon : KcNPS.onArcs Q τ α
  · -- Major arc case
    obtain ⟨q, hq, a, ha, hdz⟩ := hon
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    obtain ⟨hal, hac⟩ := Finset.mem_filter.mp ha
    have haq : a < q := Finset.mem_range.mp hal
    unfold QmodΦ
    rw [KcNPS.majorP_arcSum_single (VΦ M W) hsep hq1 hqQ haq hac hdz]
    set k : ℤ := round (α - (a : ℝ) / q)
    set η : ℝ := α - (a : ℝ) / q - (k : ℝ)
    have hη_le : |η| ≤ τ := hdz
    have hη_half : |η| ≤ 1 / 2 := hη_le.trans hτ_half
    have hW_eq : WΦ M W α = WΦ M W ((a : ℝ) / q + η) := by
      rw [show α = ((a : ℝ) / q + η) + (k : ℝ) by dsimp only [η]; ring, WΦ_add_int]
    have hV_eq : VΦ M W (α - (a : ℝ) / q) = VΦ M W η := by
      rw [show α - (a : ℝ) / q = η + (k : ℝ) by dsimp only [η]; ring, VΦ_add_int]
    rw [hW_eq, hV_eq]
    have hq_le_m200 : (q : ℝ) ≤ m ^ (1 / 200 : ℝ) :=
      (Nat.cast_le.mpr hqQ).trans hQ_le
    have hqm2 : (q : ℝ) ≤ m / 2 := by
      have hmul : m ^ (1 / 200 : ℝ) * m ^ (199 / 200 : ℝ) = m := by
        rw [← Real.rpow_add hm0]; norm_num
      have h2 : 2 * m ^ (1 / 200 : ℝ) ≤ m := by
        nlinarith [mul_le_mul_of_nonneg_left hm199 (show 0 ≤ m ^ (1 / 200 : ℝ) by positivity)]
      linarith
    have hbound := hrat M q a W η hMeven hm32 hWsq hWx hq1 hqm2 haq hη_half
    have hsq_qM : Real.sqrt ((q : ℝ) * m) ≤ m ^ (1 / 2 + 1 / 400 : ℝ) := by
      calc Real.sqrt ((q : ℝ) * m)
          ≤ Real.sqrt (m ^ (1 / 200 : ℝ) * m) := Real.sqrt_le_sqrt (by gcongr)
        _ = (m ^ (201 / 200 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            have hm201 : m ^ (1 / 200 : ℝ) * m = m ^ (201 / 200 : ℝ) := by
              calc m ^ (1 / 200 : ℝ) * m = m ^ (1 / 200 : ℝ) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = m ^ (201 / 200 : ℝ) := by rw [← Real.rpow_add hm0]; norm_num
            rw [hm201]
        _ = m ^ (1 / 2 + 1 / 400 : ℝ) := by rw [← Real.rpow_mul hm0.le]; norm_num
    have h1η : 1 + |η| * W ^ 2 / m ≤ 2 * m ^ (1 / 200 : ℝ) := by
      have hWm : W / m ≤ 1 := (div_le_one hm0).mpr (by linarith)
      have h1 : |η| * W ^ 2 / m ≤ m ^ (1 / 200 : ℝ) := by
        calc |η| * W ^ 2 / m ≤ τ * W ^ 2 / m := by gcongr
          _ = m ^ (1 / 200 : ℝ) * (W / m) := by dsimp only [τ, KcNPS.τ0]; field_simp [hWpos.ne', hm0.ne']; ring
          _ ≤ m ^ (1 / 200 : ℝ) * 1 := mul_le_mul_of_nonneg_left hWm (by positivity)
          _ = m ^ (1 / 200 : ℝ) := mul_one _
      linarith
    have hlog_qM : Real.log ((q : ℝ) * m) + 1 ≤ 2 * (Real.log m + 1) := by
      have h1 : Real.log ((q : ℝ) * m) ≤ Real.log (m ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rw [Real.log_pow] at h1; norm_num at h1; linarith
    refine hbound.trans ?_
    have hqm1 : (1 : ℝ) ≤ (q : ℝ) * m := by
      have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      nlinarith
    have hlog0 : 0 ≤ Real.log ((q : ℝ) * m) + 1 := add_nonneg (Real.log_nonneg hqm1) zero_le_one
    have hstep1 : C_exp * Real.sqrt ((q : ℝ) * m) * (1 + |η| * W ^ 2 / m) ≤
        C_exp * m ^ (1 / 2 + 1 / 400 : ℝ) * (2 * m ^ (1 / 200 : ℝ)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hsq_qM hC_exp.le) h1η (by positivity) (by positivity)
    calc C_exp * Real.sqrt ((q : ℝ) * m) * (1 + |η| * W ^ 2 / m) * (Real.log ((q : ℝ) * m) + 1)
        ≤ C_exp * m ^ (1 / 2 + 1 / 400 : ℝ) * (2 * m ^ (1 / 200 : ℝ)) * (2 * (Real.log m + 1)) :=
          mul_le_mul hstep1 hlog_qM hlog0 (by positivity)
      _ = (4 * C_exp * (Real.log m + 1) ^ 1) * (m ^ (1 / 2 + 1 / 400 : ℝ) * m ^ (1 / 200 : ℝ)) := by ring
      _ ≤ m ^ (β - 1 / 2 - 1 / 100) * (m ^ (1 / 2 + 1 / 400 : ℝ) * m ^ (1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_right hmaj_log (by positivity)
      _ = m ^ (β - 1 / 400 : ℝ) := by
          rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]; congr 1; ring
      _ = W * m ^ (-(1 / 400 : ℝ)) := by
          dsimp only [W]; rw [← Real.rpow_add hm0, sub_eq_add_neg]
  · -- Minor arc case: Dirichlet approximation with R = ⌊m^((4β-2)/3)⌋₊
    unfold QmodΦ
    rw [KcNPS.majorP_arcSum_zero _ hon, sub_zero]
    set R : ℕ := ⌊m ^ ((4 * β - 2) / 3)⌋₊
    have hR_pos : 0 < R := Nat.floor_pos.mpr (by linarith)
    have hR_le : (R : ℝ) ≤ m ^ ((4 * β - 2) / 3) := Nat.floor_le (by positivity)
    have hR1_ge : m ^ ((4 * β - 2) / 3) ≤ (R : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    obtain ⟨⟨q, a⟩, hqa, η, he, hη_bd⟩ :=
      GoldbachDensityCircle.exists_rational_arc_approximation ((α : ℝ) : AddCircle (1 : ℝ)) R hR_pos
    obtain ⟨hq1, hqR, haq, hac⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hqa
    dsimp only at hq1 hqR haq hac hη_bd
    have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hq_le_R : (q : ℝ) ≤ m ^ ((4 * β - 2) / 3) := (Nat.cast_le.mpr hqR).trans hR_le
    have hqm2 : (q : ℝ) ≤ m / 2 := by
      have hmul : m ^ ((4 * β - 2) / 3) * m ^ (1 - (4 * β - 2) / 3) = m := by
        rw [← Real.rpow_add hm0, add_sub_cancel, Real.rpow_one]
      have h2 : 2 * m ^ ((4 * β - 2) / 3) ≤ m := by
        nlinarith [mul_le_mul_of_nonneg_left hm14β (show 0 ≤ m ^ ((4 * β - 2) / 3) by positivity)]
      linarith
    have hη_qR : |η| ≤ 1 / ((q : ℝ) * m ^ ((4 * β - 2) / 3)) := by
      refine hη_bd.trans (one_div_le_one_div_of_le (by positivity) ?_)
      have := mul_le_mul_of_nonneg_right hR1_ge (by positivity : (0 : ℝ) ≤ (q : ℝ))
      linarith
    have hη_half : |η| ≤ 1 / 2 := by
      refine hη_qR.trans (one_div_le_one_div_of_le (by norm_num) ?_)
      nlinarith [hqr, hm4β]
    have hW_eq : WΦ M W α = WΦ M W ((a : ℝ) / q + η) := by
      apply WΦ_eq_of_addCircle_eq M W α ((a : ℝ) / q + η)
      simpa only [GoldbachDensityCircle.arcCenter, add_comm] using he
    rw [hW_eq]
    -- Error part from smoothed_rational_approx
    have herr : ‖WΦ M W ((a : ℝ) / q + η) - unitMean q a * VΦ M W η‖ ≤
        W * m ^ (-(1 / 400 : ℝ)) / 2 := by
      have hbound := hrat M q a W η hMeven hm32 hWsq hWx hq1 hqm2 haq hη_half
      have hterm1 : Real.sqrt ((q : ℝ) * m) ≤ W * m ^ (-((β - 1 / 2) / 3)) := by
        calc Real.sqrt ((q : ℝ) * m)
            ≤ Real.sqrt (m ^ ((4 * β - 2) / 3) * m) := Real.sqrt_le_sqrt (by gcongr)
          _ = (m ^ ((4 * β + 1) / 3)) ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow]
              have hm4 : m ^ ((4 * β - 2) / 3) * m = m ^ ((4 * β + 1) / 3) := by
                calc m ^ ((4 * β - 2) / 3) * m = m ^ ((4 * β - 2) / 3) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = m ^ ((4 * β + 1) / 3) := by rw [← Real.rpow_add hm0]; congr 1; ring
              rw [hm4]
          _ = m ^ ((4 * β + 1) / 6) := by rw [← Real.rpow_mul hm0.le]; congr 1; ring
          _ = W * m ^ (-((β - 1 / 2) / 3)) := by
              dsimp only [W]; rw [← Real.rpow_add hm0]; congr 1; ring
      have hterm2 : Real.sqrt ((q : ℝ) * m) * (|η| * W ^ 2 / m) ≤ W * m ^ (-((β - 1 / 2) / 3)) := by
        have hsqq : Real.sqrt ((q : ℝ) * m) = Real.sqrt (q : ℝ) * Real.sqrt m :=
          Real.sqrt_mul (by positivity) _
        have hq_inv : Real.sqrt (q : ℝ) / (q : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = (q : ℝ) := Real.sqrt_sq (by positivity)
        have hstep : Real.sqrt ((q : ℝ) * m) * (|η| * W ^ 2 / m) ≤
            (Real.sqrt (q : ℝ) / (q : ℝ)) * (Real.sqrt m * W ^ 2 / (m * m ^ ((4 * β - 2) / 3))) := by
          rw [hsqq]
          calc Real.sqrt (q : ℝ) * Real.sqrt m * (|η| * W ^ 2 / m)
              ≤ Real.sqrt (q : ℝ) * Real.sqrt m * ((1 / ((q : ℝ) * m ^ ((4 * β - 2) / 3))) * W ^ 2 / m) := by
                gcongr
            _ = (Real.sqrt (q : ℝ) / (q : ℝ)) * (Real.sqrt m * W ^ 2 / (m * m ^ ((4 * β - 2) / 3))) := by
                field_simp [hm0.ne']
        refine hstep.trans ?_
        have hpow_eq : Real.sqrt m * W ^ 2 / (m * m ^ ((4 * β - 2) / 3)) = W * m ^ (-((β - 1 / 2) / 3)) := by
          rw [Real.sqrt_eq_rpow]
          dsimp only [W]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le, ← Real.rpow_add hm0]
          have hden : m * m ^ ((4 * β - 2) / 3) = m ^ (1 + (4 * β - 2) / 3) := by
            calc m * m ^ ((4 * β - 2) / 3) = m ^ (1 : ℝ) * m ^ ((4 * β - 2) / 3) := by rw [Real.rpow_one]
              _ = m ^ (1 + (4 * β - 2) / 3) := (Real.rpow_add hm0 _ _).symm
          rw [hden, ← Real.rpow_sub hm0, ← Real.rpow_add hm0]
          congr 1; ring
        rw [hpow_eq]
        exact mul_le_of_le_one_left (by positivity) hq_inv
      have hlog_qM : Real.log ((q : ℝ) * m) + 1 ≤ 2 * (Real.log m + 1) := by
        have h1 : Real.log ((q : ℝ) * m) ≤ Real.log (m ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
        rw [Real.log_pow] at h1; norm_num at h1; linarith
      have hboth : Real.sqrt ((q : ℝ) * m) * (1 + |η| * W ^ 2 / m) ≤
          2 * (W * m ^ (-((β - 1 / 2) / 3))) := by
        rw [mul_add, mul_one]; linarith
      refine hbound.trans ?_
      have hqm1 : (1 : ℝ) ≤ (q : ℝ) * m := by nlinarith
      have hlog0 : 0 ≤ Real.log ((q : ℝ) * m) + 1 := add_nonneg (Real.log_nonneg hqm1) zero_le_one
      calc C_exp * Real.sqrt ((q : ℝ) * m) * (1 + |η| * W ^ 2 / m) * (Real.log ((q : ℝ) * m) + 1)
          = C_exp * (Real.sqrt ((q : ℝ) * m) * (1 + |η| * W ^ 2 / m)) * (Real.log ((q : ℝ) * m) + 1) := by ring
        _ ≤ C_exp * (2 * (W * m ^ (-((β - 1 / 2) / 3)))) * (2 * (Real.log m + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hboth hC_exp.le) hlog_qM hlog0 (by positivity)
        _ = (8 * C_exp * (Real.log m + 1) ^ 1) * (W * m ^ (-((β - 1 / 2) / 3))) / 2 := by ring
        _ ≤ m ^ ((β - 1 / 2) / 3 - 1 / 400) * (W * m ^ (-((β - 1 / 2) / 3))) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmin_log (by positivity)) (by norm_num)
        _ = W * m ^ (-(1 / 400 : ℝ)) / 2 := by
            rw [show m ^ ((β - 1 / 2) / 3 - 1 / 400) * (W * m ^ (-((β - 1 / 2) / 3))) =
              W * (m ^ ((β - 1 / 2) / 3 - 1 / 400) * m ^ (-((β - 1 / 2) / 3))) by ring,
              ← Real.rpow_add hm0]
            congr 2; congr 1; ring
    -- Main-term part: either q ≤ Q (so |η| > τ, use VΦ decay) or q > Q (use unitMean ≤ 1/φ(q))
    have hmain : ‖unitMean q a * VΦ M W η‖ ≤ W * m ^ (-(1 / 400 : ℝ)) / 2 := by
      rw [norm_mul]
      by_cases hqQ : q ≤ Q
      · have hη_gt : τ < |η| := by
          by_contra hle
          push Not at hle
          have hdz : KcNPS.dZ (α - (a : ℝ) / q) ≤ τ :=
            (KcNPS.majorP_dZ_le α η q a he).trans hle
          exact hon ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqQ⟩, a,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haq, hac⟩, hdz⟩
        have hηne : η ≠ 0 := by intro h0; rw [h0, abs_zero] at hη_gt; linarith
        have hVdec := norm_VΦ_decay hMeven hW1 hWM hηne hη_half
        have hV_le : ‖VΦ M W η‖ ≤ 8 * W * m ^ (-(1 / 200 : ℝ)) := by
          refine hVdec.trans ?_
          have h1 : 8 / |η| ≤ 8 / τ := div_le_div_of_nonneg_left (by norm_num) hτ_pos hη_gt.le
          refine h1.trans_eq ?_
          dsimp only [τ, KcNPS.τ0, m]
          rw [Real.rpow_neg (Nat.cast_nonneg M)]; field_simp [hWpos.ne']
        have hum : ‖unitMean q a‖ ≤ 1 := KcNPS.supD_unitMean_norm q a hq1
        calc ‖unitMean q a‖ * ‖VΦ M W η‖
            ≤ 1 * (8 * W * m ^ (-(1 / 200 : ℝ))) := mul_le_mul hum hV_le (norm_nonneg _) zero_le_one
          _ = 8 * W * m ^ (-(1 / 200 : ℝ)) := one_mul _
          _ ≤ W * m ^ (-(1 / 400 : ℝ)) / 2 := by
              have hinv : 16 * m ^ (-(1 / 200 : ℝ)) ≤ m ^ (-(1 / 400 : ℝ)) := by
                have hmul : m ^ (1 / 400 : ℝ) * m ^ (-(1 / 200 : ℝ)) = m ^ (-(1 / 400 : ℝ)) := by
                  rw [← Real.rpow_add hm0]; norm_num
                have h1 := mul_le_mul_of_nonneg_right hm400 (Real.rpow_nonneg hm0.le (-(1 / 200 : ℝ)))
                linarith only [hmul, h1]
              have h2 := mul_le_mul_of_nonneg_left hinv hWpos.le
              linarith only [h2]
      · push Not at hqQ
        have hq_gt : m ^ (1 / 200 : ℝ) < (q : ℝ) := by
          dsimp only [Q, KcNPS.Q0, m] at hqQ ⊢
          exact Nat.lt_of_floor_lt hqQ
        have _ : NeZero q := ⟨by omega⟩
        have hum1 : ‖unitMean q a‖ ≤ 1 / (q.totient : ℝ) := by
          rw [← DigitGoldbachGridArchive.model_eq_unitMean]
          exact DigitGoldbachRationalGrid.norm_model_coprime (q := q) hac
        have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
        have htot_q := htot q hq1
        have hum2 : ‖unitMean q a‖ ≤ R_tot * (q : ℝ) ^ (-(9 / 10 : ℝ)) := by
          refine hum1.trans ?_
          have h1 : 1 / (q.totient : ℝ) ≤ R_tot * (q : ℝ) ^ (1 / 10 : ℝ) / (q : ℝ) := by
            rw [div_le_div_iff₀ hφpos (by positivity), one_mul]
            exact (div_le_iff₀ hφpos).mp htot_q
          refine h1.trans_eq ?_
          have hq_div : (q : ℝ) ^ (1 / 10 : ℝ) / (q : ℝ) = (q : ℝ) ^ (-(9 / 10 : ℝ)) := by
            calc (q : ℝ) ^ (1 / 10 : ℝ) / (q : ℝ)
                = (q : ℝ) ^ (1 / 10 : ℝ) / (q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (q : ℝ) ^ (1 / 10 - 1 : ℝ) := (Real.rpow_sub (by positivity) _ _).symm
              _ = (q : ℝ) ^ (-(9 / 10 : ℝ)) := by congr 1; norm_num
          rw [mul_div_assoc, hq_div]
        have hqpow : (q : ℝ) ^ (-(9 / 10 : ℝ)) ≤ m ^ (-(9 / 2000 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hm0.le]
          refine inv_anti₀ (by positivity) ?_
          calc m ^ (9 / 2000 : ℝ) = (m ^ (1 / 200 : ℝ)) ^ (9 / 10 : ℝ) := by
                rw [← Real.rpow_mul hm0.le]; norm_num
            _ ≤ (q : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hq_gt.le (by norm_num)
        have hum3 : ‖unitMean q a‖ ≤ R_tot * m ^ (-(9 / 2000 : ℝ)) :=
          hum2.trans (mul_le_mul_of_nonneg_left hqpow hR_tot.le)
        have hV3 := norm_VΦ_le M hW1 η
        calc ‖unitMean q a‖ * ‖VΦ M W η‖
            ≤ (R_tot * m ^ (-(9 / 2000 : ℝ))) * (3 * W) :=
              mul_le_mul hum3 hV3 (norm_nonneg _) (by positivity)
          _ = (6 * R_tot * m ^ (-(9 / 2000 : ℝ))) * W / 2 := by ring
          _ ≤ (m ^ (-(1 / 400 : ℝ))) * W / 2 := by
              have hinv : 6 * R_tot * m ^ (-(9 / 2000 : ℝ)) ≤ m ^ (-(1 / 400 : ℝ)) := by
                have hmul : m ^ (1 / 500 : ℝ) * m ^ (-(9 / 2000 : ℝ)) = m ^ (-(1 / 400 : ℝ)) := by
                  rw [← Real.rpow_add hm0]; norm_num
                have h1 := mul_le_mul_of_nonneg_right hm500 (Real.rpow_nonneg hm0.le (-(9 / 2000 : ℝ)))
                linarith only [hmul, h1]
              have h2 := mul_le_mul_of_nonneg_right hinv hWpos.le
              linarith only [h2]
          _ = W * m ^ (-(1 / 400 : ℝ)) / 2 := by ring
    have htri := norm_add_le (WΦ M W ((a : ℝ) / q + η) - unitMean q a * VΦ M W η)
      (unitMean q a * VΦ M W η)
    rw [sub_add_cancel] at htri
    linarith only [htri, herr, hmain]

lemma supDΦ (β : ℝ) (hβ1 : 11 / 20 < β) (hβ2 : β < 1) :
    ∃ M₀ : ℝ, 32 ≤ M₀ ∧ ∀ (M : ℕ) (α : ℝ), Even M → M₀ ≤ (M : ℝ) →
      ‖DΦ M ((M : ℝ) ^ β) α‖ ≤ ((M : ℝ) ^ β) ^ 2 * (M : ℝ) ^ (-(1 / 600 : ℝ)) := by
  obtain ⟨M1, hM1, hsupW⟩ := supWΦ_sub_QmodΦ β hβ1 hβ2
  have h3β : (0 : ℝ) < β - 3 / 200 := by linarith
  have h1mβ : (0 : ℝ) < 1 - β := by linarith
  have ev_all : ∀ᶠ m : ℝ in atTop,
      M1 ≤ m ∧
      (10 : ℝ) ≤ m ^ (1 - β) ∧
      (4 : ℝ) ≤ m ^ (β - 3 / 200) ∧
      (12 : ℝ) * (Real.log m + 1) ^ 1 ≤ m ^ (1 / 1200 : ℝ) := by
    filter_upwards
      [eventually_ge_atTop M1,
       eventually_const_le_rpow 10 h1mβ,
       eventually_const_le_rpow 4 h3β,
       eventually_log_pow_le_rpow 12 1 (by norm_num : (0 : ℝ) < 1 / 1200)]
      with m h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp ev_all
  refine ⟨max M2 32, le_max_right _ _, fun M α hMeven hM => ?_⟩
  set m : ℝ := (M : ℝ)
  obtain ⟨hmM1, hm1β, hm3β, hlog12⟩ := hM2 m (le_trans (le_max_left _ _) hM)
  have hm32 : 32 ≤ m := le_trans hM1 hmM1
  have hm0 : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  set W : ℝ := m ^ β
  have hWpos : 0 < W := Real.rpow_pos_of_pos hm0 β
  have hW1 : 1 ≤ W := Real.one_le_rpow hm1 (by linarith)
  have hWx : W ≤ m / 10 := by
    have hmul : W * m ^ (1 - β) = m := by
      dsimp only [W]; rw [← Real.rpow_add hm0, add_sub_cancel, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hm1β hWpos.le]
  have hsep : 2 * KcNPS.τ0 M W * (KcNPS.Q0 M : ℝ) ^ 2 < 1 := by
    have hQ_le : (KcNPS.Q0 M : ℝ) ≤ m ^ (1 / 200 : ℝ) := Nat.floor_le (by positivity)
    have hQ2 : (KcNPS.Q0 M : ℝ) ^ 2 ≤ m ^ (1 / 100 : ℝ) := by
      calc (KcNPS.Q0 M : ℝ) ^ 2 ≤ (m ^ (1 / 200 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = m ^ (1 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
    have hnum : 2 * m ^ (1 / 200 : ℝ) * m ^ (1 / 100 : ℝ) = 2 * m ^ (3 / 200 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hm0]; norm_num
    have hdiv : m ^ (3 / 200 : ℝ) / W = (m ^ (β - 3 / 200))⁻¹ := by
      dsimp only [W]; rw [← Real.rpow_sub hm0, ← Real.rpow_neg hm0.le]; congr 1; ring
    unfold KcNPS.τ0
    calc 2 * (m ^ (1 / 200 : ℝ) / W) * (KcNPS.Q0 M : ℝ) ^ 2
        ≤ 2 * (m ^ (1 / 200 : ℝ) / W) * m ^ (1 / 100 : ℝ) := by gcongr
      _ = 2 * (m ^ (3 / 200 : ℝ) / W) := by
          rw [show 2 * (m ^ (1 / 200 : ℝ) / W) * m ^ (1 / 100 : ℝ) =
            (2 * m ^ (1 / 200 : ℝ) * m ^ (1 / 100 : ℝ)) / W by ring, hnum]; ring
      _ = 2 * (m ^ (β - 3 / 200))⁻¹ := by rw [hdiv]
      _ < 1 := by rw [mul_inv_lt_iff₀ (by positivity), one_mul]; linarith
  have hQbd : ‖QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α‖ ≤ 3 * W :=
    (KcNPS.supD_arc (KcNPS.Q0 M) (KcNPS.τ0 M W) α (3 * W) (VΦ M W) hsep (norm_VΦ_le M hW1)).1
  have hWbd : ‖WΦ M W α‖ ≤ 6 * W * (Real.log m + 1) := by
    unfold WΦ
    have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
    calc ‖∑ k ∈ winI M W, ((bumpW (m / 2) W (k : ℝ) * KcNPS.w k : ℝ) : ℂ) * phase ((k : ℝ) * α)‖
        ≤ ∑ k ∈ winI M W, ‖((bumpW (m / 2) W (k : ℝ) * KcNPS.w k : ℝ) : ℂ) * phase ((k : ℝ) * α)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ winI M W, (Real.log m + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hkw : |KcNPS.w k| ≤ Real.log m + 1 := by
            unfold KcNPS.w
            split_ifs with hp
            · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
              have hk_le : (k : ℝ) ≤ m := by
                have h2 := (Finset.mem_Icc.mp hk).2
                have hMhalf : ((M / 2 : ℕ) : ℝ) = m / 2 := by
                  obtain ⟨j, rfl⟩ := hMeven
                  have : (j + j) / 2 = j := by omega
                  rw [this]; dsimp only [m]; push_cast; ring
                have hF : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hWpos.le
                have : (k : ℝ) ≤ ((M / 2 + ⌊W⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
                rw [Nat.cast_add, hMhalf] at this; linarith
              have := Real.log_le_log (by exact_mod_cast hp.pos) hk_le
              linarith
            · rw [abs_zero]; linarith
          calc |bumpW (m / 2) W (k : ℝ)| * |KcNPS.w k| ≤ 1 * (Real.log m + 1) :=
                mul_le_mul (abs_bump_le_one _) hkw (abs_nonneg _) zero_le_one
            _ = Real.log m + 1 := one_mul _
      _ = ((winI M W).card : ℝ) * (Real.log m + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * W) * (Real.log m + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          unfold winI; rw [Nat.card_Icc]
          have hc : M / 2 + ⌊W⌋₊ + 1 - (M / 2 - ⌊W⌋₊) ≤ 2 * ⌊W⌋₊ + 1 := by omega
          have hcr : ((M / 2 + ⌊W⌋₊ + 1 - (M / 2 - ⌊W⌋₊) : ℕ) : ℝ) ≤ 2 * (⌊W⌋₊ : ℝ) + 1 := by
            exact_mod_cast hc
          have hf : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hWpos.le
          linarith
      _ ≤ 6 * W * (Real.log m + 1) := by nlinarith [hWpos]
  have hdiff := hsupW M α hMeven hmM1
  have hfac : DΦ M W α = (WΦ M W α - QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α) *
      (WΦ M W α + QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α) := by unfold DΦ; ring
  rw [hfac, norm_mul]
  have hsum_bd : ‖WΦ M W α + QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α‖ ≤
      12 * W * (Real.log m + 1) := by
    refine (norm_add_le _ _).trans ?_
    have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
    nlinarith [hWpos]
  calc ‖WΦ M W α - QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α‖ *
        ‖WΦ M W α + QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α‖
      ≤ (W * m ^ (-(1 / 400 : ℝ))) * (12 * W * (Real.log m + 1)) :=
        mul_le_mul hdiff hsum_bd (norm_nonneg _) (by positivity)
    _ = W ^ 2 * ((12 * (Real.log m + 1) ^ 1) * m ^ (-(1 / 400 : ℝ))) := by ring
    _ ≤ W ^ 2 * (m ^ (1 / 1200 : ℝ) * m ^ (-(1 / 400 : ℝ))) := by gcongr
    _ = W ^ 2 * m ^ (-(1 / 600 : ℝ)) := by
        rw [← Real.rpow_add hm0]; congr 2; norm_num

lemma L1DΦ (β : ℝ) (hβ1 : 11 / 20 < β) (hβ2 : β < 1) :
    ∃ M₀ : ℝ, 32 ≤ M₀ ∧ ∀ (M : ℕ), Even M → M₀ ≤ (M : ℝ) →
      (∫ α in (0 : ℝ)..1, ‖DΦ M ((M : ℝ) ^ β) α‖) ≤ 60 * (M : ℝ) ^ β * (Real.log (M : ℝ)) ^ 2 := by
  have h3β : (0 : ℝ) < β - 3 / 200 := by linarith
  have h1mβ : (0 : ℝ) < 1 - β := by linarith
  have ev_all : ∀ᶠ m : ℝ in atTop,
      100 ≤ m ∧ (10 : ℝ) ≤ m ^ (1 - β) ∧ (4 : ℝ) ≤ m ^ (β - 3 / 200) := by
    filter_upwards [eventually_ge_atTop (100 : ℝ), eventually_const_le_rpow 10 h1mβ,
      eventually_const_le_rpow 4 h3β] with m h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp ev_all
  refine ⟨max M0 100, by linarith [le_max_right M0 100], fun M hMeven hM => ?_⟩
  set m : ℝ := (M : ℝ)
  obtain ⟨hm100, hm1β, hm3β⟩ := hM0 m (le_trans (le_max_left _ _) hM)
  have hm0 : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hM2 : 2 ≤ M := Nat.cast_le.mp (show ((2 : ℕ) : ℝ) ≤ (M : ℝ) by push_cast; dsimp only [m] at *; linarith)
  have hL1 : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le hm0]; linarith [Real.exp_one_lt_d9]
  set W : ℝ := m ^ β
  have hWpos : 0 < W := Real.rpow_pos_of_pos hm0 β
  have hW1 : 1 ≤ W := Real.one_le_rpow hm1 (by linarith)
  have hWx : W ≤ m / 10 := by
    have hmul : W * m ^ (1 - β) = m := by
      dsimp only [W]; rw [← Real.rpow_add hm0, add_sub_cancel, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hm1β hWpos.le]
  have hsep : 2 * KcNPS.τ0 M W * (KcNPS.Q0 M : ℝ) ^ 2 < 1 := by
    have hQ_le : (KcNPS.Q0 M : ℝ) ≤ m ^ (1 / 200 : ℝ) := Nat.floor_le (by positivity)
    have hQ2 : (KcNPS.Q0 M : ℝ) ^ 2 ≤ m ^ (1 / 100 : ℝ) := by
      calc (KcNPS.Q0 M : ℝ) ^ 2 ≤ (m ^ (1 / 200 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = m ^ (1 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
    have hnum : 2 * m ^ (1 / 200 : ℝ) * m ^ (1 / 100 : ℝ) = 2 * m ^ (3 / 200 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hm0]; norm_num
    have hdiv : m ^ (3 / 200 : ℝ) / W = (m ^ (β - 3 / 200))⁻¹ := by
      dsimp only [W]; rw [← Real.rpow_sub hm0, ← Real.rpow_neg hm0.le]; congr 1; ring
    unfold KcNPS.τ0
    calc 2 * (m ^ (1 / 200 : ℝ) / W) * (KcNPS.Q0 M : ℝ) ^ 2
        ≤ 2 * (m ^ (1 / 200 : ℝ) / W) * m ^ (1 / 100 : ℝ) := by gcongr
      _ = 2 * (m ^ (3 / 200 : ℝ) / W) := by
          rw [show 2 * (m ^ (1 / 200 : ℝ) / W) * m ^ (1 / 100 : ℝ) =
            (2 * m ^ (1 / 200 : ℝ) * m ^ (1 / 100 : ℝ)) / W by ring, hnum]; ring
      _ = 2 * (m ^ (β - 3 / 200))⁻¹ := by rw [hdiv]
      _ < 1 := by rw [mul_inv_lt_iff₀ (by positivity), one_mul]; linarith
  have hQM : KcNPS.Q0 M ≤ M := by
    have h1 : (KcNPS.Q0 M : ℝ) ≤ m :=
      (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 200 : ℝ) ≤ 1)).trans_eq (Real.rpow_one m))
    exact Nat.cast_le.mp (show (KcNPS.Q0 M : ℝ) ≤ (M : ℝ) from h1)
  have hU := KcNPS.l1_um_total (KcNPS.Q0 M) M hQM hM2
  have hcard : ((winI M W).card : ℝ) ≤ 3 * W := by
    unfold winI; rw [Nat.card_Icc]
    have hc : M / 2 + ⌊W⌋₊ + 1 - (M / 2 - ⌊W⌋₊) ≤ 2 * ⌊W⌋₊ + 1 := by omega
    have hcr : ((M / 2 + ⌊W⌋₊ + 1 - (M / 2 - ⌊W⌋₊) : ℕ) : ℝ) ≤ 2 * (⌊W⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    linarith [Nat.floor_le hWpos.le]
  let Tq : ℝ → ℝ := fun α => ∑ q ∈ Finset.Icc 1 (KcNPS.Q0 M),
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖unitMean q a‖ ^ 2 * ‖VΦ M W (α - (a : ℝ) / q)‖ ^ 2
  have hpt : ∀ α : ℝ, ‖DΦ M W α‖ ≤ ‖WΦ M W α‖ ^ 2 + Tq α := by
    intro α
    unfold DΦ QmodΦ
    calc ‖WΦ M W α ^ 2 - KcNPS.arcSum (KcNPS.Q0 M) (KcNPS.τ0 M W) α (VΦ M W) ^ 2‖
        ≤ ‖WΦ M W α ^ 2‖ + ‖KcNPS.arcSum (KcNPS.Q0 M) (KcNPS.τ0 M W) α (VΦ M W) ^ 2‖ := norm_sub_le _ _
      _ = ‖WΦ M W α‖ ^ 2 + ‖KcNPS.arcSum (KcNPS.Q0 M) (KcNPS.τ0 M W) α (VΦ M W)‖ ^ 2 := by
          rw [norm_pow, norm_pow]
      _ ≤ ‖WΦ M W α‖ ^ 2 + Tq α := add_le_add le_rfl (KcNPS.l1_arcSum_sq _ _ α (VΦ M W) hsep)
  have hcW : Continuous (fun α => ‖WΦ M W α‖ ^ 2) := (WΦ_continuous M W).norm.pow 2
  have hcT : Continuous Tq := by
    refine continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ => ?_
    exact continuous_const.mul (((VΦ_continuous M W).comp (continuous_id.sub continuous_const)).norm.pow 2)
  have hmono : (∫ α in (0 : ℝ)..1, ‖DΦ M W α‖) ≤
      (∫ α in (0 : ℝ)..1, ‖WΦ M W α‖ ^ 2) + ∫ α in (0 : ℝ)..1, Tq α := by
    rw [← intervalIntegral.integral_add (hcW.intervalIntegrable (μ := volume) 0 1)
      (hcT.intervalIntegrable (μ := volume) 0 1),
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((hcW.add hcT).intervalIntegrable (μ := volume) 0 1).1 (Filter.Eventually.of_forall hpt)
  have hintW : (∫ α in (0 : ℝ)..1, ‖WΦ M W α‖ ^ 2) ≤ 3 * W * (Real.log m) ^ 2 := by
    have hp := KcNPS.l1_parseval_of (WΦ M W) (winI M W)
      (fun k => ((bumpW ((M : ℝ) / 2) W (k : ℝ) * KcNPS.w k : ℝ) : ℂ)) 1 one_ne_zero 0
      (fun α => by unfold WΦ; refine Finset.sum_congr rfl fun k _ => by simp)
    rw [hp]
    calc ∑ k ∈ winI M W, ‖((bumpW ((M : ℝ) / 2) W (k : ℝ) * KcNPS.w k : ℝ) : ℂ)‖ ^ 2
        ≤ ∑ _k ∈ winI M W, (Real.log m) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hkw : |KcNPS.w k| ≤ Real.log m := by
            unfold KcNPS.w
            split_ifs with hp'
            · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))]
              have hk_le : (k : ℝ) ≤ m := by
                have h2 := (Finset.mem_Icc.mp hk).2
                have hMhalf : ((M / 2 : ℕ) : ℝ) = m / 2 := by
                  obtain ⟨j, rfl⟩ := hMeven
                  have : (j + j) / 2 = j := by omega
                  rw [this]; dsimp only [m]; push_cast; ring
                have : (k : ℝ) ≤ ((M / 2 + ⌊W⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
                rw [Nat.cast_add, hMhalf] at this; linarith [Nat.floor_le hWpos.le]
              exact Real.log_le_log (by exact_mod_cast hp'.pos) hk_le
            · rw [abs_zero]; linarith
          have hab : |bumpW (m / 2) W (k : ℝ)| * |KcNPS.w k| ≤ Real.log m :=
            (mul_le_mul (abs_bump_le_one _) hkw (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          exact pow_le_pow_left₀ (by positivity) hab 2
      _ = ((winI M W).card : ℝ) * (Real.log m) ^ 2 := by simp
      _ ≤ 3 * W * (Real.log m) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hintT : (∫ α in (0 : ℝ)..1, Tq α) ≤ 36 * W * Real.log m := by
    dsimp only [Tq]
    have hTq_int : ∀ q ∈ Finset.Icc 1 (KcNPS.Q0 M),
        IntervalIntegrable (fun α : ℝ => ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖VΦ M W (α - (a : ℝ) / q)‖ ^ 2) volume 0 1 := fun q _ =>
      (continuous_finsetSum _ fun a _ => continuous_const.mul
        (((VΦ_continuous M W).comp (continuous_id.sub continuous_const)).norm.pow 2)).intervalIntegrable
        (μ := volume) 0 1
    rw [intervalIntegral.integral_finsetSum hTq_int]
    have hinner : ∀ q ∈ Finset.Icc 1 (KcNPS.Q0 M),
        (∫ α in (0 : ℝ)..1, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖VΦ M W (α - (a : ℝ) / q)‖ ^ 2) ≤
        (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖unitMean q a‖ ^ 2) * (3 * W) := by
      intro q _
      have ha_int : ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          IntervalIntegrable (fun α : ℝ => ‖unitMean q a‖ ^ 2 * ‖VΦ M W (α - (a : ℝ) / q)‖ ^ 2) volume 0 1 :=
        fun a _ => (continuous_const.mul (((VΦ_continuous M W).comp
          (continuous_id.sub continuous_const)).norm.pow 2)).intervalIntegrable (μ := volume) 0 1
      rw [intervalIntegral.integral_finsetSum ha_int, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [intervalIntegral.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hp := KcNPS.l1_parseval_of (fun α => VΦ M W (α - (a : ℝ) / q)) (winI M W)
        (fun k => (bumpW (m / 2) W (k : ℝ) : ℂ)) 1 one_ne_zero (-((a : ℝ) / q))
        (fun α => by unfold VΦ; refine Finset.sum_congr rfl fun k _ => by congr 2; push_cast; ring)
      rw [hp]
      calc ∑ k ∈ winI M W, ‖(bumpW (m / 2) W (k : ℝ) : ℂ)‖ ^ 2
          ≤ ∑ _k ∈ winI M W, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Complex.norm_real, Real.norm_eq_abs]
            unfold bumpW
            exact (pow_le_pow_left₀ (abs_nonneg _) (abs_bump_le_one _) 2).trans_eq (one_pow 2)
        _ = ((winI M W).card : ℝ) := by simp
        _ ≤ 3 * W := hcard
    calc ∑ q ∈ Finset.Icc 1 (KcNPS.Q0 M),
            ∫ α in (0 : ℝ)..1, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
              ‖unitMean q a‖ ^ 2 * ‖VΦ M W (α - (a : ℝ) / q)‖ ^ 2
        ≤ ∑ q ∈ Finset.Icc 1 (KcNPS.Q0 M),
            (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖unitMean q a‖ ^ 2) * (3 * W) :=
          Finset.sum_le_sum hinner
      _ = (∑ q ∈ Finset.Icc 1 (KcNPS.Q0 M),
            ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖unitMean q a‖ ^ 2) * (3 * W) :=
          (Finset.sum_mul ..).symm
      _ ≤ (12 * Real.log m) * (3 * W) := mul_le_mul_of_nonneg_right hU (by positivity)
      _ = 36 * W * Real.log m := by ring
  have hLL : Real.log m ≤ (Real.log m) ^ 2 := by nlinarith
  nlinarith [hmono, hintW, hintT, hLL, hWpos]


end KcWPM
