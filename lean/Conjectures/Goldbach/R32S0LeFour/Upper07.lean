import Conjectures.Goldbach.R32S0LeFour.Batch12
import Mathlib
import Conjectures.Goldbach.R32S0LeFour.Upper04
import Conjectures.Goldbach.R32S0LeFour.Upper06

/- Adapted for version 4.36 and regrouped from elliotglazer/ternary-goldbach
   commit 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott. -/

-- TernaryGoldbach.Explicit.LineZeros
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Real

namespace TernaryGoldbach.Explicit

theorem norm_le_sobolev {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    {a b γ : ℝ} (hab : a < b) (hγ : γ ∈ Icc a b) :
    ‖f γ‖ ≤ (1 / (b - a)) * (∫ t in a..b, ‖f t‖) + ∫ t in a..b, ‖f' t‖ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  set M := ∫ t in a..b, ‖f' t‖ with hM
  have hmono : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → ∫ u in c..d, ‖f' u‖ ≤ M := fun c d hc hcd hd =>
    intervalIntegral.integral_mono_interval hc hcd hd
      (Eventually.of_forall fun u => norm_nonneg _) (hf'.norm.intervalIntegrable _ _)
  have hpt : ∀ t ∈ Icc a b, ‖f γ‖ ≤ ‖f t‖ + M := by
    intro t ht
    have hftc : ∫ u in t..γ, f' u = f γ - f t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u) (hf'.intervalIntegrable _ _)
    have h1 : ‖∫ u in t..γ, f' u‖ ≤ M := by
      rcases le_total t γ with h | h
      · exact (intervalIntegral.norm_integral_le_integral_norm h).trans (hmono t γ ht.1 h hγ.2)
      · rw [intervalIntegral.integral_symm, norm_neg]
        exact (intervalIntegral.norm_integral_le_integral_norm h).trans (hmono γ t hγ.1 h ht.2)
    rw [hftc] at h1
    calc ‖f γ‖ = ‖f t + (f γ - f t)‖ := by ring_nf
      _ ≤ ‖f t‖ + ‖f γ - f t‖ := norm_add_le _ _
      _ ≤ ‖f t‖ + M := by linarith
  have hint : ∫ _ in a..b, ‖f γ‖ ≤ ∫ t in a..b, (‖f t‖ + M) :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((hfc.norm.add continuous_const).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hfc.norm.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hint
  have hba : 0 < b - a := by linarith
  rw [one_div, ← div_eq_inv_mul, div_add' _ _ _ hba.ne', le_div_iff₀ hba]
  nlinarith

theorem intervalIntegral_norm_le_sqrt {g : ℝ → ℂ} (hg : Continuous g)
    (hg2 : Integrable fun t => ‖g t‖ ^ 2) {A : ℝ} (hA : 0 < A) (hgA : ∫ t, ‖g t‖ ^ 2 ≤ A)
    {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, ‖g t‖ ≤ √(A * (b - a)) := by
  set L := b - a with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  set s := √(A * L) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = A * L := Real.sq_sqrt (by positivity)
  set c := s / L with hc
  have hc0 : 0 < c := by positivity
  have hpt : ∀ t, ‖g t‖ ≤ ‖g t‖ ^ 2 / (2 * c) + c / 2 := by
    intro t
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖g t‖ - c)]
  have hgc := hg
  have i1 : IntervalIntegrable (fun t => ‖g t‖ ^ 2 / (2 * c)) volume a b :=
    (by fun_prop : Continuous fun t => ‖g t‖ ^ 2 / (2 * c)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ‖g t‖ ^ 2 / (2 * c) + c / 2) volume a b :=
    (by fun_prop : Continuous fun t => ‖g t‖ ^ 2 / (2 * c) + c / 2).intervalIntegrable _ _
  have h1 : ∫ t in a..b, ‖g t‖ ≤ ∫ t in a..b, (‖g t‖ ^ 2 / (2 * c) + c / 2) :=
    intervalIntegral.integral_mono_on hab.le (hg.norm.intervalIntegrable _ _) i2 fun t _ => hpt t
  have h2 : ∫ t in a..b, ‖g t‖ ^ 2 ≤ A := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact (setIntegral_le_integral hg2 (Eventually.of_forall fun t => by positivity)).trans hgA
  rw [intervalIntegral.integral_add i1 intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const,
    smul_eq_mul] at h1
  have h3 : (∫ t in a..b, ‖g t‖ ^ 2) / (2 * c) ≤ A / (2 * c) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : A / (2 * c) + (b - a) * (c / 2) = s := by
    rw [← hL, hc]; field_simp; nlinarith [hs2]
  linarith

theorem sum_window_le {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) {h T0 Z : ℝ} (hh : 0 < h)
    (J : ℕ) (hJ : T0 < J * h) (hS : ∀ u ∈ S, |u.im| ≤ T0) (hZ0 : 0 ≤ Z)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => (⌊u.im / h⌋ + J).toNat = k), m u ≤ Z)
    {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    ∑ u ∈ S, m u * ‖f u.im‖ ≤
      Z * ((1 / h) * (∫ t in (-(J * h))..(J * h), ‖f t‖) + ∫ t in (-(J * h))..(J * h), ‖f' t‖) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  set idx : ℂ → ℕ := fun u => (⌊u.im / h⌋ + J).toNat with hidx
  set a : ℕ → ℝ := fun k => ((k : ℝ) - J) * h with ha
  set W : ℕ → ℝ := fun k => (1 / h) * (∫ t in a k..a (k + 1), ‖f t‖) + ∫ t in a k..a (k + 1), ‖f' t‖
    with hW
  have hW0 : ∀ k, 0 ≤ W k := by
    intro k
    have hak : a k ≤ a (k + 1) := by simp only [ha]; push_cast; nlinarith
    have i1 := intervalIntegral.integral_nonneg (μ := volume) hak fun t _ => norm_nonneg (f t)
    have i2 := intervalIntegral.integral_nonneg (μ := volume) hak fun t _ => norm_nonneg (f' t)
    simp only [hW]; positivity

  have hwin : ∀ u ∈ S, idx u < 2 * J ∧ u.im ∈ Icc (a (idx u)) (a (idx u + 1)) := by
    intro u hu
    have hb := abs_le.1 (hS u hu)
    have hT0h : T0 / h < J := by rw [div_lt_iff₀ hh]; exact hJ
    have hl : -(J : ℝ) < u.im / h := by
      rw [lt_div_iff₀ hh]; linarith
    have hr : u.im / h < J := lt_of_le_of_lt (div_le_div_of_nonneg_right hb.2 hh.le) hT0h
    have hfl1 : -(J : ℤ) ≤ ⌊u.im / h⌋ := by
      rw [Int.le_floor]; push_cast; linarith
    have hfl2 : ⌊u.im / h⌋ < J := by
      rw [Int.floor_lt]; push_cast; exact hr
    have hnn : 0 ≤ ⌊u.im / h⌋ + J := by linarith
    have hk : ((idx u : ℕ) : ℤ) = ⌊u.im / h⌋ + J := Int.toNat_of_nonneg hnn
    have hkR : ((idx u : ℕ) : ℝ) = (⌊u.im / h⌋ : ℝ) + J := by exact_mod_cast hk
    refine ⟨by omega, ?_, ?_⟩
    · simp only [ha]; rw [hkR]
      have := Int.floor_le (u.im / h)
      have : (⌊u.im / h⌋ : ℝ) * h ≤ u.im := by rwa [le_div_iff₀ hh] at this
      nlinarith
    · simp only [ha]; push_cast; rw [hkR]
      have := Int.lt_floor_add_one (u.im / h)
      have : u.im < ((⌊u.im / h⌋ : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at this
      nlinarith
  have hpt : ∀ u ∈ S, ‖f u.im‖ ≤ W (idx u) := by
    intro u hu
    have h1 := norm_le_sobolev hf hf' (a := a (idx u)) (b := a (idx u + 1))
      (by simp only [ha]; push_cast; nlinarith) (hwin u hu).2
    have e : a (idx u + 1) - a (idx u) = h := by simp only [ha]; push_cast; ring
    rw [e] at h1
    exact h1
  calc ∑ u ∈ S, m u * ‖f u.im‖ ≤ ∑ u ∈ S, m u * W (idx u) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpt u hu) (hm u hu)
    _ = ∑ k ∈ Finset.range (2 * J), ∑ u ∈ S.filter (fun u => idx u = k), m u * W (idx u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_range.2 (hwin u hu).1) _).symm
    _ = ∑ k ∈ Finset.range (2 * J), W k * ∑ u ∈ S.filter (fun u => idx u = k), m u := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.1 hu).2]; ring
    _ ≤ ∑ k ∈ Finset.range (2 * J), W k * Z :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hZ k) (hW0 k)
    _ = Z * ∑ k ∈ Finset.range (2 * J), W k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
        congr 1
        simp only [hW]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hfc.norm.intervalIntegrable _ _),
          intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf'.norm.intervalIntegrable _ _)]
        simp only [ha]; push_cast
        congr 3 <;> ring

theorem integrable_norm_sq_fline (δ : ℝ) : Integrable fun t => ‖fline δ t‖ ^ 2 := by
  have hM := TernaryGoldbach.memLp_fourier (integrable_Fhalf δ) (memLp_Fhalf δ)
  have h := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
  have h2 := h.comp_div (show (2 * π : ℝ) ≠ 0 by positivity)
  refine h2.congr (Eventually.of_forall fun t => ?_)
  simp only [fline_eq]

theorem integrable_norm_sq_flineD (δ : ℝ) : Integrable fun t => ‖flineD δ t‖ ^ 2 := by
  have hM := TernaryGoldbach.memLp_fourier (integrable_memLp_FhalfD δ).1 (integrable_memLp_FhalfD δ).2
  have h := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
  have h2 := (h.comp_div (show (2 * π : ℝ) ≠ 0 by positivity)).const_mul ((1 / (2 * π)) ^ 2)
  refine h2.congr (Eventually.of_forall fun t => ?_)
  simp only [flineD, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * π))]

theorem integral_norm_sq_fline_le (δ : ℝ) : ∫ t, ‖fline δ t‖ ^ 2 ≤ 2 * π * 0.6647 := by
  rw [integral_norm_sq_fline, integral_etaSq]
  have := sqrt_pi_bounds.2
  have hpi := Real.pi_pos
  nlinarith

theorem integral_norm_sq_flineD_le (δ : ℝ) : ∫ t, ‖flineD δ t‖ ^ 2 ≤ 2 * π * 0.1707 := by
  rw [integral_norm_sq_flineD]
  have := integral_log_sq_etaSq_le
  have := sqrt_pi_bounds.1
  have hpi := Real.pi_pos
  nlinarith

theorem sum_window_fline_le {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) {h T0 Z : ℝ}
    (hh : 0 < h) (hT0 : 0 ≤ T0) (J : ℕ) (hJ : T0 < J * h) (hS : ∀ u ∈ S, |u.im| ≤ T0) (hZ0 : 0 ≤ Z)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => (⌊u.im / h⌋ + J).toNat = k), m u ≤ Z) (δ : ℝ) :
    ∑ u ∈ S, m u * ‖fline δ u.im‖ ≤
      Z * ((1 / h) * √(2 * π * 0.6647 * (2 * (J * h))) + √(2 * π * 0.1707 * (2 * (J * h)))) := by
  have hJh : 0 < (J : ℝ) * h := by linarith
  refine (sum_window_le m hm hh J hJ hS hZ0 hZ (hasDerivAt_fline δ) (continuous_flineD δ)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hZ0
  have e : (J : ℝ) * h - -(J * h) = 2 * (J * h) := by ring
  have h1 := intervalIntegral_norm_le_sqrt (continuous_fline δ) (integrable_norm_sq_fline δ)
    (by positivity) (integral_norm_sq_fline_le δ) (a := -(J * h)) (b := J * h) (by linarith)
  have h2 := intervalIntegral_norm_le_sqrt (continuous_flineD δ) (integrable_norm_sq_flineD δ)
    (by positivity) (integral_norm_sq_flineD_le δ) (a := -(J * h)) (b := J * h) (by linarith)
  rw [e] at h1 h2
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 1 / h)
  linarith

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.ZeroSumBound
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Real

namespace TernaryGoldbach.Explicit

noncomputable def thetaD (δ : ℝ) : ℝ := 0.28 / (1 + |δ|)

theorem thetaD_pos (δ : ℝ) : 0 < thetaD δ := by unfold thetaD; positivity

theorem thetaD_le (δ : ℝ) : thetaD δ ≤ 0.28 := by
  unfold thetaD
  rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg δ]

theorem abs_mul_thetaD_le (δ : ℝ) : |δ| * thetaD δ ≤ 0.28 := by
  unfold thetaD
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg δ]

theorem exp_18267_le : Real.exp 1.8267 ≤ 6.2136 := by
  have h := Real.exp_bound' (x := 0.91335) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp 1.8267 = Real.exp 0.91335 * Real.exp 0.91335 := by rw [← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos 0.91335
  nlinarith

theorem norm_G_uniform (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1) :
    ‖Gr s δ 0‖ ≤ 112 * Real.exp (-(thetaD δ * |s.im|)) := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  set θ := thetaD δ with hθdef
  have hθ0 := thetaD_pos δ
  have hθ1 := thetaD_le δ
  have hδθ := abs_mul_thetaD_le δ
  have h := norm_Gr_le_closed s δ (θ := θ) hθ0.le (by linarith) hs0 hs1
  have hS0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith)
  have hSθ : Real.sin θ ≤ θ := Real.sin_le hθ0.le
  have hSS : Real.sin θ ≤ Real.sin 0.28 :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hθ1
  have hS28 := sin_028_le
  have hc := cos_two_mul_eq θ
  set S := Real.sin θ
  set c := Real.cos (2 * θ)
  have hS2 : S ^ 2 ≤ 0.0763741 := by nlinarith
  have hc1 : 0.847251 ≤ c := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith

  have ha : 2 * π * |δ| * S ≤ 1.75931 := by
    have : |δ| * S ≤ 0.28 := le_trans (mul_le_mul_of_nonneg_left hSθ (abs_nonneg δ)) hδθ
    have h6 := Real.pi_lt_d6
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * π)]
  have ha0 : 0 ≤ 2 * π * |δ| * S := by positivity
  have hb : (2 * π * |δ| * S) ^ 2 / (2 * c) ≤ 1.8267 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul ha ha ha0 (by norm_num)]
  have hbc : (2 * π * |δ| * S / c) ^ 2 ≤ 4.3119 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hc2 : 0.717834 ≤ c ^ 2 := by nlinarith
    nlinarith [mul_le_mul ha ha ha0 (by norm_num)]
  obtain ⟨hsq1, hsq2⟩ := sqrt_consts (c := c) (by linarith)
  have hpre : (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) ≤ 17.69 := by
    have := mul_le_mul (add_le_add_left hbc 1) hsq1 (Real.sqrt_nonneg _) (by norm_num)
    nlinarith
  have hpre0 : 0 ≤ (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) := by
    positivity
  refine h.trans ?_
  rw [mul_comm (112 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have he : Real.exp ((2 * π * |δ| * S) ^ 2 / (2 * c)) ≤ 6.2136 :=
    (Real.exp_le_exp.2 hb).trans exp_18267_le
  nlinarith [Real.exp_pos ((2 * π * |δ| * S) ^ 2 / (2 * c))]

noncomputable def EB (T0 : ℝ) : ℝ := 0.892 * T0 * Real.exp (-0.1598 * T0)

noncomputable def EA (T0 δ : ℝ) : ℝ :=
  if δ = 0 then 0 else 0.588 * (T0 / (π * |δ|)) ^ 2 * Real.exp (-0.1065 * (T0 / (π * |δ|)) ^ 2)

theorem EB_nonneg {T0 : ℝ} (h : 0 ≤ T0) : 0 ≤ EB T0 := by unfold EB; positivity
theorem EA_nonneg (T0 δ : ℝ) : 0 ≤ EA T0 δ := by unfold EA; split_ifs <;> positivity

theorem le_mul_exp_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b ≤ a * Real.exp ((b - a) / a) := by
  have := Real.add_one_le_exp ((b - a) / a)
  have e : a * ((b - a) / a + 1) = b := by field_simp; ring
  nlinarith

theorem norm_G_tail (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1) {T0 : ℝ}
    (hT0 : max (10 * π * |δ|) 50 ≤ T0) (hτ : T0 ≤ |s.im|) :
    ‖Gr s δ 0‖ ≤ EB T0 * Real.exp (-0.1398 * (|s.im| - T0)) +
      EA T0 δ * Real.exp (-1.93 * ((|s.im| - T0) / (π * |δ|))) := by
  have h50 : 50 ≤ T0 := (le_max_right _ _).trans hT0
  have h10 : 10 * π * |δ| ≤ T0 := (le_max_left _ _).trans hT0
  set τ := |s.im| with hτdef
  have hEA := EA_nonneg T0 δ
  have hEB := EB_nonneg (by linarith : (0:ℝ) ≤ T0)
  by_cases hreg : 3 / 2 * (π * δ) ^ 2 ≤ τ
  · have hB := norm_G_le_regimeB s δ hs0 hs1 (by linarith) hreg
    have h1 : τ ≤ T0 * Real.exp (0.02 * (τ - T0)) := by
      refine (le_mul_exp_sub (by linarith) hτ).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : 0.892 * τ * Real.exp (-0.1598 * τ) ≤ EB T0 * Real.exp (-0.1398 * (τ - T0)) := by
      unfold EB
      calc 0.892 * τ * Real.exp (-0.1598 * τ) ≤ 0.892 * (T0 * Real.exp (0.02 * (τ - T0))) *
            Real.exp (-0.1598 * τ) := by gcongr
        _ = 0.892 * T0 * (Real.exp (0.02 * (τ - T0)) * Real.exp (-0.1598 * τ)) := by ring
        _ = 0.892 * T0 * (Real.exp (-0.1598 * T0) * Real.exp (-0.1398 * (τ - T0))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ = _ := by ring
    have h3 : 0 ≤ EA T0 δ * Real.exp (-1.93 * ((τ - T0) / (π * |δ|))) := by positivity
    linarith
  · push Not at hreg
    have hδ : δ ≠ 0 := by
      rintro rfl; simp at hreg; linarith [abs_nonneg s.im]
    have hδ0 : 0 < |δ| := abs_pos.2 hδ
    have hA := norm_G_le_regimeA s δ hs0 hs1 (by linarith) hreg
    set P := π * |δ| with hP
    have hP0 : 0 < P := by positivity
    set u := τ / P with hu
    set u0 := T0 / P with hu0
    have hu010 : 10 ≤ u0 := by rw [hu0, le_div_iff₀ hP0]; linarith
    have huu0 : u0 ≤ u := div_le_div_of_nonneg_right hτ hP0.le
    have hdiff : u - u0 = (τ - T0) / P := by rw [hu, hu0]; ring
    have h1 : u ≤ u0 * Real.exp (0.1 * (u - u0)) := by
      refine (le_mul_exp_sub (by linarith) huu0).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h1' : u ^ 2 ≤ u0 ^ 2 * Real.exp (0.2 * (u - u0)) := by
      have hu0' : 0 ≤ u := by linarith
      have := pow_le_pow_left₀ hu0' h1 2
      rw [mul_pow, ← Real.exp_nat_mul] at this
      have he : (2 : ℝ) * (0.1 * (u - u0)) = 0.2 * (u - u0) := by ring
      push_cast at this
      rwa [he] at this
    have h2 : -0.1065 * u ^ 2 ≤ -0.1065 * u0 ^ 2 + -2.13 * (u - u0) := by nlinarith
    have hEAeq : EA T0 δ = 0.588 * u0 ^ 2 * Real.exp (-0.1065 * u0 ^ 2) := by
      unfold EA; rw [if_neg hδ]
    have h3 : 0.588 * u ^ 2 * Real.exp (-0.1065 * u ^ 2) ≤
        EA T0 δ * Real.exp (-1.93 * ((τ - T0) / P)) := by
      rw [hEAeq, ← hdiff]
      calc 0.588 * u ^ 2 * Real.exp (-0.1065 * u ^ 2)
          ≤ 0.588 * (u0 ^ 2 * Real.exp (0.2 * (u - u0))) *
              Real.exp (-0.1065 * u0 ^ 2 + -2.13 * (u - u0)) := by
            gcongr
        _ = 0.588 * u0 ^ 2 * (Real.exp (-0.1065 * u0 ^ 2) *
              (Real.exp (0.2 * (u - u0)) * Real.exp (-2.13 * (u - u0)))) := by
            rw [Real.exp_add]; ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    have h4 : 0 ≤ EB T0 * Real.exp (-0.1398 * (τ - T0)) := by positivity
    linarith

theorem sum_geom_windows {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) (idx : ℂ → ℕ)
    {Z0 c E ρ : ℝ} (hZ0 : 0 ≤ Z0) (hc : 0 ≤ c) (hE : 0 ≤ E) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => idx u = k), m u ≤ Z0 + c * (k + 1)) :
    ∑ u ∈ S, m u * (E * ρ ^ idx u) ≤ E * (Z0 / (1 - ρ) + c / (1 - ρ) ^ 2) := by
  set K := (S.image idx).sup id + 1 with hK
  have hmaps : ∀ u ∈ S, idx u ∈ Finset.range K := by
    intro u hu
    rw [Finset.mem_range, hK, Nat.lt_succ_iff]
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem idx hu)
  have h1 : ∑ u ∈ S, m u * (E * ρ ^ idx u) =
      ∑ k ∈ Finset.range K, E * ρ ^ k * ∑ u ∈ S.filter (fun u => idx u = k), m u := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_filter.1 hu).2]; ring
  rw [h1]
  have hρn : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1
  have hs1 := summable_geometric_of_lt_one hρ0 hρ1
  have hs2 : Summable fun n : ℕ => (n : ℝ) * ρ ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hρn
  have hg1 : ∑ k ∈ Finset.range K, ρ ^ k ≤ 1 / (1 - ρ) := by
    rw [one_div, ← tsum_geometric_of_lt_one hρ0 hρ1]
    exact hs1.sum_le_tsum _ fun k _ => by positivity
  have hg2 : ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * ρ ^ k ≤ 1 / (1 - ρ) ^ 2 := by
    have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) * ρ ^ n := by
      simpa [add_mul] using hs2.add hs1
    have ht : ∑' n : ℕ, ((n : ℝ) + 1) * ρ ^ n = 1 / (1 - ρ) ^ 2 := by
      simp_rw [add_mul, one_mul]
      rw [hs2.tsum_add hs1, (hasSum_coe_mul_geometric_of_norm_lt_one hρn).tsum_eq,
        tsum_geometric_of_lt_one hρ0 hρ1]
      have : (1 - ρ) ≠ 0 := by linarith
      field_simp; ring
    rw [← ht]
    exact hsum.sum_le_tsum _ fun k _ => by positivity
  calc ∑ k ∈ Finset.range K, E * ρ ^ k * ∑ u ∈ S.filter (fun u => idx u = k), m u
      ≤ ∑ k ∈ Finset.range K, E * ρ ^ k * (Z0 + c * (k + 1)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hZ k) (by positivity)
    _ = E * (Z0 * ∑ k ∈ Finset.range K, ρ ^ k + c * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * ρ ^ k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ E * (Z0 * (1 / (1 - ρ)) + c * (1 / (1 - ρ) ^ 2)) := by gcongr
    _ = _ := by ring

theorem norm_le_of_re_im {z : ℂ} {a b r : ℝ} (hr : 0 ≤ r) (ha : |z.re| ≤ a) (hb : |z.im| ≤ b)
    (habr : a ^ 2 + b ^ 2 ≤ r ^ 2) : ‖z‖ ≤ r := by
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 : z.re ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h4 : z.im ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg z) hr (by norm_num : (2:ℕ) ≠ 0)).1 (by nlinarith)

theorem BP_neg (N : ℕ) (c : ℝ) : BP N (-c) = BP N c := by unfold BP; rw [abs_neg]

theorem BP_pos (N : ℕ) [NeZero N] (c : ℝ) : 0 < BP N c := by linarith [one_le_BP (N := N) c]

theorem BP_mono (N : ℕ) [NeZero N] {c c' : ℝ} (h : |c| ≤ |c'|) : BP N c ≤ BP N c' := by
  unfold BP
  have hN : (0:ℝ) ≤ 1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by positivity
  have h1 : (1.25 * (|c| + 11)) ^ (10 : ℝ) ≤ (1.25 * (|c'| + 11)) ^ (10 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hN) h1 (by positivity) (by positivity)

theorem log_BP_mono (N : ℕ) [NeZero N] {c c' : ℝ} (h : |c| ≤ |c'|) :
    Real.log (BP N c / 0.355) ≤ Real.log (BP N c' / 0.355) :=
  Real.log_le_log (div_pos (BP_pos N c) (by norm_num))
    (div_le_div_of_nonneg_right (BP_mono N h) (by norm_num))

theorem log_BP_pos (N : ℕ) [NeZero N] (c : ℝ) : 0 < Real.log (BP N c / 0.355) := by
  apply Real.log_pos; rw [lt_div_iff₀ (by norm_num)]; linarith [one_le_BP (N := N) c]

theorem log_BP_growth (N : ℕ) [NeZero N] {T0 m : ℝ} (hT0 : 0 < T0) (hm : 0 ≤ m) :
    Real.log (BP N (T0 + m) / 0.355) ≤ Real.log (BP N T0 / 0.355) + 11 * m / T0 := by
  have hA : (0:ℝ) < 1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by
    have : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  have e : ∀ c : ℝ, 0 ≤ c → Real.log (BP N c / 0.355) = Real.log (1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1)) +
      Real.log (c + 22) + 10 * Real.log (1.25 * (c + 11)) - Real.log 0.355 := by
    intro c hc
    unfold BP
    rw [abs_of_nonneg hc, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
  rw [e _ (by linarith), e _ hT0.le]
  have h1 : Real.log (T0 + m + 22) - Real.log (T0 + 22) ≤ m / T0 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hT0]; nlinarith
  have h2 : Real.log (1.25 * (T0 + m + 11)) - Real.log (1.25 * (T0 + 11)) ≤ m / T0 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hT0]; nlinarith
  have : 11 * m / T0 = m / T0 + 10 * (m / T0) := by ring
  linarith

theorem mem_line_window {u : ℂ} {h T0 : ℝ} (hh : 0 < h) {J : ℕ} (hJ : T0 < J * h) (hu : |u.im| ≤ T0) :
    ((((⌊u.im / h⌋ + J).toNat : ℕ) : ℝ) - J) * h ≤ u.im ∧
      u.im ≤ ((((⌊u.im / h⌋ + J).toNat : ℕ) : ℝ) - J + 1) * h := by
  have hb := abs_le.1 hu
  have hl : -(J : ℝ) < u.im / h := by rw [lt_div_iff₀ hh]; linarith
  have hfl1 : -(J : ℤ) ≤ ⌊u.im / h⌋ := by rw [Int.le_floor]; push_cast; linarith
  have hnn : 0 ≤ ⌊u.im / h⌋ + J := by linarith
  have hk : (((⌊u.im / h⌋ + J).toNat : ℕ) : ℤ) = ⌊u.im / h⌋ + J := Int.toNat_of_nonneg hnn
  have hkR : (((⌊u.im / h⌋ + J).toNat : ℕ) : ℝ) = (⌊u.im / h⌋ : ℝ) + J := by exact_mod_cast hk
  rw [hkR]
  constructor
  · have := Int.floor_le (u.im / h)
    have : (⌊u.im / h⌋ : ℝ) * h ≤ u.im := by rwa [le_div_iff₀ hh] at this
    nlinarith
  · have := Int.lt_floor_add_one (u.im / h)
    have : u.im < ((⌊u.im / h⌋ : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at this
    nlinarith

noncomputable def Jl (T0 : ℝ) : ℕ := ⌊T0 / 3.48⌋₊ + 1

theorem lt_Jl {T0 : ℝ} (h : 0 ≤ T0) : T0 < Jl T0 * 3.48 := by
  unfold Jl; push_cast
  have := Nat.lt_floor_add_one (T0 / 3.48)
  rw [div_lt_iff₀ (by norm_num)] at this; linarith

noncomputable def ZL (N : ℕ) (T0 : ℝ) : ℝ :=
  Real.log (BP N (T0 + 3.48) / 0.355) / Real.log (10 / 2.3)

noncomputable def Z3 (N : ℕ) (T0 : ℝ) : ℝ := Real.log (BP N T0 / 0.355) / Real.log (10 / 3)
noncomputable def c3 (T0 : ℝ) : ℝ := 11 * 4.4 / T0 / Real.log (10 / 3)

noncomputable def E0b (N : ℕ) : ℝ := 112 * (Real.log (BP N 0 / 0.355) / Real.log (10 / 3))
noncomputable def E1b (N : ℕ) (T0 : ℝ) : ℝ :=
  ZL N T0 * ((1 / 3.48) * √(2 * π * 0.6647 * (2 * (Jl T0 * 3.48))) +
    √(2 * π * 0.1707 * (2 * (Jl T0 * 3.48))))
noncomputable def rhoB : ℝ := Real.exp (-(0.1398 * 4.4))
noncomputable def rhoA (δ : ℝ) : ℝ := Real.exp (-(1.93 * 4.4 / (π * (|δ| + 1))))
noncomputable def E2b (N : ℕ) (T0 δ : ℝ) : ℝ :=
  EB T0 * (2 * Z3 N T0 / (1 - rhoB) + 2 * c3 T0 / (1 - rhoB) ^ 2) +
    EA T0 δ * (2 * Z3 N T0 / (1 - rhoA δ) + 2 * c3 T0 / (1 - rhoA δ) ^ 2)

theorem log_ratio_pos {r : ℝ} (hr : 0 < r) (hr10 : r < 10) : 0 < Real.log (10 / r) :=
  Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)

theorem ZL_nonneg (N : ℕ) [NeZero N] (T0 : ℝ) : 0 ≤ ZL N T0 :=
  div_nonneg (log_BP_pos N _).le (log_ratio_pos (by norm_num) (by norm_num)).le

theorem Z3_nonneg (N : ℕ) [NeZero N] (T0 : ℝ) : 0 ≤ Z3 N T0 :=
  div_nonneg (log_BP_pos N _).le (log_ratio_pos (by norm_num) (by norm_num)).le

theorem c3_nonneg {T0 : ℝ} (h : 0 < T0) : 0 ≤ c3 T0 :=
  div_nonneg (by positivity) (log_ratio_pos (by norm_num) (by norm_num)).le

theorem count_tail_window {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T T0 : ℝ} (hT0 : 0 < T0) (S : Finset ℂ) (hS : S ⊆ zerosRect χ T)
    (hre : ∀ u ∈ S, 0 < u.re ∧ u.re < 1) (him : ∀ u ∈ S, T0 < |u.im|) (k : ℕ) :
    ∑ u ∈ S.filter (fun u => ⌊(|u.im| - T0) / 4.4⌋₊ = k), (multRect χ T u : ℝ) ≤
      2 * Z3 N T0 + 2 * c3 T0 * (k + 1) := by
  set F := S.filter (fun u => ⌊(|u.im| - T0) / 4.4⌋₊ = k) with hF
  set c := T0 + ((k : ℝ) + 1 / 2) * 4.4 with hc
  have hL3 := log_ratio_pos (r := 3) (by norm_num) (by norm_num)

  have hpos : ∀ u ∈ F, (k : ℝ) * 4.4 ≤ |u.im| - T0 ∧ |u.im| - T0 < ((k : ℝ) + 1) * 4.4 := by
    intro u hu
    obtain ⟨huS, hk⟩ := Finset.mem_filter.1 hu
    have h0 : 0 ≤ (|u.im| - T0) / 4.4 := div_nonneg (by linarith [him u huS]) (by norm_num)
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((|u.im| - T0) / 4.4)
    rw [hk] at h1 h2
    constructor
    · rwa [le_div_iff₀ (by norm_num)] at h1
    · rwa [div_lt_iff₀ (by norm_num)] at h2
  have hcount : ∀ (F' : Finset ℂ), F' ⊆ F → ∀ c' : ℝ, |c'| = c →
      (∀ u ∈ F', ‖u - (2 + c' * I)‖ ≤ 3) → ∑ u ∈ F', (multRect χ T u : ℝ) ≤ Z3 N T0 + c3 T0 * (k + 1) := by
    intro F' hF' c' hc' hball
    have h1 := sum_multRect_le hχ hχ1 F' ((hF'.trans (Finset.filter_subset _ _)).trans hS) c'
      (r := 3) (by norm_num) (by norm_num) hball
    have h2 : Real.log (BP N c' / 0.355) ≤ Real.log (BP N T0 / 0.355) + 11 * (((k : ℝ) + 1 / 2) * 4.4) / T0 := by
      have e : BP N c' = BP N (T0 + ((k : ℝ) + 1 / 2) * 4.4) := by
        unfold BP; rw [hc', hc, abs_of_pos (by positivity : (0:ℝ) < T0 + ((k : ℝ) + 1 / 2) * 4.4)]
      rw [e]; exact log_BP_growth N hT0 (by positivity)
    have h3 : 11 * (((k : ℝ) + 1 / 2) * 4.4) / T0 ≤ 11 * 4.4 / T0 * (k + 1) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT0]; nlinarith
    refine h1.trans ?_
    unfold Z3 c3
    rw [div_add' _ _ _ hL3.ne', div_le_div_iff_of_pos_right hL3]
    rw [show 11 * 4.4 / T0 / Real.log (10 / 3) * ((k : ℝ) + 1) * Real.log (10 / 3) = 11 * 4.4 / T0 * (k + 1) by
      field_simp]
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not F (fun u => 0 < u.im)]
  have hp := hcount (F.filter fun u => 0 < u.im) (Finset.filter_subset _ _) c
    (abs_of_pos (by positivity)) (fun u hu => by
      obtain ⟨huF, him0⟩ := Finset.mem_filter.1 hu
      obtain ⟨hp1, hp2⟩ := hpos u huF
      obtain ⟨hr1, hr2⟩ := hre u (Finset.mem_filter.1 huF).1
      rw [abs_of_pos him0] at hp1 hp2
      refine norm_le_of_re_im (a := 2) (b := 2.2) (by norm_num) ?_ ?_ (by norm_num)
      · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
        rw [abs_le]; constructor <;> linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
        rw [abs_le]; constructor <;> linarith)
  have hn := hcount (F.filter fun u => ¬ 0 < u.im) (Finset.filter_subset _ _) (-c)
    (by rw [abs_neg, abs_of_pos (by positivity)]) (fun u hu => by
      obtain ⟨huF, him0⟩ := Finset.mem_filter.1 hu
      obtain ⟨hp1, hp2⟩ := hpos u huF
      obtain ⟨hr1, hr2⟩ := hre u (Finset.mem_filter.1 huF).1
      push Not at him0
      rw [abs_of_nonpos him0] at hp1 hp2
      refine norm_le_of_re_im (a := 2) (b := 2.2) (by norm_num) ?_ ?_ (by norm_num)
      · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
        rw [abs_le]; constructor <;> linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
        rw [abs_le]; constructor <;> linarith)
  linarith

theorem count_line_window {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T T0 : ℝ} (hT0 : 0 ≤ T0) (S : Finset ℂ) (hS : S ⊆ zerosRect χ T)
    (hre : ∀ u ∈ S, u.re = 1 / 2) (him : ∀ u ∈ S, |u.im| ≤ T0) (k : ℕ) :
    ∑ u ∈ S.filter (fun u => (⌊u.im / 3.48⌋ + Jl T0).toNat = k), (multRect χ T u : ℝ) ≤ ZL N T0 := by
  set F := S.filter (fun u => (⌊u.im / 3.48⌋ + Jl T0).toNat = k) with hF
  rcases F.eq_empty_or_nonempty with hE | ⟨u0, hu0⟩
  · rw [hE, Finset.sum_empty]; exact ZL_nonneg N T0
  set c := ((k : ℝ) - Jl T0 + 1 / 2) * 3.48 with hc
  have hJ := lt_Jl hT0
  have hwin : ∀ u ∈ F, |u.im - c| ≤ 1.74 := by
    intro u hu
    obtain ⟨huS, hk⟩ := Finset.mem_filter.1 hu
    have hw := mem_line_window (h := 3.48) (by norm_num) hJ (him u huS)
    rw [hk] at hw
    rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
  have hball : ∀ u ∈ F, ‖u - (2 + c * I)‖ ≤ 2.3 := by
    intro u hu
    have hr := hre u (Finset.mem_filter.1 hu).1
    refine norm_le_of_re_im (a := 1.5) (b := 1.74) (by norm_num) ?_ ?_ (by norm_num)
    · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
      rw [hr]; norm_num
    · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
      simpa using hwin u hu
  have h1 := sum_multRect_le hχ hχ1 F ((Finset.filter_subset _ _).trans hS) c (r := 2.3)
    (by norm_num) (by norm_num) hball
  have hcT : |c| ≤ |T0 + 3.48| := by
    have h0 := hwin u0 hu0
    have h0' := him u0 (Finset.mem_filter.1 hu0).1
    rw [abs_of_pos (by linarith : (0:ℝ) < T0 + 3.48)]
    have := abs_sub_abs_le_abs_sub c u0.im
    rw [abs_sub_comm] at this
    linarith
  refine h1.trans ?_
  unfold ZL
  exact div_le_div_of_nonneg_right (log_BP_mono N hcT)
    (log_ratio_pos (by norm_num) (by norm_num)).le

theorem rhoB_lt_one : rhoB < 1 := by
  unfold rhoB; rw [Real.exp_lt_one_iff]; norm_num
theorem rhoA_lt_one (δ : ℝ) : rhoA δ < 1 := by
  unfold rhoA; rw [Real.exp_lt_one_iff]
  have : 0 < 1.93 * 4.4 / (π * (|δ| + 1)) := by positivity
  linarith

theorem zero_sum_bound {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) (δ : ℝ) {x : ℝ} (hx : 1 ≤ x) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0)
    (hG : ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2) (T : ℝ) :
    ‖∑ u ∈ zerosRect χ T, (multRect χ T u : ℂ) * (Gr u δ 0 * (x : ℂ) ^ u)‖ ≤
      E0b N + √x * E1b N T0 + x * E2b N T0 δ := by
  set Z := zerosRect χ T with hZ
  set m : ℂ → ℝ := fun u => (multRect χ T u : ℝ) with hmdef
  have hm : ∀ u, 0 ≤ m u := fun u => Nat.cast_nonneg _
  have hx0 : 0 < x := by linarith
  have h50 : 50 ≤ T0 := (le_max_right _ _).trans hT0
  have hT00 : 0 < T0 := by linarith
  have h1 : ‖∑ u ∈ Z, (multRect χ T u : ℂ) * (Gr u δ 0 * (x : ℂ) ^ u)‖ ≤
      ∑ u ∈ Z, m u * (‖Gr u δ 0‖ * x ^ u.re) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_cpow_x hx0]
  refine h1.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun u => u = 0),
    ← Finset.sum_filter_add_sum_filter_not (Z.filter fun u => ¬ u = 0) (fun u => |u.im| ≤ T0)]
  have hcases : ∀ u ∈ Z.filter (fun u => ¬ u = 0), χ.LFunction u = 0 ∧ 0 < u.re ∧ u.re < 1 := by
    intro u hu
    obtain ⟨huZ, hu0⟩ := Finset.mem_filter.1 hu
    obtain ⟨hL, -, hc⟩ := zerosRect_cases hχ hχ1 huZ
    rcases hc with h | h
    · exact absurd h hu0
    · exact ⟨hL, h⟩

  have hA : ∑ u ∈ Z.filter (fun u => u = 0), m u * (‖Gr u δ 0‖ * x ^ u.re) ≤ E0b N := by
    have hcount := sum_multRect_le hχ hχ1 (Z.filter fun u => u = 0) (Finset.filter_subset _ _) 0
      (r := 3) (by norm_num) (by norm_num) (fun u hu => by
        rw [(Finset.mem_filter.1 hu).2]; norm_num)
    have hG0 : ‖Gr 0 δ 0‖ ≤ 112 := by
      have := norm_G_uniform 0 δ (by simp) (by simp)
      simpa using this
    have hpt : ∀ u ∈ Z.filter (fun u => u = 0), m u * (‖Gr u δ 0‖ * x ^ u.re) ≤ m u * 112 := by
      intro u hu
      rw [(Finset.mem_filter.1 hu).2, Complex.zero_re, Real.rpow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left hG0 (hm 0)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]
    unfold E0b
    have : ∑ u ∈ Z.filter (fun u => u = 0), m u ≤ Real.log (BP N 0 / 0.355) / Real.log (10 / 3) := hcount
    nlinarith

  have hB : ∑ u ∈ (Z.filter fun u => ¬ u = 0).filter (fun u => |u.im| ≤ T0),
      m u * (‖Gr u δ 0‖ * x ^ u.re) ≤ √x * E1b N T0 := by
    set S := (Z.filter fun u => ¬ u = 0).filter (fun u => |u.im| ≤ T0) with hS
    have hSZ : S ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hre : ∀ u ∈ S, u.re = 1 / 2 := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      obtain ⟨hL, hr1, hr2⟩ := hcases u hu1
      exact hG u hL hr1 hr2 hu2
    have him : ∀ u ∈ S, |u.im| ≤ T0 := fun u hu => (Finset.mem_filter.1 hu).2
    have heq : ∀ u ∈ S, m u * (‖Gr u δ 0‖ * x ^ u.re) = √x * (m u * ‖fline δ u.im‖) := by
      intro u hu
      have hu' : u = ((1 / 2 : ℝ) : ℂ) + (u.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre u hu]
      rw [hre u hu, ← Real.sqrt_eq_rpow, fline, ← hu']; ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact sum_window_fline_le m (fun u _ => hm u) (h := 3.48) (by norm_num) hT00.le (Jl T0)
      (lt_Jl hT00.le) him (ZL_nonneg N T0)
      (fun k => count_line_window hχ hχ1 hT00.le S hSZ hre him k) δ

  have hC : ∑ u ∈ (Z.filter fun u => ¬ u = 0).filter (fun u => ¬ |u.im| ≤ T0),
      m u * (‖Gr u δ 0‖ * x ^ u.re) ≤ x * E2b N T0 δ := by
    set S := (Z.filter fun u => ¬ u = 0).filter (fun u => ¬ |u.im| ≤ T0) with hS
    have hSZ : S ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hre : ∀ u ∈ S, 0 < u.re ∧ u.re < 1 := fun u hu => (hcases u (Finset.mem_filter.1 hu).1).2
    have him : ∀ u ∈ S, T0 < |u.im| := fun u hu => not_le.1 (Finset.mem_filter.1 hu).2
    set idx : ℂ → ℕ := fun u => ⌊(|u.im| - T0) / 4.4⌋₊ with hidx
    have hidxle : ∀ u ∈ S, (idx u : ℝ) * 4.4 ≤ |u.im| - T0 := by
      intro u hu
      have h0 : 0 ≤ (|u.im| - T0) / 4.4 := div_nonneg (by linarith [him u hu]) (by norm_num)
      have := Nat.floor_le h0
      rwa [le_div_iff₀ (by norm_num)] at this
    have hpt : ∀ u ∈ S, m u * (‖Gr u δ 0‖ * x ^ u.re) ≤
        x * (m u * (EB T0 * rhoB ^ idx u) + m u * (EA T0 δ * rhoA δ ^ idx u)) := by
      intro u hu
      obtain ⟨hr1, hr2⟩ := hre u hu
      have hτ := him u hu
      have hGt := norm_G_tail u δ (by linarith) hr2.le hT0 hτ.le
      have hB' : Real.exp (-0.1398 * (|u.im| - T0)) ≤ rhoB ^ idx u := by
        unfold rhoB; rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        nlinarith [hidxle u hu]
      have hA' : EA T0 δ * Real.exp (-1.93 * ((|u.im| - T0) / (π * |δ|))) ≤
          EA T0 δ * rhoA δ ^ idx u := by
        by_cases hδ : δ = 0
        · unfold EA; simp [hδ]
        · refine mul_le_mul_of_nonneg_left ?_ (EA_nonneg T0 δ)
          unfold rhoA; rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.2
          have hδ0 : 0 < |δ| := abs_pos.2 hδ
          have hP : 0 < π * |δ| := by positivity
          have h1 : (idx u : ℝ) * 4.4 / (π * (|δ| + 1)) ≤ (|u.im| - T0) / (π * |δ|) := by
            calc (idx u : ℝ) * 4.4 / (π * (|δ| + 1)) ≤ (idx u : ℝ) * 4.4 / (π * |δ|) := by
                  apply div_le_div_of_nonneg_left (by positivity) hP; nlinarith [Real.pi_pos]
              _ ≤ _ := div_le_div_of_nonneg_right (hidxle u hu) hP.le
          have e : (idx u : ℝ) * -(1.93 * 4.4 / (π * (|δ| + 1))) =
              -1.93 * ((idx u : ℝ) * 4.4 / (π * (|δ| + 1))) := by ring
          rw [e]; nlinarith
      have hGb : ‖Gr u δ 0‖ ≤ EB T0 * rhoB ^ idx u + EA T0 δ * rhoA δ ^ idx u := by
        have := mul_le_mul_of_nonneg_left hB' (EB_nonneg hT00.le)
        linarith
      have hxr : x ^ u.re ≤ x := by
        calc x ^ u.re ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx hr2.le
          _ = x := Real.rpow_one x
      have hGn := norm_nonneg (Gr u δ 0)
      calc m u * (‖Gr u δ 0‖ * x ^ u.re) ≤ m u * ((EB T0 * rhoB ^ idx u + EA T0 δ * rhoA δ ^ idx u) * x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hGb hxr (Real.rpow_nonneg hx0.le _) (hGn.trans hGb)) (hm u)
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    rw [Finset.sum_add_distrib]
    have hZw : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => idx u = k), m u ≤ 2 * Z3 N T0 + 2 * c3 T0 * (k + 1) :=
      fun k => count_tail_window hχ hχ1 hT00 S hSZ hre him k
    have hZw' : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => idx u = k), m u ≤ 2 * Z3 N T0 + 2 * c3 T0 * (k + 1) :=
      hZw
    have g1 := sum_geom_windows m (fun u _ => hm u) idx (Z0 := 2 * Z3 N T0) (c := 2 * c3 T0)
      (E := EB T0) (ρ := rhoB) (by linarith [Z3_nonneg N T0]) (by linarith [c3_nonneg hT00])
      (EB_nonneg hT00.le) (Real.exp_pos _).le rhoB_lt_one (fun k => by
        have := hZw' k; linarith)
    have g2 := sum_geom_windows m (fun u _ => hm u) idx (Z0 := 2 * Z3 N T0) (c := 2 * c3 T0)
      (E := EA T0 δ) (ρ := rhoA δ) (by linarith [Z3_nonneg N T0]) (by linarith [c3_nonneg hT00])
      (EA_nonneg T0 δ) (Real.exp_pos _).le (rhoA_lt_one δ) (fun k => by
        have := hZw' k; linarith)
    unfold E2b
    linarith
  linarith

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.ZeroSumGen
noncomputable section
open Complex MeasureTheory Set Filter Metric
open scoped Real

namespace TernaryGoldbach.Explicit

structure PolyDatum (f : ℂ → ℂ) (B : ℝ → ℝ) (κ : ℝ) : Prop where
  diff : Differentiable ℂ f
  center_ge : ∀ T : ℝ, 0.355 ≤ ‖f (2 + T * I)‖
  bound : ∀ T : ℝ, ∀ w ∈ closedBall (2 + T * I) 10, ‖f w‖ ≤ B T
  B_ge : ∀ T : ℝ, 1 ≤ B T
  B_mono : ∀ T T' : ℝ, |T| ≤ |T'| → B T ≤ B T'
  growth : ∀ T0 m : ℝ, 0 < T0 → 0 ≤ m → Real.log (B (T0 + m) / 0.355) ≤ Real.log (B T0 / 0.355) + κ * m / T0
  κ_nonneg : 0 ≤ κ

variable {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ}

theorem PolyDatum.log_pos (hp : PolyDatum f B κ) (T : ℝ) : 0 < Real.log (B T / 0.355) := by
  apply Real.log_pos; rw [lt_div_iff₀ (by norm_num)]; linarith [hp.B_ge T]

theorem PolyDatum.log_mono (hp : PolyDatum f B κ) {T T' : ℝ} (h : |T| ≤ |T'|) :
    Real.log (B T / 0.355) ≤ Real.log (B T' / 0.355) :=
  Real.log_le_log (div_pos (by linarith [hp.B_ge T]) (by norm_num))
    (div_le_div_of_nonneg_right (hp.B_mono T T' h) (by norm_num))

theorem zero_count_polyG (hp : PolyDatum f B κ) (T : ℝ) {r : ℝ} (hr : 0 < r) (hr10 : r < 10) :
    ((∑ᶠ u, MeromorphicOn.divisor f (closedBall (2 + T * I) |r|) u : ℤ) : ℝ) ≤
      Real.log (B T / 0.355) / Real.log (10 / r) := by
  have hc := hp.center_ge T
  have hc0 : f (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := hp.B_ge T
  have hf : AnalyticOnNhd ℂ f (closedBall (2 + T * I) |(10 : ℝ)|) := fun z _ => hp.diff.analyticAt z
  have h := hf.sum_divisor_le (r := r) (R := 10) (by rw [abs_of_pos hr]; exact hr)
    (by rw [abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 10)]; exact hr10) (by linarith) hc0
    (fun w hw => hp.bound T w (sphere_subset_closedBall (by
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 10)] at hw)))
  refine h.trans ?_
  have hBc : ‖f (2 + T * I)‖ ≤ B T := hp.bound T _ (mem_closedBall_self (by norm_num))
  have hpos : 0 < B T / ‖f (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (B T / ‖f (2 + T * I)‖) ≤ Real.log (B T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith))

theorem sum_multRectD_le (hp : PolyDatum f B κ) {T : ℝ} (S : Finset ℂ) (hS : S ⊆ zerosRectD f T)
    (c : ℝ) {r : ℝ} (hr : 0 < r) (hr10 : r < 10) (hball : ∀ u ∈ S, ‖u - (2 + c * I)‖ ≤ r) :
    ∑ u ∈ S, (multRectD f T u : ℝ) ≤ Real.log (B c / 0.355) / Real.log (10 / r) := by
  have h1 := sum_divB_le_finsum hp.diff (c := 2) (R := RT T) (c' := 2 + c * I) (r' := r) S fun u hu => by
    have hu' := hS hu
    rw [zerosRectD, Finset.mem_filter] at hu'
    obtain ⟨hu1, -⟩ := mem_zerosIn hu'.1
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have : 0 ≤ RT T / 2 := le_trans (norm_nonneg _) hu1.le
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr]; exact hball u hu
  have h2 := zero_count_polyG hp c hr hr10
  unfold multRectD
  push_cast at h1 ⊢
  linarith

noncomputable def ZLg (B : ℝ → ℝ) (T0 : ℝ) : ℝ := Real.log (B (T0 + 3.48) / 0.355) / Real.log (10 / 2.3)

noncomputable def Z3g (B : ℝ → ℝ) (T0 : ℝ) : ℝ := Real.log (B T0 / 0.355) / Real.log (10 / 3)
noncomputable def c3g (κ T0 : ℝ) : ℝ := κ * 4.4 / T0 / Real.log (10 / 3)

theorem count_line_windowG (hp : PolyDatum f B κ) {T T0 : ℝ} (hT0 : 0 ≤ T0) (S : Finset ℂ)
    (hS : S ⊆ zerosRectD f T) (hre : ∀ u ∈ S, u.re = 1 / 2) (him : ∀ u ∈ S, |u.im| ≤ T0) (k : ℕ) :
    ∑ u ∈ S.filter (fun u => (⌊u.im / 3.48⌋ + Jl T0).toNat = k), (multRectD f T u : ℝ) ≤ ZLg B T0 := by
  set F := S.filter (fun u => (⌊u.im / 3.48⌋ + Jl T0).toNat = k) with hF
  rcases F.eq_empty_or_nonempty with hE | ⟨u0, hu0⟩
  · rw [hE, Finset.sum_empty]
    exact div_nonneg (hp.log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le
  set c := ((k : ℝ) - Jl T0 + 1 / 2) * 3.48 with hc
  have hJ := lt_Jl hT0
  have hwin : ∀ u ∈ F, |u.im - c| ≤ 1.74 := by
    intro u hu
    obtain ⟨huS, hk⟩ := Finset.mem_filter.1 hu
    have hw := mem_line_window (h := 3.48) (by norm_num) hJ (him u huS)
    rw [hk] at hw
    rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
  have hball : ∀ u ∈ F, ‖u - (2 + c * I)‖ ≤ 2.3 := by
    intro u hu
    have hr := hre u (Finset.mem_filter.1 hu).1
    refine norm_le_of_re_im (a := 1.5) (b := 1.74) (by norm_num) ?_ ?_ (by norm_num)
    · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
      rw [hr]; norm_num
    · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
      simpa using hwin u hu
  have h1 := sum_multRectD_le hp F ((Finset.filter_subset _ _).trans hS) c (r := 2.3)
    (by norm_num) (by norm_num) hball
  have hcT : |c| ≤ |T0 + 3.48| := by
    have h0 := hwin u0 hu0
    have h0' := him u0 (Finset.mem_filter.1 hu0).1
    rw [abs_of_pos (by linarith : (0:ℝ) < T0 + 3.48)]
    have := abs_sub_abs_le_abs_sub c u0.im
    rw [abs_sub_comm] at this
    linarith
  refine h1.trans ?_
  unfold ZLg
  exact div_le_div_of_nonneg_right (hp.log_mono hcT) (log_ratio_pos (by norm_num) (by norm_num)).le

theorem count_tail_windowG (hp : PolyDatum f B κ) {T T0 : ℝ} (hT0 : 0 < T0) (S : Finset ℂ)
    (hS : S ⊆ zerosRectD f T) (hre : ∀ u ∈ S, 0 < u.re ∧ u.re < 1) (him : ∀ u ∈ S, T0 < |u.im|)
    (k : ℕ) :
    ∑ u ∈ S.filter (fun u => ⌊(|u.im| - T0) / 4.4⌋₊ = k), (multRectD f T u : ℝ) ≤
      2 * Z3g B T0 + 2 * c3g κ T0 * (k + 1) := by
  set F := S.filter (fun u => ⌊(|u.im| - T0) / 4.4⌋₊ = k) with hF
  set c := T0 + ((k : ℝ) + 1 / 2) * 4.4 with hc
  have hL3 := log_ratio_pos (r := 3) (by norm_num) (by norm_num)
  have hpos : ∀ u ∈ F, (k : ℝ) * 4.4 ≤ |u.im| - T0 ∧ |u.im| - T0 < ((k : ℝ) + 1) * 4.4 := by
    intro u hu
    obtain ⟨huS, hk⟩ := Finset.mem_filter.1 hu
    have h0 : 0 ≤ (|u.im| - T0) / 4.4 := div_nonneg (by linarith [him u huS]) (by norm_num)
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((|u.im| - T0) / 4.4)
    rw [hk] at h1 h2
    constructor
    · rwa [le_div_iff₀ (by norm_num)] at h1
    · rwa [div_lt_iff₀ (by norm_num)] at h2
  have hcount : ∀ (F' : Finset ℂ), F' ⊆ F → ∀ c' : ℝ, |c'| = c →
      (∀ u ∈ F', ‖u - (2 + c' * I)‖ ≤ 3) →
        ∑ u ∈ F', (multRectD f T u : ℝ) ≤ Z3g B T0 + c3g κ T0 * (k + 1) := by
    intro F' hF' c' hc' hball
    have h1 := sum_multRectD_le hp F' ((hF'.trans (Finset.filter_subset _ _)).trans hS) c'
      (r := 3) (by norm_num) (by norm_num) hball
    have h2 : Real.log (B c' / 0.355) ≤ Real.log (B T0 / 0.355) + κ * (((k : ℝ) + 1 / 2) * 4.4) / T0 := by
      have e : Real.log (B c' / 0.355) ≤ Real.log (B (T0 + ((k : ℝ) + 1 / 2) * 4.4) / 0.355) := by
        apply hp.log_mono
        rw [hc', hc, abs_of_pos (by positivity : (0:ℝ) < T0 + ((k : ℝ) + 1 / 2) * 4.4)]
      exact e.trans (hp.growth T0 _ hT0 (by positivity))
    have h3 : κ * (((k : ℝ) + 1 / 2) * 4.4) / T0 ≤ κ * 4.4 / T0 * (k + 1) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT0]
      have := hp.κ_nonneg
      nlinarith
    refine h1.trans ?_
    unfold Z3g c3g
    rw [div_add' _ _ _ hL3.ne', div_le_div_iff_of_pos_right hL3]
    rw [show κ * 4.4 / T0 / Real.log (10 / 3) * ((k : ℝ) + 1) * Real.log (10 / 3) =
      κ * 4.4 / T0 * (k + 1) by field_simp]
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not F (fun u => 0 < u.im)]
  have hp' := hcount (F.filter fun u => 0 < u.im) (Finset.filter_subset _ _) c
    (abs_of_pos (by positivity)) (fun u hu => by
      obtain ⟨huF, him0⟩ := Finset.mem_filter.1 hu
      obtain ⟨hp1, hp2⟩ := hpos u huF
      obtain ⟨hr1, hr2⟩ := hre u (Finset.mem_filter.1 huF).1
      rw [abs_of_pos him0] at hp1 hp2
      refine norm_le_of_re_im (a := 2) (b := 2.2) (by norm_num) ?_ ?_ (by norm_num)
      · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
        rw [abs_le]; constructor <;> linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
        rw [abs_le]; constructor <;> linarith)
  have hn := hcount (F.filter fun u => ¬ 0 < u.im) (Finset.filter_subset _ _) (-c)
    (by rw [abs_neg, abs_of_pos (by positivity)]) (fun u hu => by
      obtain ⟨huF, him0⟩ := Finset.mem_filter.1 hu
      obtain ⟨hp1, hp2⟩ := hpos u huF
      obtain ⟨hr1, hr2⟩ := hre u (Finset.mem_filter.1 huF).1
      push Not at him0
      rw [abs_of_nonpos him0] at hp1 hp2
      refine norm_le_of_re_im (a := 2) (b := 2.2) (by norm_num) ?_ ?_ (by norm_num)
      · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
        rw [abs_le]; constructor <;> linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
        rw [abs_le]; constructor <;> linarith)
  linarith

noncomputable def E1g (B : ℝ → ℝ) (T0 Q1 Q2 : ℝ) : ℝ :=
  ZLg B T0 * ((1 / 3.48) * √(Q1 * (2 * (Jl T0 * 3.48))) + √(Q2 * (2 * (Jl T0 * 3.48))))

noncomputable def E2g (B : ℝ → ℝ) (κ T0 EB' EA' ρB ρA : ℝ) : ℝ :=
  EB' * (2 * Z3g B T0 / (1 - ρB) + 2 * c3g κ T0 / (1 - ρB) ^ 2) +
    EA' * (2 * Z3g B T0 / (1 - ρA) + 2 * c3g κ T0 / (1 - ρA) ^ 2)

theorem zero_sum_boundG (hp : PolyDatum f B κ)
    (hcls : ∀ T : ℝ, ∀ u ∈ zerosRectD f T, f u = 0 ∧ (u = 0 ∨ (0 < u.re ∧ u.re < 1)))
    {T0 : ℝ} (hT0 : 50 ≤ T0)
    (hG : ∀ ρ : ℂ, f ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2)
    (M : ℂ → ℂ) {G0 : ℝ} (hM0 : ‖M 0‖ ≤ G0)
    {F F' : ℝ → ℂ} (hMF : ∀ t : ℝ, M (((1 / 2 : ℝ) : ℂ) + t * I) = F t)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2)
    (hF2 : Integrable fun t => ‖F t‖ ^ 2) (hF2' : Integrable fun t => ‖F' t‖ ^ 2)
    (hFQ : ∫ t, ‖F t‖ ^ 2 ≤ Q1) (hFQ' : ∫ t, ‖F' t‖ ^ 2 ≤ Q2)
    {EB' EA' ρB ρA : ℝ} (hEB : 0 ≤ EB') (hEA : 0 ≤ EA') (hρB0 : 0 ≤ ρB) (hρB1 : ρB < 1)
    (hρA0 : 0 ≤ ρA) (hρA1 : ρA < 1)
    (htail : ∀ s : ℂ, 0 < s.re → s.re < 1 → T0 < |s.im| →
      ‖M s‖ ≤ EB' * ρB ^ ⌊(|s.im| - T0) / 4.4⌋₊ + EA' * ρA ^ ⌊(|s.im| - T0) / 4.4⌋₊)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    ‖∑ u ∈ zerosRectD f T, (multRectD f T u : ℂ) * (M u * (x : ℂ) ^ u)‖ ≤
      G0 * Z3g B 0 + √x * E1g B T0 Q1 Q2 + x * E2g B κ T0 EB' EA' ρB ρA := by
  set Z := zerosRectD f T with hZ
  set m : ℂ → ℝ := fun u => (multRectD f T u : ℝ) with hmdef
  have hm : ∀ u, 0 ≤ m u := fun u => Nat.cast_nonneg _
  have hx0 : 0 < x := by linarith
  have hT00 : 0 < T0 := by linarith
  have h1 : ‖∑ u ∈ Z, (multRectD f T u : ℂ) * (M u * (x : ℂ) ^ u)‖ ≤
      ∑ u ∈ Z, m u * (‖M u‖ * x ^ u.re) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_cpow_x hx0]
  refine h1.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun u => u = 0),
    ← Finset.sum_filter_add_sum_filter_not (Z.filter fun u => ¬ u = 0) (fun u => |u.im| ≤ T0)]
  have hcases : ∀ u ∈ Z.filter (fun u => ¬ u = 0), f u = 0 ∧ 0 < u.re ∧ u.re < 1 := by
    intro u hu
    obtain ⟨huZ, hu0⟩ := Finset.mem_filter.1 hu
    obtain ⟨hL, hc⟩ := hcls T u huZ
    rcases hc with h | h
    · exact absurd h hu0
    · exact ⟨hL, h⟩
  have hG00 : 0 ≤ G0 := (norm_nonneg _).trans hM0

  have hA : ∑ u ∈ Z.filter (fun u => u = 0), m u * (‖M u‖ * x ^ u.re) ≤ G0 * Z3g B 0 := by
    have hcount := sum_multRectD_le hp (Z.filter fun u => u = 0) (Finset.filter_subset _ _) 0
      (r := 3) (by norm_num) (by norm_num) (fun u hu => by
        rw [(Finset.mem_filter.1 hu).2]; norm_num)
    have hpt : ∀ u ∈ Z.filter (fun u => u = 0), m u * (‖M u‖ * x ^ u.re) ≤ m u * G0 := by
      intro u hu
      rw [(Finset.mem_filter.1 hu).2, Complex.zero_re, Real.rpow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left hM0 (hm 0)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul, mul_comm]
    have : ∑ u ∈ Z.filter (fun u => u = 0), m u ≤ Z3g B 0 := by
      unfold Z3g; simpa using hcount
    exact mul_le_mul_of_nonneg_left this hG00

  have hB : ∑ u ∈ (Z.filter fun u => ¬ u = 0).filter (fun u => |u.im| ≤ T0),
      m u * (‖M u‖ * x ^ u.re) ≤ √x * E1g B T0 Q1 Q2 := by
    set S := (Z.filter fun u => ¬ u = 0).filter (fun u => |u.im| ≤ T0) with hS
    have hSZ : S ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hre : ∀ u ∈ S, u.re = 1 / 2 := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      obtain ⟨hL, hr1, hr2⟩ := hcases u hu1
      exact hG u hL hr1 hr2 hu2
    have him : ∀ u ∈ S, |u.im| ≤ T0 := fun u hu => (Finset.mem_filter.1 hu).2
    have heq : ∀ u ∈ S, m u * (‖M u‖ * x ^ u.re) = √x * (m u * ‖F u.im‖) := by
      intro u hu
      have hu' : u = ((1 / 2 : ℝ) : ℂ) + (u.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre u hu]
      rw [hre u hu, ← Real.sqrt_eq_rpow, ← hMF u.im, ← hu']; ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hJ := lt_Jl hT00.le
    have hJh : 0 < (Jl T0 : ℝ) * 3.48 := by linarith
    have hZL0 : 0 ≤ ZLg B T0 :=
      div_nonneg (hp.log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le
    refine (sum_window_le m (fun u _ => hm u) (h := 3.48) (by norm_num) (Jl T0) hJ him hZL0
      (fun k => count_line_windowG hp hT00.le S hSZ hre him k) hF hF').trans ?_
    unfold E1g
    refine mul_le_mul_of_nonneg_left ?_ hZL0
    have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
    have e : (Jl T0 : ℝ) * 3.48 - -(Jl T0 * 3.48) = 2 * (Jl T0 * 3.48) := by ring
    have i1 := intervalIntegral_norm_le_sqrt hFc hF2 hQ1 hFQ (a := -(Jl T0 * 3.48))
      (b := Jl T0 * 3.48) (by linarith)
    have i2 := intervalIntegral_norm_le_sqrt hF' hF2' hQ2 hFQ' (a := -(Jl T0 * 3.48))
      (b := Jl T0 * 3.48) (by linarith)
    rw [e] at i1 i2
    have := mul_le_mul_of_nonneg_left i1 (by positivity : (0:ℝ) ≤ 1 / 3.48)
    linarith

  have hC : ∑ u ∈ (Z.filter fun u => ¬ u = 0).filter (fun u => ¬ |u.im| ≤ T0),
      m u * (‖M u‖ * x ^ u.re) ≤ x * E2g B κ T0 EB' EA' ρB ρA := by
    set S := (Z.filter fun u => ¬ u = 0).filter (fun u => ¬ |u.im| ≤ T0) with hS
    have hSZ : S ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hre : ∀ u ∈ S, 0 < u.re ∧ u.re < 1 := fun u hu => (hcases u (Finset.mem_filter.1 hu).1).2
    have him : ∀ u ∈ S, T0 < |u.im| := fun u hu => not_le.1 (Finset.mem_filter.1 hu).2
    set idx : ℂ → ℕ := fun u => ⌊(|u.im| - T0) / 4.4⌋₊ with hidx
    have hpt : ∀ u ∈ S, m u * (‖M u‖ * x ^ u.re) ≤
        x * (m u * (EB' * ρB ^ idx u) + m u * (EA' * ρA ^ idx u)) := by
      intro u hu
      obtain ⟨hr1, hr2⟩ := hre u hu
      have hGb := htail u hr1 hr2 (him u hu)
      have hxr : x ^ u.re ≤ x := by
        calc x ^ u.re ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx hr2.le
          _ = x := Real.rpow_one x
      have hGn := norm_nonneg (M u)
      calc m u * (‖M u‖ * x ^ u.re) ≤ m u * ((EB' * ρB ^ idx u + EA' * ρA ^ idx u) * x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hGb hxr (Real.rpow_nonneg hx0.le _) (hGn.trans hGb)) (hm u)
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    rw [Finset.sum_add_distrib]
    have hZw : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => idx u = k), m u ≤ 2 * Z3g B T0 + 2 * c3g κ T0 * (k + 1) :=
      fun k => count_tail_windowG hp hT00 S hSZ hre him k
    have hZ3 : 0 ≤ Z3g B T0 :=
      div_nonneg (hp.log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le
    have hc3 : 0 ≤ c3g κ T0 :=
      div_nonneg (div_nonneg (mul_nonneg hp.κ_nonneg (by norm_num)) hT00.le)
        (log_ratio_pos (by norm_num) (by norm_num)).le
    have g1 := sum_geom_windows m (fun u _ => hm u) idx (Z0 := 2 * Z3g B T0) (c := 2 * c3g κ T0)
      (E := EB') (ρ := ρB) (by linarith) (by linarith) hEB hρB0 hρB1 (fun k => by
        have := hZw k; linarith)
    have g2 := sum_geom_windows m (fun u _ => hm u) idx (Z0 := 2 * Z3g B T0) (c := 2 * c3g κ T0)
      (E := EA') (ρ := ρA) (by linarith) (by linarith) hEA hρA0 hρA1 (fun k => by
        have := hZw k; linarith)
    unfold E2g
    linarith
  linarith

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.ExplicitBound
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace TernaryGoldbach.Explicit

theorem integral_exp_neg_mul_abs {θ : ℝ} (hθ : 0 < θ) :
    ∫ y : ℝ, Real.exp (-(θ * |y|)) = 2 / θ := by
  have := integral_comp_abs (f := fun t => Real.exp (-(θ * t)))
  rw [this]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := θ) one_pos hθ
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
  rw [h]; ring

theorem integral_abs_mul_exp_neg_mul_abs {θ : ℝ} (hθ : 0 < θ) :
    ∫ y : ℝ, |y| * Real.exp (-(θ * |y|)) = 2 / θ ^ 2 := by
  have := integral_comp_abs (f := fun t => t * Real.exp (-(θ * t)))
  rw [this]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := θ) two_pos hθ
  have e : ∫ t in Ioi (0:ℝ), t * Real.exp (-(θ * t)) =
      ∫ t in Ioi (0:ℝ), t ^ ((2:ℝ) - 1) * Real.exp (-(θ * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    norm_num
  rw [e, h, Real.Gamma_two, Real.rpow_two]
  field_simp

theorem integrable_abs_mul_exp {θ : ℝ} (hθ : 0 < θ) :
    Integrable fun y : ℝ => |y| * Real.exp (-(θ * |y|)) := by
  refine ((integrable_exp_neg_abs (c := θ / 2) (by positivity)).const_mul (2 / θ)).mono'
    (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have ha : θ / 2 * |y| ≤ Real.exp (θ / 2 * |y|) := by
    linarith [Real.add_one_le_exp (θ / 2 * |y|)]
  have hE : Real.exp (θ / 2 * |y|) * Real.exp (-(θ * |y|)) = Real.exp (-(θ / 2 * |y|)) := by
    rw [← Real.exp_add]; ring_nf
  calc |y| * Real.exp (-(θ * |y|)) = 2 / θ * (θ / 2 * |y| * Real.exp (-(θ * |y|))) := by
        field_simp
    _ ≤ 2 / θ * (Real.exp (θ / 2 * |y|) * Real.exp (-(θ * |y|))) := by gcongr
    _ = 2 / θ * Real.exp (-(θ / 2 * |y|)) := by rw [hE]

noncomputable def Vb (N : ℕ) (δ : ℝ) : ℝ :=
  112 * (2 / Real.log 2 + 4.8) * ((DN N + 37) * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2))

theorem norm_integral_hInt_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖∫ y : ℝ, hInt χ δ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ x ^ (-(1 / 2) : ℝ) * Vb N δ := by
  set θ := thetaD δ with hθ
  have hθ0 : 0 < θ := thetaD_pos δ
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hc₁0 : 0 ≤ c₁ := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  have hD : 0 ≤ DN N + 37 := by linarith [DN_nonneg N]
  set g : ℝ → ℝ := fun y => x ^ (-(1 / 2) : ℝ) * 112 * c₁ *
    ((DN N + 37) * Real.exp (-(θ * |y|)) + 2.6 * (|y| * Real.exp (-(θ * |y|)))) with hg
  have hgi : Integrable g :=
    (((integrable_exp_neg_abs hθ0).const_mul (DN N + 37)).add
      ((integrable_abs_mul_exp hθ0).const_mul 2.6)).const_mul _
  have hpt : ∀ y : ℝ, ‖hInt χ δ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ g y := by
    intro y
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hsim : s.im = y := by simp [hs]
    rw [hInt, norm_mul, norm_mul, norm_cpow_x hx, hsre]
    have hL := norm_logDeriv_L_left hχ hχ1 y
    have hLB := LB_le_linear (N := N) y
    have hL' : ‖logDeriv χ.LFunction s‖ ≤ c₁ * (DN N + 37 + 2.6 * |y|) := by
      refine hL.trans ?_
      have e : Real.log (BT N y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (BT N y / 0.355) =
          c₁ * Real.log (BT N y / 0.355) := by rw [hc₁]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left hLB hc₁0
    have hGs := norm_G_uniform s δ (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
    rw [hsim] at hGs
    have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have e2 : x ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) := by norm_num
    calc ‖logDeriv χ.LFunction s‖ * (‖Gr s δ 0‖ * x ^ (-1 / 2 : ℝ))
        ≤ (c₁ * (DN N + 37 + 2.6 * |y|)) * (112 * Real.exp (-(θ * |y|)) * x ^ (-1 / 2 : ℝ)) :=
          mul_le_mul hL' (mul_le_mul_of_nonneg_right hGs hxp) (by positivity) (by positivity)
      _ = g y := by rw [hg, e2]; ring
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [hg, integral_const_mul, integral_add ((integrable_exp_neg_abs hθ0).const_mul _)
    ((integrable_abs_mul_exp hθ0).const_mul _), integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_abs hθ0, integral_abs_mul_exp_neg_mul_abs hθ0]
  unfold Vb; rw [← hθ, ← hc₁]; ring

theorem norm_Ssum_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) (δ : ℝ) {x : ℝ} (hx : 1 ≤ x) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0)
    (hG : ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2) :
    ‖Ssum χ δ x‖ ≤ E0b N + √x * E1b N T0 + x * E2b N T0 δ + x ^ (-(1 / 2) : ℝ) * Vb N δ / (2 * π) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨Tk, -, hlim⟩ := explicit_formula hχ hχ1 δ hx0
  set I0 := ∫ y : ℝ, hInt χ δ x (((-1 / 2 : ℝ) : ℂ) + y * I) with hI0
  have h1 : ‖-Ssum χ δ x - (1 / (2 * π) : ℂ) * I0‖ ≤ E0b N + √x * E1b N T0 + x * E2b N T0 δ :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun k =>
      zero_sum_bound hχ hχ1 δ hx hT0 hG (Tk k)
  have h2 : ‖(1 / (2 * π) : ℂ) * I0‖ ≤ x ^ (-(1 / 2) : ℝ) * Vb N δ / (2 * π) := by
    rw [norm_mul]
    have : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [this, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (norm_integral_hInt_le hχ hχ1 δ hx0) (by positivity)
  have e : Ssum χ δ x = -((-Ssum χ δ x - (1 / (2 * π) : ℂ) * I0) + (1 / (2 * π) : ℂ) * I0) := by ring
  rw [e, norm_neg]
  exact (norm_add_le _ _).trans (by linarith)

theorem gauss_sq_anti {u u' : ℝ} (hu : 10 ≤ u) (huu : u ≤ u') :
    u' ^ 2 * Real.exp (-0.1065 * u' ^ 2) ≤ u ^ 2 * Real.exp (-0.1065 * u ^ 2) := by
  have h1 : u' ^ 2 ≤ u ^ 2 * Real.exp ((u' ^ 2 - u ^ 2) / u ^ 2) :=
    le_mul_exp_sub (by positivity) (by nlinarith)
  have h2 : (u' ^ 2 - u ^ 2) / u ^ 2 ≤ 0.1065 * (u' ^ 2 - u ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hd : 0 ≤ u' ^ 2 - u ^ 2 := by nlinarith
    have hu2 : 100 ≤ u ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hu2 hd]
  calc u' ^ 2 * Real.exp (-0.1065 * u' ^ 2)
      ≤ u ^ 2 * Real.exp (0.1065 * (u' ^ 2 - u ^ 2)) * Real.exp (-0.1065 * u' ^ 2) := by
        gcongr; exact h1.trans (by gcongr)
    _ = u ^ 2 * Real.exp (-0.1065 * u ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem EA_mono {T0 δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hT : 10 * π * |δ| ≤ T0) :
    EA T0 (δ * r) ≤ EA T0 δ := by
  by_cases hδ : δ = 0
  · simp [EA, hδ]
  have hδr : δ * r ≠ 0 := mul_ne_zero hδ hr.ne'
  have hδ0 : 0 < |δ| := abs_pos.2 hδ
  unfold EA
  rw [if_neg hδr, if_neg hδ]
  have hP : 0 < π * |δ| := by positivity
  have hu : 10 ≤ T0 / (π * |δ|) := by rw [le_div_iff₀ hP]; linarith
  have huu : T0 / (π * |δ|) ≤ T0 / (π * |δ * r|) := by
    rw [abs_mul, abs_of_pos hr]
    have hT0 : 0 ≤ T0 := by have := Real.pi_pos; nlinarith
    apply div_le_div_of_nonneg_left hT0 (by positivity)
    nlinarith [Real.pi_pos]
  have := gauss_sq_anti hu huu
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left this (by norm_num)

theorem rhoA_mono {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : rhoA (δ * r) ≤ rhoA δ := by
  unfold rhoA
  apply Real.exp_le_exp.2
  rw [neg_le_neg_iff, abs_mul, abs_of_pos hr]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have := Real.pi_pos
  have : |δ| * r ≤ |δ| := mul_le_of_le_one_right (abs_nonneg δ) hr1
  nlinarith

theorem inv_one_sub_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : 1 / (1 - a) ≤ 1 / (1 - b) :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

theorem E2b_mono {N : ℕ} [NeZero N] {T0 δ r : ℝ} (hT0 : 0 < T0) (hr : 0 < r) (hr1 : r ≤ 1)
    (hT : 10 * π * |δ| ≤ T0) : E2b N T0 (δ * r) ≤ E2b N T0 δ := by
  unfold E2b
  have hZ := Z3_nonneg N T0
  have hc := c3_nonneg hT0
  have h1 := inv_one_sub_mono (rhoA_mono (δ := δ) hr hr1) (rhoA_lt_one δ)
  have h0 : 0 ≤ 1 / (1 - rhoA (δ * r)) := by have := rhoA_lt_one (δ * r); rw [one_div]; exact inv_nonneg.2 (by linarith)
  have h2 : 1 / (1 - rhoA (δ * r)) ^ 2 ≤ 1 / (1 - rhoA δ) ^ 2 := by
    have := pow_le_pow_left₀ h0 h1 2
    rwa [div_pow, div_pow, one_pow] at this
  have hA := EA_mono (T0 := T0) hr hr1 hT
  have hA0 := EA_nonneg T0 (δ * r)
  have hX : 2 * Z3 N T0 / (1 - rhoA (δ * r)) + 2 * c3 T0 / (1 - rhoA (δ * r)) ^ 2 ≤
      2 * Z3 N T0 / (1 - rhoA δ) + 2 * c3 T0 / (1 - rhoA δ) ^ 2 := by
    rw [div_eq_mul_one_div (2 * Z3 N T0), div_eq_mul_one_div (2 * c3 T0),
      div_eq_mul_one_div (2 * Z3 N T0) (1 - rhoA δ), div_eq_mul_one_div (2 * c3 T0) ((1 - rhoA δ) ^ 2)]
    gcongr
  have hX0 : 0 ≤ 2 * Z3 N T0 / (1 - rhoA (δ * r)) + 2 * c3 T0 / (1 - rhoA (δ * r)) ^ 2 := by
    have := rhoA_lt_one (δ * r)
    have : 0 < 1 - rhoA (δ * r) := by linarith
    positivity
  have := mul_le_mul hA hX hX0 (EA_nonneg T0 δ)
  linarith

theorem thetaD_anti {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : thetaD δ ≤ thetaD (δ * r) := by
  unfold thetaD
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [abs_mul, abs_of_pos hr]
  have : |δ| * r ≤ |δ| := mul_le_of_le_one_right (abs_nonneg δ) hr1
  linarith

theorem Vb_nonneg (N : ℕ) [NeZero N] (δ : ℝ) : 0 ≤ Vb N δ := by
  unfold Vb
  have := DN_nonneg N
  have := thetaD_pos δ
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem Vb_mono {N : ℕ} [NeZero N] {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : Vb N (δ * r) ≤ Vb N δ := by
  unfold Vb
  have hθ := thetaD_anti (δ := δ) hr hr1
  have hθ0 := thetaD_pos δ
  have hD := DN_nonneg N
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  gcongr

theorem E0b_nonneg (N : ℕ) [NeZero N] : 0 ≤ E0b N := by
  unfold E0b
  exact mul_nonneg (by norm_num) (div_nonneg (log_BP_pos N _).le
    (log_ratio_pos (by norm_num) (by norm_num)).le)

theorem E1b_nonneg (N : ℕ) [NeZero N] (T0 : ℝ) : 0 ≤ E1b N T0 := by
  unfold E1b; exact mul_nonneg (ZL_nonneg N T0) (by positivity)

theorem log_BP_eq (N : ℕ) [NeZero N] (T : ℝ) :
    Real.log (BP N T / 0.355) = Real.log 1400 + 9 * Real.log N + Real.log (N + 1) +
      Real.log (|T| + 22) + 10 * Real.log (1.25 * (|T| + 11)) - Real.log 0.355 := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold BP
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow (by positivity)]
  push_cast; ring

theorem inv_one_sub_exp_neg_le {a : ℝ} (ha : 0 < a) : 1 / (1 - Real.exp (-a)) ≤ 1 + 1 / a := by
  have h1 : Real.exp (-a) ≤ 1 / (1 + a) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp a])
  have h2 : a / (1 + a) ≤ 1 - Real.exp (-a) := by
    have : 1 - 1 / (1 + a) = a / (1 + a) := by field_simp; ring
    linarith
  calc 1 / (1 - Real.exp (-a)) ≤ 1 / (a / (1 + a)) :=
        one_div_le_one_div_of_le (by positivity) h2
    _ = 1 + 1 / a := by field_simp; ring

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.ZetaGrowth
noncomputable section
open Complex MeasureTheory Set Filter Asymptotics
open scoped Real Topology

namespace TernaryGoldbach.Explicit

noncomputable def zetaF : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1

theorem zetaF_of_ne {s : ℂ} (hs : s ≠ 1) : zetaF s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _

theorem zetaF_one : zetaF 1 = 1 := Function.update_self _ _ _

theorem differentiableAt_zetaF_of_ne {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ zetaF s := by
  have : zetaF =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using zetaF_of_ne ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    this

theorem differentiable_zetaF : Differentiable ℂ zetaF := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact differentiableAt_zetaF_of_ne hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact differentiableAt_zetaF_of_ne ht
    · simpa only [zetaF, continuousAt_update_same] using riemannZeta_residue_one

noncomputable def saw (t : ℝ) : ℂ := ((⌊t⌋₊ : ℝ) : ℂ) - t

theorem norm_saw_le {t : ℝ} (ht : 0 ≤ t) : ‖saw t‖ ≤ 1 := by
  rw [saw, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (by linarith [Nat.floor_le ht])]
  linarith [Nat.lt_floor_add_one t]

theorem measurable_saw : Measurable saw := by
  unfold saw
  exact (Complex.measurable_ofReal.comp (measurable_from_nat.comp Nat.measurable_floor)).sub
    Complex.measurable_ofReal

noncomputable def Izeta (s : ℂ) : ℂ := ∫ t in Ioi (1:ℝ), saw t * (t : ℂ) ^ (-(s + 1))

theorem aesm_saw_integrand (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (volume.restrict (Ioi 1)) := by
  refine measurable_saw.aestronglyMeasurable.mul ?_
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  exact (Complex.continuousAt_ofReal_cpow_const t _
    (Or.inr (by have : (1:ℝ) < t := ht; positivity))).continuousWithinAt

theorem integrableOn_saw_integrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
    (1 : ℝ)).mono' (aesm_saw_integrand s) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : (0:ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, norm_cpow_neg ht']
  exact mul_le_mul_of_nonneg_right (norm_saw_le ht'.le) (Real.rpow_nonneg ht'.le _)

theorem hasDerivAt_Izeta {s₀ : ℂ} (hs : 0 < s₀.re) :
    HasDerivAt Izeta (∫ t in Ioi (1:ℝ), saw t * (t : ℂ) ^ (-(s₀ + 1)) * (-(Real.log t : ℂ))) s₀ := by
  set σ₀ := s₀.re
  have hball : ∀ s ∈ Metric.ball s₀ (σ₀ / 2), σ₀ / 2 < s.re := fun s hs' => by
    rw [Metric.mem_ball, dist_eq_norm] at hs'
    have := Complex.abs_re_le_norm (s - s₀)
    rw [Complex.sub_re] at this
    linarith [neg_abs_le (s.re - s₀.re)]
  have hbd : IntegrableOn (fun t : ℝ => (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := fun s t => saw t * (t : ℂ) ^ (-(s + 1)))
    (F' := fun s t => saw t * (t : ℂ) ^ (-(s + 1)) * (-(Real.log t : ℂ))) (x₀ := s₀)
    (bound := fun t => (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1))
    (Metric.ball_mem_nhds s₀ (half_pos hs))
    (Filter.Eventually.of_forall fun s => aesm_saw_integrand s)
    (integrableOn_saw_integrand hs)
    ((aesm_saw_integrand s₀).mul
      (Complex.measurable_ofReal.comp Real.measurable_log).neg.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s hs' => by
      have ht' : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := by linarith
      have hσ := hball s hs'
      rw [norm_mul, norm_mul, norm_cpow_neg ht0, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht'.le)]
      have hlog : Real.log t ≤ t ^ (σ₀ / 4) / (σ₀ / 4) := Real.log_le_rpow_div ht0.le (by positivity)
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ / 2) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)
      have e : t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) = (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by
        rw [mul_div_assoc', ← Real.rpow_add ht0, show -(σ₀ / 2) - 1 + σ₀ / 4 = -(σ₀ / 4) - 1 by ring]
        field_simp
      calc ‖saw t‖ * t ^ (-(s.re + 1)) * Real.log t
          ≤ (1 : ℝ) * t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) :=
            mul_le_mul (mul_le_mul (norm_saw_le ht0.le) hpow (Real.rpow_nonneg ht0.le _)
              (by positivity)) hlog (Real.log_nonneg ht'.le) (by positivity)
          _ = (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by rw [mul_assoc, e]; ring))
    hbd
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s _ => by
      have ht0 : (0:ℝ) < t := lt_trans one_pos ht
      have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have h1 : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
      refine ((h1.const_cpow (Or.inl ht0')).const_mul (saw t)).congr_deriv ?_
      rw [← Complex.ofReal_log ht0.le]; ring))
  exact h.2

theorem riemannZeta_eq_Izeta {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) + s * Izeta s := by
  have hs0 : 0 < s.re := by linarith
  rw [← LSeries_one_eq_riemannZeta hs]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
    simp
  have hsum : LSeriesSummable 1 s := by
    rw [show (1 : ℕ → ℂ) = fun _ => 1 from rfl]
    exact (LSeriesSummable_one_iff).2 hs
  rw [LSeries_eq_mul_integral _ zero_le_one hs hsum hO]
  have e1 : ∀ t : ℝ, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℝ) : ℂ) := by
    intro t; simp
  simp_rw [e1]
  have hI1 : IntegrableOn (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    integrableOn_saw_integrand hs0
  have hI2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  have e2 : ∀ t ∈ Ioi (1:ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      saw t * (t : ℂ) ^ (-(s + 1)) + (t : ℂ) ^ (-s) := by
    intro t ht
    have ht' : (0:ℝ) < t := lt_trans one_pos ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
    rw [saw, sub_mul, show (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) by
      rw [show -s = 1 + -(s + 1) by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_add hI1 hI2,
    integral_Ioi_cpow_of_lt (by simp; linarith) one_pos, Complex.ofReal_one, Complex.one_cpow]
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  rw [Izeta]
  field_simp
  ring

theorem zetaF_eq {s : ℂ} (hs : 0 < s.re) : zetaF s = s + s * (s - 1) * Izeta s := by
  set U := {s : ℂ | 0 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ zetaF U := fun z _ => differentiable_zetaF.analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => s + s * (s - 1) * Izeta s) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    exact (differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
      (hasDerivAt_Izeta hz).differentiableAt)).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ U := by show (0:ℝ) < (2:ℂ).re; norm_num
  have hev : zetaF =ᶠ[nhds (2 : ℂ)] fun s => s + s * (s - 1) * Izeta s := by
    have hopen : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1:ℝ) < (2:ℂ).re; norm_num)
    filter_upwards [hopen] with s hs1
    have hne : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hne
    rw [zetaF_of_ne hne, riemannZeta_eq_Izeta hs1]
    field_simp
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hev hs

theorem norm_zetaF_le {s : ℂ} (hs : 0 < s.re) : ‖zetaF s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
  rw [zetaF_eq hs]
  have hb : ‖Izeta s‖ ≤ 1 / s.re := by
    have hi := (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul (1 : ℝ)
    refine (norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_))).trans (le_of_eq ?_)
    · have ht' : (0:ℝ) < t := lt_trans one_pos ht
      rw [norm_mul, norm_cpow_neg ht']
      exact mul_le_mul_of_nonneg_right (norm_saw_le ht'.le) (Real.rpow_nonneg ht'.le _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
        show -(s.re + 1) + 1 = -s.re by ring]
      have : s.re ≠ 0 := hs.ne'
      field_simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ ‖s‖ * ‖s - 1‖)
  rw [mul_one_div] at this
  linarith

theorem Gamma_le_40320 {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 9) : Real.Gamma x ≤ 40320 := by
  have h34 : Real.Gamma (3 / 4) ≤ 24 := Gamma_le_24 (by norm_num) (by norm_num)
  have h9 : Real.Gamma 9 = 40320 := by
    rw [show (9:ℝ) = ((8:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 4) (y := 9) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h9] at h
  exact h.trans (max_le (by linarith) le_rfl)

theorem norm_sin_le_mul (z : ℂ) : ‖Complex.sin z‖ ≤ 1.18 * ‖z‖ * Real.exp |z.im| := by
  have he : 1 ≤ Real.exp |z.im| := Real.one_le_exp (abs_nonneg _)
  by_cases h : ‖z‖ ≤ 1
  · have hb := Complex.sin_bound h
    have h1 : ‖Complex.sin z‖ ≤ ‖z - z ^ 3 / 6‖ + ‖z‖ ^ 5 / 100 := by
      have := norm_sub_norm_le (Complex.sin z) (z - z ^ 3 / 6); linarith
    have h2 : ‖z - z ^ 3 / 6‖ ≤ ‖z‖ + ‖z‖ ^ 3 / 6 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_pow]; norm_num
    have hz0 := norm_nonneg z
    have h3 : ‖z‖ ^ 3 ≤ ‖z‖ := by nlinarith [pow_le_one₀ hz0 h (n := 2)]
    have h5 : ‖z‖ ^ 5 ≤ ‖z‖ := by nlinarith [pow_le_one₀ hz0 h (n := 4)]
    nlinarith
  · push Not at h
    refine (norm_sin_le_exp z).trans ?_
    nlinarith [Real.exp_pos |z.im|]

theorem zetaF_left_eq {w : ℂ} (hw0 : w ≠ 0) (hre : w.re ≤ 1 / 4) :
    zetaF w = (w - 1) * (2 * (2 * π) ^ (-(1 - w)) * Complex.Gamma (1 - w) *
      Complex.sin (π * w / 2) * (zetaF (1 - w) / (-w))) := by
  have hw1 : w ≠ 1 := by intro h; rw [h] at hre; simp at hre; linarith
  have h1w : 1 - w ≠ 1 := by intro h; apply hw0; linear_combination -h
  have hFE := riemannZeta_one_sub (s := 1 - w) (fun n h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) h1w
  rw [show 1 - (1 - w) = w by ring] at hFE
  rw [zetaF_of_ne hw1, hFE, zetaF_of_ne h1w]
  have hcos : Complex.cos (π * (1 - w) / 2) = Complex.sin (π * w / 2) := by
    rw [show (π : ℂ) * (1 - w) / 2 = π / 2 - π * w / 2 by ring, Complex.cos_pi_div_two_sub]
  rw [hcos]
  field_simp
  ring

theorem norm_zetaF_left {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 1 / 4) :
    ‖zetaF w‖ ≤ 1.18 * π * 40320 * ‖w - 1‖ * Real.exp (π * |w.im| / 2) *
      (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
  have hpi := Real.pi_gt_three
  have hR0 : 0 < 1 - w.re := by linarith
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : zetaF 0 = 1 / 2 := by
      rw [zetaF_of_ne (by norm_num), riemannZeta_zero]; norm_num
    rw [h0]
    simp only [zero_sub, norm_neg, norm_one, Complex.zero_im, abs_zero, mul_zero, zero_div,
      Real.exp_zero, mul_one, sub_zero, norm_zero, Complex.zero_re, div_one, add_zero]
    norm_num
    nlinarith
  rw [zetaF_left_eq hw0 h2]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ 1 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    simp; linarith
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ 40320 := by
    have hre1 : (1 - w).re = 1 - w.re := by simp
    refine (norm_Gamma_le_Gamma_re (by rw [hre1]; linarith)).trans ?_
    rw [hre1]; exact Gamma_le_40320 (by linarith) (by linarith)
  have hsin : ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := by
    refine (norm_sin_le_mul _).trans (le_of_eq ?_)
    have hn : ‖(π : ℂ) * w / 2‖ = π / 2 * ‖w‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num; ring
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [hn, him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖zetaF (1 - w)‖ ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by
    have hre1 : (1 - w).re = 1 - w.re := by simp
    have := norm_zetaF_le (s := 1 - w) (by rw [hre1]; linarith)
    rwa [hre1, show (1 - w - 1) = -w by ring, norm_neg] at this
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
  have hZ0 : 0 ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by positivity
  have hE := Real.exp_pos (π * |w.im| / 2)
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.sin (π * w / 2)‖ * (‖zetaF (1 - w)‖ / ‖w‖))
      = ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
          (‖Complex.sin (π * w / 2)‖ / ‖w‖) * ‖zetaF (1 - w)‖) := by ring
    _ ≤ ‖w - 1‖ * (2 * 1 * 40320 * (1.18 * (π / 2) * Real.exp (π * |w.im| / 2)) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))) := by
        gcongr
        rw [div_le_iff₀ hwn]
        calc ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := hsin
          _ = _ := by ring
    _ = _ := by ring

end TernaryGoldbach.Explicit
end

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch12x13 : RangeOK 264869249030 265909436422 :=
  checked dataBatch12x13 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch12x14 : RangeOK 265909436422 266949623814 :=
  checked dataBatch12x14 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch12x15 : RangeOK 266949623814 267989811206 :=
  checked dataBatch12x15 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch12x16 : RangeOK 267989811206 269029998598 :=
  checked dataBatch12x16 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch12x17 : RangeOK 269029998598 270070185990 :=
  checked dataBatch12x17 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch12x18 : RangeOK 270070185990 271012855814 :=
  checked dataBatch12x18 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw
