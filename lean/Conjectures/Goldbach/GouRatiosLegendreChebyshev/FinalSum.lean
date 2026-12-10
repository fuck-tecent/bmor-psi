import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalPieces
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalLow
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalHigh

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

theorem fs_explicit_continuous (hRH : RiemannHypothesis) {d x : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hx : 0 < x) : Continuous (explicitIntegrand d x) := by
  unfold explicitIntegrand
  have hZ := Zl_line_continuous hRH hd hd1
  have hlin : Continuous fun t : ℝ => (d : ℂ) + (t : ℂ) * I := by fun_prop
  have hpow : Continuous fun t : ℝ => (x : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1) := by
    apply Continuous.const_cpow (by fun_prop)
    left
    exact_mod_cast hx.ne'
  have hden : ∀ t : ℝ, ((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1) ≠ 0 := by
    intro t
    apply mul_ne_zero
    · intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    · intro h
      have := congrArg Complex.re h
      simp at this
      linarith
  exact (hZ.mul hpow).div (by fun_prop) hden

theorem fs_d1E_continuous (hRH : RiemannHypothesis) {d b Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hb : 0 < b) (hΘ : 0 < Θ) : Continuous (d1E d b Θ) := by
  unfold d1E
  exact (fs_explicit_continuous hRH hd hd1 (by linarith)).sub
    (fs_explicit_continuous hRH hd hd1 hb)

theorem fs_Theta_le {N ω : ℝ} (hN : 1 ≤ N) (hω : 0 < ω) : N ^ (1 - ω / 3) ≤ N := by
  have := Real.rpow_le_rpow_of_exponent_le hN (show 1 - ω / 3 ≤ 1 by linarith)
  rwa [Real.rpow_one] at this

theorem fs_N75 {N : ℝ} (hN : 16 ≤ N) : N ≤ N ^ (7 / 5 : ℝ) / 2 := by
  have hN0 : 0 < N := by linarith
  have h1 : N ^ (7 / 5 : ℝ) = N ^ (1 : ℝ) * N ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_add hN0]
    norm_num
  have h2 : (2 : ℝ) ≤ N ^ (2 / 5 : ℝ) := by
    have h3 : (16 : ℝ) ^ (2 / 5 : ℝ) ≤ N ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hN (by norm_num)
    have h4 : (2 : ℝ) ≤ (16 : ℝ) ^ (2 / 5 : ℝ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show (1 : ℝ) ≤ 4 * (2 / 5) by norm_num)
      rwa [Real.rpow_one] at this
    linarith
  rw [h1, Real.rpow_one]
  nlinarith

/-- A low block (height at most `N`). -/
theorem fs_low_piece (hRH : RiemannHypothesis) {e ω CB H₀ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hω : 0 < ω) (hω2 : ω ≤ 1 / 2) (hCB : 0 ≤ CB)
    (hB : BlockHyp (1 / 2 + e / 100) ω CB H₀ (e / 4))
    {N H a₁ b₁ : ℝ} (hN : 16 ≤ N) (hH₀ : H₀ ≤ H) (hH1 : 1 ≤ H) (hHN : H ≤ N)
    (ha : N ^ 2 / 2 ≤ a₁) (hab : a₁ ≤ b₁) (hba : b₁ - a₁ ≤ 4 * N)
    (hb : b₁ + N ^ (1 - ω / 3) ≤ 2 * N ^ 2) :
    ‖∫ t in H..(2 * H), d2E (1 / 2 + e / 100) a₁ b₁ (N ^ (1 - ω / 3)) t‖ ≤
      N ^ (1 - ω / 3) * (2 * Real.sqrt (10 * CB)) * N ^ (1 - ω / 3 + e / 4) := by
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hd : (1 / 2 : ℝ) < 1 / 2 + e / 100 := by linarith
  have hd1 : (1 / 2 + e / 100 : ℝ) < 1 := by linarith
  set Θ : ℝ := N ^ (1 - ω / 3) with hΘdef
  have hΘ0 : 0 < Θ := Real.rpow_pos_of_pos hN0 _
  have hΘN : Θ ≤ N := fs_Theta_le hN1 hω
  have ha0 : 0 < a₁ := lt_of_lt_of_le (by positivity) ha
  have hH0 : 0 < H := by linarith
  have hx43 : H ^ (4 / 3 : ℝ) ≤ a₁ :=
    (fs_H43 hH0 hN1 (hHN.trans (fs_N75 hN))).trans ha
  have hHω : H ^ ω ≤ N := by
    have h1 : H ^ ω ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  have hHω0 : 0 < H ^ ω := Real.rpow_pos_of_pos hH0 _
  have hw : (b₁ + Θ - a₁) / a₁ ≤ 100 / H ^ ω := by
    rw [div_le_div_iff₀ ha0 hHω0]
    have h1 : (b₁ + Θ - a₁) * H ^ ω ≤ (5 * N) * N :=
      mul_le_mul (by linarith) hHω hHω0.le (by positivity)
    nlinarith
  have hQ := fs_window hRH hd hd1 hB (H := H) (H₁ := H) (H₂ := 2 * H) (x := a₁) (y := b₁ + Θ)
    hH0 hH₀ le_rfl (by linarith) le_rfl ha0 (by linarith) hx43 hw
  have hlow := low_block hRH hd hd1 ha0 hab hΘ0 (show H ≤ 2 * H by linarith) hQ
  refine hlow.trans ?_
  exact fa_low hN1 he0 he1 hω hω2 hCB hH1 hHN hΘ0.le ha (by linarith) (by linarith)
    (by linarith) hb

/-- One endpoint of a high block. -/
theorem fs_high_end (hRH : RiemannHypothesis) {e ω CB H₀ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hω : 0 < ω) (hω2 : ω ≤ 1 / 2) (hCB : 0 ≤ CB)
    (hB : BlockHyp (1 / 2 + e / 100) ω CB H₀ (e / 4))
    {N H b : ℝ} (hN : 16 ≤ N) (hH₀ : H₀ ≤ H) (hNH : N ≤ H) (hHT : H ≤ N ^ (7 / 5 : ℝ) / 2)
    (hbl : N ^ 2 / 2 ≤ b) (hb : b + N ^ (1 - ω / 3) ≤ 2 * N ^ 2) :
    ‖∫ t in H..(2 * H), d1E (1 / 2 + e / 100) b (N ^ (1 - ω / 3)) t‖ ≤
      N ^ (1 - ω / 3) * (4 * Real.sqrt (2 * CB)) * N ^ (1 - ω / 3 + e / 4) := by
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hd : (1 / 2 : ℝ) < 1 / 2 + e / 100 := by linarith
  have hd1 : (1 / 2 + e / 100 : ℝ) < 1 := by linarith
  set Θ : ℝ := N ^ (1 - ω / 3) with hΘdef
  have hΘ0 : 0 < Θ := Real.rpow_pos_of_pos hN0 _
  have hΘN : Θ ≤ N := fs_Theta_le hN1 hω
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hbl
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hx43 : H ^ (4 / 3 : ℝ) ≤ b := (fs_H43 hH0 hN1 hHT).trans hbl
  have hHω : H ^ ω ≤ N := by
    have h1 : H ^ ω ≤ H ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 hω2
    have h2 : H ^ (1 / 2 : ℝ) ≤ (N ^ (7 / 5 : ℝ)) ^ (1 / 2 : ℝ) := by
      apply Real.rpow_le_rpow hH0.le _ (by norm_num)
      have : 0 ≤ N ^ (7 / 5 : ℝ) := Real.rpow_nonneg hN0.le _
      linarith
    have h3 : (N ^ (7 / 5 : ℝ)) ^ (1 / 2 : ℝ) = N ^ (7 / 10 : ℝ) := by
      rw [← Real.rpow_mul hN0.le]
      norm_num
    have h4 : N ^ (7 / 10 : ℝ) ≤ N := by
      have := Real.rpow_le_rpow_of_exponent_le hN1 (show (7 / 10 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    linarith
  have hHω0 : 0 < H ^ ω := Real.rpow_pos_of_pos hH0 _
  have hw : (b + Θ - b) / b ≤ 100 / H ^ ω := by
    rw [div_le_div_iff₀ hb0 hHω0]
    have h1 : (b + Θ - b) * H ^ ω ≤ N * N := by
      rw [show b + Θ - b = Θ by ring]
      exact mul_le_mul hΘN hHω hHω0.le hN0.le
    nlinarith
  have hQ : ∀ t ∈ Set.Icc H (2 * H),
      ∫ v in (Real.log b)..(Real.log (b + Θ)), ‖Bfun (1 / 2 + e / 100) H t v‖ ^ 2 ≤
        CB * H ^ (1 - ω + e / 4) := by
    intro t ht
    exact fs_window hRH hd hd1 hB (H := H) (H₁ := H) (H₂ := t) (x := b) (y := b + Θ)
      hH0 hH₀ le_rfl ht.1 ht.2 hb0 (by linarith) hx43 hw
  have hhigh := high_block hRH hd hd1 hb0 hΘ0 hH1 (show H ≤ 2 * H by linarith) hQ
  refine hhigh.trans ?_
  exact fa_high hN1 he0 he1 hω hω2 hCB hNH (by linarith) hb

/-- A high block (height above `N`). -/
theorem fs_high_piece (hRH : RiemannHypothesis) {e ω CB H₀ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hω : 0 < ω) (hω2 : ω ≤ 1 / 2) (hCB : 0 ≤ CB)
    (hB : BlockHyp (1 / 2 + e / 100) ω CB H₀ (e / 4))
    {N H a₁ b₁ : ℝ} (hN : 16 ≤ N) (hH₀ : H₀ ≤ H) (hNH : N ≤ H) (hHT : H ≤ N ^ (7 / 5 : ℝ) / 2)
    (ha : N ^ 2 / 2 ≤ a₁) (hab : a₁ ≤ b₁) (hb : b₁ + N ^ (1 - ω / 3) ≤ 2 * N ^ 2) :
    ‖∫ t in H..(2 * H), d2E (1 / 2 + e / 100) a₁ b₁ (N ^ (1 - ω / 3)) t‖ ≤
      N ^ (1 - ω / 3) * (8 * Real.sqrt (2 * CB)) * N ^ (1 - ω / 3 + e / 4) := by
  have hN0 : 0 < N := by linarith
  have hd : (1 / 2 : ℝ) < 1 / 2 + e / 100 := by linarith
  have hd1 : (1 / 2 + e / 100 : ℝ) < 1 := by linarith
  have hΘ0 : 0 < N ^ (1 - ω / 3) := Real.rpow_pos_of_pos hN0 _
  have ha0 : 0 < a₁ := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b₁ := lt_of_lt_of_le ha0 hab
  have h1 := fs_high_end hRH he0 he1 hω hω2 hCB hB hN hH₀ hNH hHT (ha.trans hab) hb
  have h2 := fs_high_end hRH he0 he1 hω hω2 hCB hB hN hH₀ hNH hHT ha (by linarith)
  have hc1 : IntervalIntegrable (d1E (1 / 2 + e / 100) b₁ (N ^ (1 - ω / 3))) volume H (2 * H) :=
    (fs_d1E_continuous hRH hd hd1 hb0 hΘ0).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (d1E (1 / 2 + e / 100) a₁ (N ^ (1 - ω / 3))) volume H (2 * H) :=
    (fs_d1E_continuous hRH hd hd1 ha0 hΘ0).intervalIntegrable _ _
  have hsplit : (∫ t in H..(2 * H), d2E (1 / 2 + e / 100) a₁ b₁ (N ^ (1 - ω / 3)) t) =
      (∫ t in H..(2 * H), d1E (1 / 2 + e / 100) b₁ (N ^ (1 - ω / 3)) t) -
      ∫ t in H..(2 * H), d1E (1 / 2 + e / 100) a₁ (N ^ (1 - ω / 3)) t := by
    rw [← intervalIntegral.integral_sub hc1 hc2]
    apply intervalIntegral.integral_congr
    intro t _
    exact d2E_eq_d1E _ _ _ _ _
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have : N ^ (1 - ω / 3) * (8 * Real.sqrt (2 * CB)) * N ^ (1 - ω / 3 + e / 4) =
      N ^ (1 - ω / 3) * (4 * Real.sqrt (2 * CB)) * N ^ (1 - ω / 3 + e / 4) +
      N ^ (1 - ω / 3) * (4 * Real.sqrt (2 * CB)) * N ^ (1 - ω / 3 + e / 4) := by ring
  rw [this]
  exact add_le_add h1 h2

/-- Any block between `H₀` and `N^(7/5)/2`. -/
theorem fs_block (hRH : RiemannHypothesis) {e ω CB H₀ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hω : 0 < ω) (hω2 : ω ≤ 1 / 2) (hCB : 0 ≤ CB)
    (hB : BlockHyp (1 / 2 + e / 100) ω CB H₀ (e / 4))
    {N H a₁ b₁ : ℝ} (hN : 16 ≤ N) (hH₀ : H₀ ≤ H) (hH1 : 1 ≤ H) (hHT : H ≤ N ^ (7 / 5 : ℝ) / 2)
    (ha : N ^ 2 / 2 ≤ a₁) (hab : a₁ ≤ b₁) (hba : b₁ - a₁ ≤ 4 * N)
    (hb : b₁ + N ^ (1 - ω / 3) ≤ 2 * N ^ 2) :
    ‖∫ t in H..(2 * H), d2E (1 / 2 + e / 100) a₁ b₁ (N ^ (1 - ω / 3)) t‖ ≤
      N ^ (1 - ω / 3) * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) *
        N ^ (1 - ω / 3 + e / 4) := by
  have hN0 : 0 < N := by linarith
  have hΘ0 : 0 < N ^ (1 - ω / 3) := Real.rpow_pos_of_pos hN0 _
  have hγ0 : 0 < N ^ (1 - ω / 3 + e / 4) := Real.rpow_pos_of_pos hN0 _
  have hs1 : 0 ≤ Real.sqrt (10 * CB) := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt (2 * CB) := Real.sqrt_nonneg _
  have hpos : 0 ≤ N ^ (1 - ω / 3) * N ^ (1 - ω / 3 + e / 4) := by positivity
  by_cases hcase : H ≤ N
  · refine (fs_low_piece hRH he0 he1 hω hω2 hCB hB hN hH₀ hH1 hcase ha hab hba hb).trans ?_
    have : N ^ (1 - ω / 3) * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) *
        N ^ (1 - ω / 3 + e / 4) =
        N ^ (1 - ω / 3) * (2 * Real.sqrt (10 * CB)) * N ^ (1 - ω / 3 + e / 4) +
        8 * Real.sqrt (2 * CB) * (N ^ (1 - ω / 3) * N ^ (1 - ω / 3 + e / 4)) := by ring
    rw [this]
    have h0 : 0 ≤ 8 * Real.sqrt (2 * CB) * (N ^ (1 - ω / 3) * N ^ (1 - ω / 3 + e / 4)) := by
      positivity
    linarith
  · rw [not_le] at hcase
    refine (fs_high_piece hRH he0 he1 hω hω2 hCB hB hN hH₀ hcase.le hHT ha hab hb).trans ?_
    have : N ^ (1 - ω / 3) * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) *
        N ^ (1 - ω / 3 + e / 4) =
        N ^ (1 - ω / 3) * (8 * Real.sqrt (2 * CB)) * N ^ (1 - ω / 3 + e / 4) +
        2 * Real.sqrt (10 * CB) * (N ^ (1 - ω / 3) * N ^ (1 - ω / 3 + e / 4)) := by ring
    rw [this]
    have h0 : 0 ≤ 2 * Real.sqrt (10 * CB) * (N ^ (1 - ω / 3) * N ^ (1 - ω / 3 + e / 4)) := by
      positivity
    linarith

end

end GouLegendre
