import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.GaussianWindowOffDiag
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HeathBrown1979

open Real MeasureTheory

noncomputable section

def mainPoly (a3 a2 a1 a0 t : ℝ) : ℝ :=
  t * ((1 / (2 * Real.pi ^ 2)) * (Real.log t) ^ 4 +
    a3 * (Real.log t) ^ 3 + a2 * (Real.log t) ^ 2 +
    a1 * Real.log t + a0)

private lemma hasDerivAt_mainPoly (a3 a2 a1 a0 t : ℝ) (ht : 0 < t) :
    HasDerivAt (mainPoly a3 a2 a1 a0)
      ((1 / (2 * Real.pi ^ 2)) * (Real.log t) ^ 4 +
        (a3 + 4 * (1 / (2 * Real.pi ^ 2))) * (Real.log t) ^ 3 +
        (a2 + 3 * a3) * (Real.log t) ^ 2 +
        (a1 + 2 * a2) * Real.log t +
        (a0 + a1)) t := by
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hlog2 : HasDerivAt (fun x => (Real.log x) ^ 2) (2 * (Real.log t) ^ 1 * t⁻¹) t :=
    hlog.pow 2
  have hlog3 : HasDerivAt (fun x => (Real.log x) ^ 3) (3 * (Real.log t) ^ 2 * t⁻¹) t :=
    hlog.pow 3
  have hlog4 : HasDerivAt (fun x => (Real.log x) ^ 4) (4 * (Real.log t) ^ 3 * t⁻¹) t :=
    hlog.pow 4
  have hinner : HasDerivAt
      (fun x => (1 / (2 * Real.pi ^ 2)) * (Real.log x) ^ 4 +
        a3 * (Real.log x) ^ 3 + a2 * (Real.log x) ^ 2 + a1 * Real.log x + a0)
      ((1 / (2 * Real.pi ^ 2)) * (4 * (Real.log t) ^ 3 * t⁻¹) +
        a3 * (3 * (Real.log t) ^ 2 * t⁻¹) + a2 * (2 * (Real.log t) ^ 1 * t⁻¹) +
        a1 * t⁻¹ + 0) t :=
    ((((hlog4.const_mul _).add (hlog3.const_mul _)).add (hlog2.const_mul _)).add
      (hlog.const_mul _)).add (hasDerivAt_const t a0)
  have hmul := (hasDerivAt_id t).mul hinner
  refine hmul.congr_deriv ?_
  dsimp only [id]
  field_simp [ht.ne']
  ring

private lemma integral_density_eq_sub_mainPoly (p3 p2 p1 p0 a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    let a4 : ℝ := 1 / (2 * Real.pi ^ 2)
    let a3 : ℝ := p3 - 4 * a4
    let a2 : ℝ := p2 - 3 * a3
    let a1 : ℝ := p1 - 2 * a2
    let a0 : ℝ := p0 - a1
    (∫ t in a..b,
      ((1 / (2 * Real.pi ^ 2)) * (Real.log t) ^ 4 +
        p3 * (Real.log t) ^ 3 + p2 * (Real.log t) ^ 2 +
        p1 * Real.log t + p0)) =
      mainPoly a3 a2 a1 a0 b - mainPoly a3 a2 a1 a0 a := by
  intro a4 a3 a2 a1 a0
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (mainPoly a3 a2 a1 a0)
        ((1 / (2 * Real.pi ^ 2)) * (Real.log t) ^ 4 +
          p3 * (Real.log t) ^ 3 + p2 * (Real.log t) ^ 2 +
          p1 * Real.log t + p0) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have h := hasDerivAt_mainPoly a3 a2 a1 a0 t ht0
    refine h.congr_deriv ?_
    dsimp only [a0, a1, a2, a3, a4]; ring
  have hcont : ContinuousOn (fun t : ℝ =>
      (1 / (2 * Real.pi ^ 2)) * (Real.log t) ^ 4 +
        p3 * (Real.log t) ^ 3 + p2 * (Real.log t) ^ 2 +
        p1 * Real.log t + p0) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hlogc : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono (fun t ht => ne_of_gt (lt_of_lt_of_le ha ht.1))
    exact (((((hlogc.pow 4).const_mul _).add ((hlogc.pow 3).const_mul _)).add
      ((hlogc.pow 2).const_mul _)).add (hlogc.const_mul _)).add continuousOn_const
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)

theorem main_heath_brown_1979 :
    ∃ a3 a2 a1 a0 : ℝ,
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ T : ℝ, 2 ≤ T →
            |MeasureTheory.integral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) T))
                (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) -
              T * ((1 / (2 * Real.pi ^ 2)) * (Real.log T) ^ 4 +
                a3 * (Real.log T) ^ 3 + a2 * (Real.log T) ^ 2 +
                a1 * Real.log T + a0)| ≤
              C * T ^ (((7 : ℝ) / 8) + ε) := by
  obtain ⟨p3, p2, p1, p0, hdyad⟩ := dyadic_fourth_moment_asymp
  let a4 : ℝ := 1 / (2 * Real.pi ^ 2)
  let a3 : ℝ := p3 - 4 * a4
  let a2 : ℝ := p2 - 3 * a3
  let a1 : ℝ := p1 - 2 * a2
  let a0 : ℝ := p0 - a1
  refine ⟨a3, a2, a1, a0, ?_⟩
  intro ε hε
  obtain ⟨C_d, hCd, hdyad_bd⟩ := hdyad ε hε
  let α : ℝ := (7 : ℝ) / 8 + ε
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hhalf_lt : (1 / 2 : ℝ) ^ α < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hα_pos
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) ^ α := by linarith
  let f : ℝ → ℝ := fun t => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4
  have hf_cont : Continuous f := continuous_norm_zeta_half_pow_four
  let F : ℝ → ℝ := fun T => (∫ t in (0 : ℝ)..T, f t) - mainPoly a3 a2 a1 a0 T
  have hF_cont : ContinuousOn F (Set.Icc (2 : ℝ) 4) := by
    have h1 : Continuous (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) :=
      intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0
    have hlogc : ContinuousOn Real.log (Set.Icc (2 : ℝ) 4) :=
      Real.continuousOn_log.mono (fun t ht => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1))
    have h2 : ContinuousOn (mainPoly a3 a2 a1 a0) (Set.Icc (2 : ℝ) 4) := by
      unfold mainPoly
      exact continuousOn_id.mul ((((((hlogc.pow 4).const_mul _).add
        ((hlogc.pow 3).const_mul _)).add ((hlogc.pow 2).const_mul _)).add
        (hlogc.const_mul _)).add continuousOn_const)
    exact h1.continuousOn.sub h2
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  let C_tot : ℝ := max (max (|M₀| + 1) 1) (C_d / (1 - (1 / 2 : ℝ) ^ α))
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hM0_le : ∀ T ∈ Set.Icc (2 : ℝ) 4, |F T| ≤ C_tot := by
    intro T hT
    have h1 := hM₀ T hT
    rw [Real.norm_eq_abs] at h1
    have h2 : M₀ ≤ |M₀| + 1 := by linarith [le_abs_self M₀]
    exact h1.trans (h2.trans (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hCd_le : C_d ≤ C_tot * (1 - (1 / 2 : ℝ) ^ α) := by
    have h1 : C_d / (1 - (1 / 2 : ℝ) ^ α) ≤ C_tot := le_max_right _ _
    exact (div_le_iff₀ hden_pos).mp h1
  have hind : ∀ n : ℕ, ∀ T : ℝ, 2 ≤ T → T ≤ (2 : ℝ) ^ (n + 1) → |F T| ≤ C_tot * T ^ α := by
    intro n
    induction n with
    | zero =>
      intro T hT2 hT_hi
      have hT4 : T ≤ 4 := by norm_num at hT_hi; linarith
      have hpow1 : 1 ≤ T ^ α := Real.one_le_rpow (by linarith) hα_pos.le
      have h1 := hM0_le T ⟨hT2, hT4⟩
      have h2 := mul_le_mul_of_nonneg_left hpow1 hCtot_pos.le
      linarith
    | succ n ih =>
      intro T hT2 hT_hi
      by_cases hT4 : T ≤ 4
      · have hpow1 : 1 ≤ T ^ α := Real.one_le_rpow (by linarith) hα_pos.le
        have h1 := hM0_le T ⟨hT2, hT4⟩
        have h2 := mul_le_mul_of_nonneg_left hpow1 hCtot_pos.le
        linarith
      · have hT_ge4 : 4 ≤ T := le_of_not_ge hT4
        have hhalf2 : 2 ≤ T / 2 := by linarith
        have hhalf_hi : T / 2 ≤ (2 : ℝ) ^ (n + 1) := by
          rw [pow_succ] at hT_hi; linarith
        have hIH := ih (T / 2) hhalf2 hhalf_hi
        have hdy := hdyad_bd T hT_ge4
        have hmain := integral_density_eq_sub_mainPoly p3 p2 p1 p0 (T / 2) T (by linarith) (by linarith)
        dsimp only at hmain
        rw [hmain] at hdy
        have hadj : (∫ t in (0 : ℝ)..T, f t) = (∫ t in (0 : ℝ)..(T / 2), f t) + ∫ t in (T / 2)..T, f t :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable 0 (T / 2)) (hf_cont.intervalIntegrable (T / 2) T)).symm
        have hF_split : F T = F (T / 2) + ((∫ t in (T / 2)..T, f t) - (mainPoly a3 a2 a1 a0 T - mainPoly a3 a2 a1 a0 (T / 2))) := by
          dsimp only [F]; rw [hadj]; ring
        have htri := abs_add_le (F (T / 2)) ((∫ t in (T / 2)..T, f t) - (mainPoly a3 a2 a1 a0 T - mainPoly a3 a2 a1 a0 (T / 2)))
        rw [← hF_split] at htri
        have hpow_half : (T / 2) ^ α = (1 / 2 : ℝ) ^ α * T ^ α := by
          rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num) (by linarith), ← one_div]
        rw [hpow_half] at hIH
        have hTα_nn : 0 ≤ T ^ α := Real.rpow_nonneg (by linarith) α
        have hcomb : C_tot * ((1 / 2 : ℝ) ^ α * T ^ α) + C_d * T ^ α ≤ C_tot * T ^ α := by
          have h1 := mul_le_mul_of_nonneg_right hCd_le hTα_nn
          linarith
        exact htri.trans ((add_le_add hIH hdy).trans hcomb)
  refine ⟨C_tot, hCtot_pos, ?_⟩
  intro T hT2
  have hT_pos : 0 ≤ T := by linarith
  have hInt_eq : MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) T)) f =
      ∫ t in (0 : ℝ)..T, f t := by
    rw [intervalIntegral.integral_of_le hT_pos, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hInt_eq]
  change |F T| ≤ C_tot * T ^ α
  let n : ℕ := ⌈T⌉₊
  have hTn : T ≤ (2 : ℝ) ^ (n + 1) := by
    have h1 : T ≤ (n : ℝ) := Nat.le_ceil T
    have h2 : n < 2 ^ (n + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
    have h3 : (n : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast h2.le
    linarith
  exact hind n T hT2 hTn

end

end HeathBrown1979
