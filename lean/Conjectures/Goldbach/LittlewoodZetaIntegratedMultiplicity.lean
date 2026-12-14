import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaIntegratedArgument

-- The explicit counting formula and integrated argument estimate are due to
-- the AnalyticNumberTheory development by lixiang90, via the Goldbach library.

open AnalyticNumberTheory.RiemannZeta in
private theorem littlewood_zero_finset (T : ℝ) :
    ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0) ∧
      ∀ t : ℝ, t ≤ T →
        (∑ ρ ∈ Z.filter (fun ρ => ρ.im ≤ t), analyticOrderNatAt riemannZeta ρ)
          = zeroCountUpTo t := by
  classical
  let F (u : ℝ) : Finset ℂ :=
    (criticalStripZeros_strip_finite 0 u).toFinset.filter (fun ρ : ℂ => 0 < ρ.im)
  have hmem (u : ℝ) (ρ : ℂ) :
      ρ ∈ F u ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ u ∧ riemannZeta ρ = 0 := by
    dsimp only [F]
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨⟨hz, hr0, hr1⟩, _, him⟩, hpos⟩
      exact ⟨hr0, hr1, hpos, him, hz⟩
    · rintro ⟨hr0, hr1, hpos, him, hz⟩
      exact ⟨⟨⟨hz, hr0, hr1⟩, hpos.le, him⟩, hpos⟩
  refine ⟨F T, hmem T, ?_⟩
  intro t ht
  have heq : (F T).filter (fun ρ => ρ.im ≤ t) = F t := by
    ext ρ
    rw [Finset.mem_filter, hmem, hmem]
    constructor
    · rintro ⟨⟨hr0, hr1, hpos, _, hz⟩, him⟩
      exact ⟨hr0, hr1, hpos, him, hz⟩
    · rintro ⟨hr0, hr1, hpos, him, hz⟩
      exact ⟨⟨hr0, hr1, hpos, him.trans ht, hz⟩, him⟩
  rw [heq]
  exact (zeroCountUpTo_eq_sum t).symm

open MeasureTheory

private theorem littlewood_integral_from_argument (F S : ℝ → ℝ)
    (hF : ∀ T : ℝ, 2 ≤ T → IntervalIntegrable F volume 2 T)
    (hS : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable S volume a b)
    (hrem : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → |F t - S t| ≤ C / t)
    (hprim : ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 8 ≤ T →
      |∫ t in (0 : ℝ)..T, S t| ≤ C * Real.log T) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → |∫ t in (2 : ℝ)..T, F t| ≤ C * Real.log T := by
  obtain ⟨A, hA, hR⟩ := hrem
  obtain ⟨B, hB, hP⟩ := hprim
  let D := |∫ t in (0 : ℝ)..2, S t| + |(∫ t in (2 : ℝ)..8, |S t|)|
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A + B + D / Real.log 2, by positivity, ?_⟩
  intro T hT
  have hlog : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hTpos : 0 < T := by linarith
  have hpad : D ≤ D / Real.log 2 * Real.log T := by
    calc D = D / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hlog₂.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg hD hlog₂.le)
  have hsmall : |∫ t in (2 : ℝ)..T, S t| ≤ B * Real.log T + D := by
    by_cases h8 : 8 ≤ T
    · have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hS (a := 0) (b := 2) (by norm_num) (by norm_num)) (hS (by norm_num) hT)
      have heq : (∫ t in (2 : ℝ)..T, S t) =
          (∫ t in (0 : ℝ)..T, S t) - ∫ t in (0 : ℝ)..2, S t := by linarith
      rw [heq]
      apply (abs_sub _ _).trans
      dsimp [D]
      linarith only [hP h8, abs_nonneg (∫ t in (2 : ℝ)..8, |S t|)]
    · have hsub := intervalIntegral.integral_mono_interval (f := fun t => |S t|)
          (le_refl (2 : ℝ)) hT (le_of_not_ge h8)
          (Filter.Eventually.of_forall fun t => abs_nonneg (S t))
          ((hS (a := 2) (b := 8) (by norm_num) (by norm_num)).abs)
      exact (intervalIntegral.abs_integral_le_integral_abs hT).trans (hsub.trans (by
        dsimp [D]; linarith [le_abs_self (∫ t in (2 : ℝ)..8, |S t|),
          abs_nonneg (∫ t in (0 : ℝ)..2, S t), mul_nonneg hB.le (hlog₂.le.trans hlog)]))
  have hmajor : IntervalIntegrable (fun t : ℝ => A * t⁻¹) volume 2 T := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul (continuousOn_id.inv₀ ?_)
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1).ne'
  have hbound := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t => F t - S t) hT
      (Filter.Eventually.of_forall fun t ht => by
        simpa only [Real.norm_eq_abs, div_eq_mul_inv] using hR t ht.1.le) hmajor
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) hTpos,
    Real.log_div hTpos.ne' (by norm_num), Real.norm_eq_abs] at hbound
  rw [intervalIntegral.integral_sub (hF T hT) (hS (by norm_num) hT)] at hbound
  have htriangle : |∫ t in (2 : ℝ)..T, F t| ≤
      |(∫ t in (2 : ℝ)..T, F t) - ∫ t in (2 : ℝ)..T, S t| + |∫ t in (2 : ℝ)..T, S t| := by
    simpa only [sub_add_cancel] using abs_add_le
      ((∫ t in (2 : ℝ)..T, F t) - ∫ t in (2 : ℝ)..T, S t) (∫ t in (2 : ℝ)..T, S t)
  nlinarith only [htriangle, hsmall, hbound, hpad, mul_nonneg hA.le hlog₂.le]

open AnalyticNumberTheory.RiemannZeta in
theorem Conjectures.Goldbach.LittlewoodZetaIntegratedMultiplicity : (by
  classical
  exact
    ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 2≤T → ∃ Z : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ Z ↔ 0<ρ.re ∧ ρ.re<1 ∧ 0<ρ.im ∧ ρ.im≤T ∧ riemannZeta ρ=0) ∧
        |∫ t in (2 : ℝ)..T,
          (((∑ ρ ∈ Z.filter (fun ρ => ρ.im≤t), analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) -
            ((t/(2*Real.pi))*Real.log (t/(2*Real.pi*Real.exp 1)) + (7 : ℝ)/8))| ≤ C*Real.log T) := by
  classical
  let mainTerm (t : ℝ) := t / (2 * Real.pi) *
    Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8
  let F (t : ℝ) := (zeroCountUpTo t : ℝ) - mainTerm t
  have hF (T : ℝ) (hT : 2 ≤ T) : IntervalIntegrable F volume 2 T := by
    have hn : Monotone (fun t => (zeroCountUpTo t : ℝ)) := by
      intro a b hab
      change (zeroCountUpTo a : ℝ) ≤ (zeroCountUpTo b : ℝ)
      exact_mod_cast zeroCountUpTo_mono hab
    apply hn.intervalIntegrable.sub
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have ht' : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1
    dsimp only [mainTerm]
    fun_prop (disch := positivity)
  obtain ⟨A, hA, hPoint⟩ := riemannVonMangoldt_explicit
  have hRem : ∀ t : ℝ, 2 ≤ t → |F t - argumentS t| ≤ A / t := by
    intro t ht
    simpa only [F, mainTerm, sub_sub] using hPoint t ht
  obtain ⟨C, hC, hBound⟩ := littlewood_integral_from_argument F argumentS hF
    intervalIntegrable_argumentS ⟨A, hA, hRem⟩ integratedArgument_abs_le_log
  refine ⟨C, hC, fun T hT => ?_⟩
  obtain ⟨Z, hZ, hCount⟩ := littlewood_zero_finset T
  refine ⟨Z, hZ, ?_⟩
  convert hBound T hT using 2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hT] at ht
  exact congrArg (fun n : ℕ => (n : ℝ) - mainTerm t) (hCount t ht.2)
