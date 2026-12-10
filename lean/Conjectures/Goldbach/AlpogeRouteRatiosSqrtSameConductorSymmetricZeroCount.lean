import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSameConductorSymmetricZeroCount.GaussianKernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSameConductorSymmetricZeroCount.FourierLift
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSameConductorSymmetricZeroCount.DigammaAndExplicit
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSameConductorSymmetricZeroCount.PrimeSumBound

open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators Interval

namespace AlpogeSameConductorSymZeroCountAux

noncomputable section

private lemma log_three_le : Real.log 3 ≤ 11 / 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hs := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
  norm_num at hs
  linarith

private lemma log_two_pi_ge : (173 / 100 : ℝ) ≤ Real.log (2 * Real.pi) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h1 : (2 : ℝ) ^ 5 ≤ (2 * Real.pi) ^ 2 := by nlinarith
  have hlog : Real.log ((2 : ℝ) ^ 5) ≤ Real.log ((2 * Real.pi) ^ 2) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [log_two_lower]

private lemma prime_side_abs_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {A B T : ℝ} (hA : 0 ≤ A) (hB : |B| ≤ 7 / 50) :
    |∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
        phiTest A B T (Real.log (n : ℝ))| ≤ ∑' n : ℕ, primeTerm n := by
  have hpt : ∀ n : ℕ,
      ‖(ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
        phiTest A B T (Real.log (n : ℝ))‖ ≤ primeTerm n := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hn : n < 2
    · interval_cases n
      · simp [primeTerm]
      · simp [primeTerm, ArithmeticFunction.vonMangoldt_apply_one]
    · have hge2 : 2 ≤ n := not_lt.mp hn
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hge2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      have hvm : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) :=
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
      have hχ_re : |(χ n).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
      have hphi := abs_phiTest_le hA B T hlog_pos
      have hphi' : |phiTest A B T (Real.log (n : ℝ))| ≤
          (2 / Real.log (n : ℝ) + 2 * (7 / 50)) * Real.exp (-bG * (Real.log (n : ℝ)) ^ 2) := by
        refine hphi.trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      unfold primeTerm
      simp only [hn, ↓reduceIte]
      rw [abs_of_nonneg hvm]
      calc (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * |(χ n).re| *
            |phiTest A B T (Real.log (n : ℝ))|
          ≤ (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * 1 *
            ((2 / Real.log (n : ℝ) + 2 * (7 / 50)) * Real.exp (-bG * (Real.log (n : ℝ)) ^ 2)) := by
            have h1 : (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * |(χ n).re| ≤
                (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hχ_re hvm
            exact mul_le_mul h1 hphi' (abs_nonneg _) (by positivity)
        _ = (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
            (2 / Real.log (n : ℝ) + 2 * (7 / 50)) * Real.exp (-bG * (Real.log (n : ℝ)) ^ 2) := by ring
  have hs_p := primeTerm_summable_and_bound.1
  have hs_n : Summable (fun n : ℕ =>
      ‖(ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
        phiTest A B T (Real.log (n : ℝ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs_p
  have hle := (norm_tsum_le_tsum_norm hs_n).trans (hs_n.tsum_le_tsum hpt hs_p)
  simpa [Real.norm_eq_abs] using hle

private lemma one_sided_discrepancy_bound
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2)
    {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ ψ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) :
    let point := fun (u y : ℝ) => ((1 / 2 + u : ℝ) : ℂ) + (y : ℂ) * Complex.I
    let M := fun (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let count := fun (χ : DirichletCharacter ℂ q) =>
      ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ T
        then (M χ γ : ℝ) else 0
    count χ - count ψ ≤ (149 / 250 : ℝ) * Real.log ((q : ℝ) * T) + 10895 / 1250 := by
  classical
  intro point M count
  have hTd_plus : 0 ≤ T + dG := by unfold dG; linarith
  have hTd_minus : 0 ≤ T - dG := by unfold dG; linarith
  have hcount_eq : ∀ (η : DirichletCharacter ℂ q),
      count η = ∑' γ : ℝ, (M η γ : ℝ) * (if |γ| ≤ T then (1 : ℝ) else 0) := fun η => by
    refine tsum_congr fun γ => ?_
    by_cases h0 : η.completedLFunction (point 0 γ) = 0
    · by_cases hγ : |γ| ≤ T <;> simp [h0, hγ]
    · have hord : analyticOrderAt η.completedLFunction (point 0 γ) = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr h0)
      simp [M, h0, hord]
  -- Explicit formulas for χ with gPlus and ψ with gMinus (plus summability of ψ with gPlus)
  have hχ_exp := explicit_formula_gTest hGRH hq hχ hTd_plus cG T
  have hψ_exp := explicit_formula_gTest hGRH hq hψ hTd_minus (-cG) T
  have hψ_plus_sum := (explicit_formula_gTest hGRH hq hψ hTd_plus cG T).1
  have hcount_le_plus : count χ ≤ ∑' γ : ℝ, (M χ γ : ℝ) * gPlus T γ := by
    rw [hcount_eq χ]
    have hg_nn : ∀ γ : ℝ, 0 ≤ gPlus T γ := fun γ =>
      le_trans (by split_ifs <;> norm_num) (ind_le_gPlus hT γ)
    have hsum_plus : Summable (fun γ : ℝ => (M χ γ : ℝ) * gPlus T γ) := by
      refine hχ_exp.1.congr fun γ => ?_
      have hnn := hg_nn γ
      unfold gPlus at hnn ⊢
      rw [abs_of_nonneg hnn]
    have hsum_ind : Summable (fun γ : ℝ => (M χ γ : ℝ) * (if |γ| ≤ T then (1 : ℝ) else 0)) :=
      Summable.of_nonneg_of_le (fun γ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num))
        (fun γ => mul_le_mul_of_nonneg_left (ind_le_gPlus hT γ) (Nat.cast_nonneg _)) hsum_plus
    exact hsum_ind.tsum_le_tsum
      (fun γ => mul_le_mul_of_nonneg_left (ind_le_gPlus hT γ) (Nat.cast_nonneg _)) hsum_plus
  have hminus_le_count : ∑' γ : ℝ, (M ψ γ : ℝ) * gMinus T γ ≤ count ψ := by
    rw [hcount_eq ψ]
    have hg_nn : ∀ γ : ℝ, 0 ≤ gPlus T γ := fun γ =>
      le_trans (by split_ifs <;> norm_num) (ind_le_gPlus hT γ)
    have hsum_plus : Summable (fun γ : ℝ => (M ψ γ : ℝ) * gPlus T γ) := by
      refine hψ_plus_sum.congr fun γ => ?_
      have hnn := hg_nn γ
      unfold gPlus at hnn ⊢
      rw [abs_of_nonneg hnn]
    have hsum_ind : Summable (fun γ : ℝ => (M ψ γ : ℝ) * (if |γ| ≤ T then (1 : ℝ) else 0)) :=
      Summable.of_nonneg_of_le (fun γ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num))
        (fun γ => mul_le_mul_of_nonneg_left (ind_le_gPlus hT γ) (Nat.cast_nonneg _)) hsum_plus
    have hsum_minus : Summable (fun γ : ℝ => (M ψ γ : ℝ) * gMinus T γ) := by
      refine Summable.of_norm ?_
      refine hψ_exp.1.congr fun γ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (M ψ γ))]
      rfl
    exact hsum_minus.tsum_le_tsum
      (fun γ => mul_le_mul_of_nonneg_left (gMinus_le_ind hT γ) (Nat.cast_nonneg _)) hsum_ind
  -- Substitute explicit formulas
  have hdiff_le : count χ - count ψ ≤
      (∑' γ : ℝ, (M χ γ : ℝ) * gPlus T γ) - (∑' γ : ℝ, (M ψ γ : ℝ) * gMinus T γ) := by linarith
  have heq_χ : (∑' γ : ℝ, (M χ γ : ℝ) * gPlus T γ) =
      -(1 / Real.pi) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
          phiTest (T + dG) cG T (Real.log (n : ℝ))) +
      (Real.log ((q : ℝ) / Real.pi) / (2 * Real.pi)) * (2 * (T + dG) + 2 * cG) +
      (1 / (2 * Real.pi)) * ∫ t : ℝ, gPlus T t *
        (Complex.digamma ((((1 / 2 + (if χ (-1 : ZMod q) = 1 then (0 : ℝ) else 1) : ℝ) : ℂ) +
          (t : ℂ) * I) / 2)).re := hχ_exp.2
  have heq_ψ : (∑' γ : ℝ, (M ψ γ : ℝ) * gMinus T γ) =
      -(1 / Real.pi) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (ψ n).re *
          phiTest (T - dG) (-cG) T (Real.log (n : ℝ))) +
      (Real.log ((q : ℝ) / Real.pi) / (2 * Real.pi)) * (2 * (T - dG) + 2 * (-cG)) +
      (1 / (2 * Real.pi)) * ∫ t : ℝ, gMinus T t *
        (Complex.digamma ((((1 / 2 + (if ψ (-1 : ZMod q) = 1 then (0 : ℝ) else 1) : ℝ) : ℂ) +
          (t : ℂ) * I) / 2)).re := hψ_exp.2
  -- 1. Prime contribution bound: ≤ 62/10
  have hcG_abs : |cG| ≤ 7 / 50 := by
    rw [abs_of_pos cG_pos]; exact cG_le_seven_div_fifty
  have hcG_neg_abs : |-cG| ≤ 7 / 50 := by
    rw [abs_neg]; exact hcG_abs
  have hP1 := prime_side_abs_bound χ (T := T) hTd_plus hcG_abs
  have hP2 := prime_side_abs_bound ψ (T := T) hTd_minus hcG_neg_abs
  have hprime_bd :
      -(1 / Real.pi) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
          phiTest (T + dG) cG T (Real.log (n : ℝ))) -
      (-(1 / Real.pi) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (ψ n).re *
          phiTest (T - dG) (-cG) T (Real.log (n : ℝ)))) ≤ 62 / 10 := by
    have h1 := (abs_le.mp hP1).1
    have h2 := (abs_le.mp hP2).2
    have hpi_pos : 0 < 1 / Real.pi := by positivity
    have hcomb :
        -(1 / Real.pi) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
            phiTest (T + dG) cG T (Real.log (n : ℝ))) -
        (-(1 / Real.pi) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (ψ n).re *
            phiTest (T - dG) (-cG) T (Real.log (n : ℝ)))) ≤
        (2 / Real.pi) * ∑' n : ℕ, primeTerm n := by
      have ha : -(1 / Real.pi) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
            phiTest (T + dG) cG T (Real.log (n : ℝ))) ≤ (1 / Real.pi) * ∑' n : ℕ, primeTerm n := by nlinarith
      have hb : (1 / Real.pi) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (ψ n).re *
            phiTest (T - dG) (-cG) T (Real.log (n : ℝ))) ≤ (1 / Real.pi) * ∑' n : ℕ, primeTerm n := by nlinarith
      linarith [show (2 / Real.pi) * ∑' n : ℕ, primeTerm n =
        (1 / Real.pi) * (∑' n : ℕ, primeTerm n) + (1 / Real.pi) * (∑' n : ℕ, primeTerm n) by ring]
    exact hcomb.trans primeTerm_summable_and_bound.2
  -- 2. Conductor contribution identity
  have hcond_eq :
      (Real.log ((q : ℝ) / Real.pi) / (2 * Real.pi)) * (2 * (T + dG) + 2 * cG) -
      (Real.log ((q : ℝ) / Real.pi) / (2 * Real.pi)) * (2 * (T - dG) + 2 * (-cG)) =
      (2 * (dG + cG) / Real.pi) * (Real.log (q : ℝ) - Real.log Real.pi) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    rw [Real.log_div hq_pos.ne' Real.pi_pos.ne']
    ring
  -- 3. Digamma contribution bound
  set aχ : ℝ := if χ (-1 : ZMod q) = 1 then 0 else 1
  set aψ : ℝ := if ψ (-1 : ZMod q) = 1 then 0 else 1
  let fχ : ℝ → ℝ := fun t => (Complex.digamma ((((1 / 2 + aχ : ℝ) : ℂ) + (t : ℂ) * I) / 2)).re
  let fψ : ℝ → ℝ := fun t => (Complex.digamma ((((1 / 2 + aψ : ℝ) : ℂ) + (t : ℂ) * I) / 2)).re
  have haχ_pos : (0 : ℝ) < 1 / 2 + aχ := by dsimp [aχ]; split_ifs <;> norm_num
  have haψ_pos : (0 : ℝ) < 1 / 2 + aψ := by dsimp [aψ]; split_ifs <;> norm_num
  have hint_pχ : Integrable (fun t : ℝ => gPlus T t * fχ t) :=
    integrable_gTest_mul_digamma (T + dG) cG T haχ_pos
  have hint_mχ : Integrable (fun t : ℝ => gMinus T t * fχ t) :=
    integrable_gTest_mul_digamma (T - dG) (-cG) T haχ_pos
  have hint_mψ : Integrable (fun t : ℝ => gMinus T t * fψ t) :=
    integrable_gTest_mul_digamma (T - dG) (-cG) T haψ_pos
  have hdig_split :
      (∫ t : ℝ, gPlus T t * fχ t) - (∫ t : ℝ, gMinus T t * fψ t) =
      (∫ t : ℝ, (gPlus T t - gMinus T t) * fχ t) +
      (∫ t : ℝ, gMinus T t * (fχ t - fψ t)) := by
    have h1 : (∫ t : ℝ, (gPlus T t - gMinus T t) * fχ t) =
        (∫ t : ℝ, gPlus T t * fχ t) - (∫ t : ℝ, gMinus T t * fχ t) := by
      rw [← MeasureTheory.integral_sub hint_pχ hint_mχ]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => by ring)
    have h2 : (∫ t : ℝ, gMinus T t * (fχ t - fψ t)) =
        (∫ t : ℝ, gMinus T t * fχ t) - (∫ t : ℝ, gMinus T t * fψ t) := by
      rw [← MeasureTheory.integral_sub hint_mχ hint_mψ]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => by ring)
    linarith
  -- 3a. Parity-difference piece: ≤ 1/2 after dividing by 2π
  have hpar_bd : (1 / (2 * Real.pi)) * (∫ t : ℝ, gMinus T t * (fχ t - fψ t)) ≤ 1 / 2 := by
    have hint_diff : Integrable (fun t : ℝ => gMinus T t * (fχ t - fψ t)) :=
      (hint_mχ.sub hint_mψ).congr (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
    have hpt_par : ∀ t : ℝ, gMinus T t * (fχ t - fψ t) ≤ Real.pi / Real.cosh (Real.pi * t) := fun t => by
      have habs_diff : |fχ t - fψ t| ≤ Real.pi / Real.cosh (Real.pi * t) := by
        have harg0 : ((((1 / 2 + 0 : ℝ) : ℂ) + (t : ℂ) * I) / 2) =
            (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
          apply Complex.ext
          · simp; ring
          · simp
        have harg1 : ((((1 / 2 + 1 : ℝ) : ℂ) + (t : ℂ) * I) / 2) =
            (3 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
          apply Complex.ext
          · simp; ring
          · simp
        have hpos_c : 0 ≤ Real.pi / Real.cosh (Real.pi * t) :=
          div_nonneg Real.pi_pos.le (Real.cosh_pos _).le
        dsimp only [fχ, fψ, aχ, aψ]
        split_ifs
        · simp [hpos_c]
        · rw [harg0, harg1, ← neg_sub, abs_neg, re_digamma_three_quarters_sub_one_quarter t,
            abs_of_nonneg hpos_c]
        · rw [harg1, harg0, re_digamma_three_quarters_sub_one_quarter t, abs_of_nonneg hpos_c]
        · simp [hpos_c]
      calc gMinus T t * (fχ t - fψ t)
          ≤ |gMinus T t * (fχ t - fψ t)| := le_abs_self _
        _ = |gMinus T t| * |fχ t - fψ t| := abs_mul _ _
        _ ≤ 1 * (Real.pi / Real.cosh (Real.pi * t)) :=
            mul_le_mul (abs_gMinus_le_one hT t) habs_diff (abs_nonneg _) zero_le_one
        _ = Real.pi / Real.cosh (Real.pi * t) := one_mul _
    have hmono := MeasureTheory.integral_mono hint_diff integrable_pi_div_cosh_pi hpt_par
    rw [integral_pi_div_cosh_pi] at hmono
    calc (1 / (2 * Real.pi)) * (∫ t : ℝ, gMinus T t * (fχ t - fψ t))
        ≤ (1 / (2 * Real.pi)) * Real.pi := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]
  -- 3b. Same-character digamma piece with gPlus - gMinus ≥ 0
  have hdig_same_bd :
      (1 / (2 * Real.pi)) * (∫ t : ℝ, (gPlus T t - gMinus T t) * fχ t) ≤
      (2 * (dG + cG) / Real.pi) * (Real.log T + (3 / 2 + Real.log 3 - Real.log 2)) +
      (1 / (6 * Real.pi)) * (9 / 8 + (3 + 4 * cG) * (3 / (4 * Real.sqrt Real.pi))) := by
    have hfx_le : ∀ t : ℝ, fχ t ≤
        (Real.log T + (3 / 2 + Real.log 3 - Real.log 2)) + (1 / 3) * |(|t| - T)| := fun t => by
      have hdig_up : fχ t ≤ Real.log ((|t| + 2) / 2) + 3 / 2 := by
        dsimp only [fχ, aχ]
        split_ifs
        · have harg0 : ((((1 / 2 + 0 : ℝ) : ℂ) + (t : ℂ) * I) / 2) =
              (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
            apply Complex.ext
            · simp; ring
            · simp
          rw [harg0]
          exact re_digamma_one_quarter_le t
        · have harg1 : ((((1 / 2 + 1 : ℝ) : ℂ) + (t : ℂ) * I) / 2) =
              (3 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
            apply Complex.ext
            · simp; ring
            · simp
          rw [harg1]
          exact re_digamma_three_quarters_le t
      have hT_pos : 0 < T := by linarith
      have hlog_sp : Real.log ((|t| + 2) / 2) = Real.log T - Real.log 2 + Real.log ((|t| + 2) / T) := by
        rw [Real.log_div (by positivity) (by norm_num),
          Real.log_div (by positivity) hT_pos.ne']
        ring
      have hfrac : (|t| + 2) / T ≤ 3 + |(|t| - T)| := by
        rw [div_le_iff₀ hT_pos]
        have h1 : |t| - T ≤ |(|t| - T)| := le_abs_self _
        have h2 : |(|t| - T)| ≤ |(|t| - T)| * T := le_mul_of_one_le_right (abs_nonneg _) hT
        nlinarith
      have hlog_3u : Real.log (3 + |(|t| - T)|) ≤ Real.log 3 + (1 / 3) * |(|t| - T)| := by
        have hrew : 3 + |(|t| - T)| = 3 * (1 + |(|t| - T)| / 3) := by ring
        rw [hrew, Real.log_mul (by norm_num) (by positivity)]
        have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |(|t| - T)| / 3)
        linarith
      have hlog_mono : Real.log ((|t| + 2) / T) ≤ Real.log (3 + |(|t| - T)|) :=
        Real.log_le_log (by positivity) hfrac
      linarith
    have hint_lhs : Integrable (fun t : ℝ => (gPlus T t - gMinus T t) * fχ t) :=
      (hint_pχ.sub hint_mχ).congr (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
    have hint_diff_g : Integrable (fun t : ℝ => gPlus T t - gMinus T t) :=
      (integrable_gTest (T + dG) cG T).sub (integrable_gTest (T - dG) (-cG) T)
    have hint_dist_g : Integrable (fun t : ℝ => (gPlus T t - gMinus T t) * |(|t| - T)|) := by
      have h1 : Integrable (fun t : ℝ => |gPlus T t| * (1 + |t|)) := integrable_gTest_mul_abs (T + dG) cG T
      have h2 : Integrable (fun t : ℝ => |gMinus T t| * (1 + |t|)) := integrable_gTest_mul_abs (T - dG) (-cG) T
      have hdom : Integrable (fun t : ℝ => (1 + T) * (|gPlus T t| * (1 + |t|) + |gMinus T t| * (1 + |t|))) :=
        (h1.add h2).const_mul (1 + T)
      refine hdom.mono'
        (((continuous_gTest (T + dG) cG T).sub (continuous_gTest (T - dG) (-cG) T)).mul
          ((continuous_abs.sub continuous_const).abs)).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (gPlus_sub_gMinus_nonneg hT t) (abs_nonneg _))]
      have htri : |(|t| - T)| ≤ (1 + T) * (1 + |t|) := by
        have hle := abs_sub |t| T
        rw [abs_abs, abs_of_pos (by linarith : 0 < T)] at hle
        nlinarith [abs_nonneg t]
      have hgm : gPlus T t - gMinus T t ≤ |gPlus T t| + |gMinus T t| := by
        linarith [le_abs_self (gPlus T t), neg_le_abs (gMinus T t)]
      calc (gPlus T t - gMinus T t) * |(|t| - T)|
          ≤ (|gPlus T t| + |gMinus T t|) * ((1 + T) * (1 + |t|)) :=
            mul_le_mul hgm htri (abs_nonneg _) (by positivity)
        _ = (1 + T) * (|gPlus T t| * (1 + |t|) + |gMinus T t| * (1 + |t|)) := by ring
    set K0 : ℝ := Real.log T + (3 / 2 + Real.log 3 - Real.log 2)
    have hint_rhs : Integrable (fun t : ℝ =>
        K0 * (gPlus T t - gMinus T t) + (1 / 3) * ((gPlus T t - gMinus T t) * |(|t| - T)|)) :=
      (hint_diff_g.const_mul K0).add (hint_dist_g.const_mul (1 / 3))
    have hmono := MeasureTheory.integral_mono hint_lhs hint_rhs fun t => by
      have hnn := gPlus_sub_gMinus_nonneg hT t
      have hup := hfx_le t
      have := mul_le_mul_of_nonneg_left hup hnn
      linarith [show (gPlus T t - gMinus T t) * (K0 + (1 / 3) * |(|t| - T)|) =
        K0 * (gPlus T t - gMinus T t) + (1 / 3) * ((gPlus T t - gMinus T t) * |(|t| - T)|) by ring]
    rw [MeasureTheory.integral_add (hint_diff_g.const_mul K0) (hint_dist_g.const_mul (1 / 3)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_gPlus_sub_gMinus hT] at hmono
    have hdist_le := integral_gPlus_sub_gMinus_mul_dist hT
    have h4dG : (3 : ℝ) + 4 * cG = 4 * (dG + cG) := by unfold dG; ring
    have hcomb : ∫ t : ℝ, (gPlus T t - gMinus T t) * fχ t ≤
        K0 * (4 * (dG + cG)) +
        (1 / 3) * (9 / 8 + (3 + 4 * cG) * (3 / (4 * Real.sqrt Real.pi))) := by
      rw [← h4dG]
      linarith only [hmono, hdist_le]
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (2 * Real.pi))
    refine hmul.trans_eq ?_
    ring
  -- 4. Combine all terms and close numerically!
  have hlog_qT : Real.log (q : ℝ) + Real.log T = Real.log ((q : ℝ) * T) :=
    (Real.log_mul (by exact_mod_cast (by omega : q ≠ 0) : ((q : ℝ) ≠ 0)) (by linarith only [hT])).symm
  have hlog_2pi : Real.log Real.pi + Real.log 2 = Real.log (2 * Real.pi) := by
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne']; ring
  have hsum_all : count χ - count ψ ≤
      (2 * (dG + cG) / Real.pi) * Real.log ((q : ℝ) * T) +
      (62 / 10 + 1 / 2 +
        (2 * (dG + cG) / Real.pi) * (3 / 2 + Real.log 3 - Real.log (2 * Real.pi)) +
        (1 / (6 * Real.pi)) * (9 / 8 + (3 + 4 * cG) * (3 / (4 * Real.sqrt Real.pi)))) := by
    have hrew : (2 * (dG + cG) / Real.pi) * (Real.log (q : ℝ) - Real.log Real.pi) +
        (2 * (dG + cG) / Real.pi) * (Real.log T + (3 / 2 + Real.log 3 - Real.log 2)) =
        (2 * (dG + cG) / Real.pi) * Real.log ((q : ℝ) * T) +
        (2 * (dG + cG) / Real.pi) * (3 / 2 + Real.log 3 - Real.log (2 * Real.pi)) := by
      rw [← hlog_qT, ← hlog_2pi]; ring
    have hdig_mul : (1 / (2 * Real.pi)) * (∫ t : ℝ, gPlus T t * fχ t) -
        (1 / (2 * Real.pi)) * (∫ t : ℝ, gMinus T t * fψ t) =
        (1 / (2 * Real.pi)) * (∫ t : ℝ, (gPlus T t - gMinus T t) * fχ t) +
        (1 / (2 * Real.pi)) * (∫ t : ℝ, gMinus T t * (fχ t - fψ t)) := by
      linear_combination (1 / (2 * Real.pi)) * hdig_split
    have heq_χ' : (∑' γ : ℝ, (M χ γ : ℝ) * gPlus T γ) =
        -(1 / Real.pi) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
            phiTest (T + dG) cG T (Real.log (n : ℝ))) +
        (Real.log ((q : ℝ) / Real.pi) / (2 * Real.pi)) * (2 * (T + dG) + 2 * cG) +
        (1 / (2 * Real.pi)) * ∫ t : ℝ, gPlus T t * fχ t := heq_χ
    have heq_ψ' : (∑' γ : ℝ, (M ψ γ : ℝ) * gMinus T γ) =
        -(1 / Real.pi) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (ψ n).re *
            phiTest (T - dG) (-cG) T (Real.log (n : ℝ))) +
        (Real.log ((q : ℝ) / Real.pi) / (2 * Real.pi)) * (2 * (T - dG) + 2 * (-cG)) +
        (1 / (2 * Real.pi)) * ∫ t : ℝ, gMinus T t * fψ t := heq_ψ
    linarith only [hdiff_le, heq_χ', heq_ψ', hprime_bd, hcond_eq, hdig_mul, hpar_bd, hdig_same_bd, hrew]
  -- Numerical bounds on slope and constant
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hcG_ub : cG ≤ 7 / 50 := cG_le_seven_div_fifty
  have hcG_nn : 0 ≤ cG := cG_pos.le
  have hslope_le : 2 * (dG + cG) / Real.pi ≤ 149 / 250 := by
    have hnum : 2 * (dG + cG) ≤ 2 * (3 / 4 + 7 / 50) := by unfold dG; linarith only [hcG_ub]
    calc 2 * (dG + cG) / Real.pi
        ≤ (2 * (3 / 4 + 7 / 50)) / 3.1415 :=
          div_le_div₀ (by norm_num) hnum (by norm_num) hpi_gt.le
      _ ≤ 149 / 250 := by norm_num
  have hslope_nn : 0 ≤ 2 * (dG + cG) / Real.pi := by unfold dG; positivity
  have hlog_qT_nn : 0 ≤ Real.log ((q : ℝ) * T) := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact Real.log_nonneg (by nlinarith only [hq3, hT])
  have hslope_term : (2 * (dG + cG) / Real.pi) * Real.log ((q : ℝ) * T) ≤
      (149 / 250 : ℝ) * Real.log ((q : ℝ) * T) :=
    mul_le_mul_of_nonneg_right hslope_le hlog_qT_nn
  have hconst_dig1 : (2 * (dG + cG) / Real.pi) * (3 / 2 + Real.log 3 - Real.log (2 * Real.pi)) ≤ 6 / 10 := by
    have hbr : 3 / 2 + Real.log 3 - Real.log (2 * Real.pi) ≤ 87 / 100 := by
      linarith only [log_three_le, log_two_pi_ge]
    nlinarith only [hslope_nn, hslope_le, hbr]
  have hconst_dig2 :
      (1 / (6 * Real.pi)) * (9 / 8 + (3 + 4 * cG) * (3 / (4 * Real.sqrt Real.pi))) ≤ 2 / 10 := by
    have hrt_ge : (17 / 10 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
      linarith only [hpi_gt]
    have hdiv_rt : 3 / (4 * Real.sqrt Real.pi) ≤ 3 / (4 * (17 / 10)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hrt_ge])
    have h34 : 3 + 4 * cG ≤ 3 + 4 * (7 / 50) := by linarith only [hcG_ub]
    have hprod_le : (3 + 4 * cG) * (3 / (4 * Real.sqrt Real.pi)) ≤ (3 + 4 * (7 / 50)) * (3 / (4 * (17 / 10))) :=
      mul_le_mul h34 hdiv_rt (by positivity) (by norm_num)
    have hbr : 9 / 8 + (3 + 4 * cG) * (3 / (4 * Real.sqrt Real.pi)) ≤ 27 / 10 := by
      linarith only [hprod_le]
    have hinv_pi : 1 / (6 * Real.pi) ≤ 1 / (6 * 3.1415) :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hpi_gt])
    have hbr_nn : 0 ≤ 9 / 8 + (3 + 4 * cG) * (3 / (4 * Real.sqrt Real.pi)) := by positivity
    calc (1 / (6 * Real.pi)) * (9 / 8 + (3 + 4 * cG) * (3 / (4 * Real.sqrt Real.pi)))
        ≤ (1 / (6 * 3.1415)) * (27 / 10) := mul_le_mul hinv_pi hbr hbr_nn (by norm_num)
      _ ≤ 2 / 10 := by norm_num
  linarith only [hsum_all, hslope_term, hconst_dig1, hconst_dig2]

end

end AlpogeSameConductorSymZeroCountAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtSameConductorSymmetricZeroCount : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let count := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) =>
      ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ T
        then (M q χ γ : ℝ) else 0
    GRH → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ (χ ψ : DirichletCharacter ℂ q), χ.IsPrimitive → ψ.IsPrimitive →
      ∀ T : ℝ, 1 ≤ T →
        abs (count q χ T-count q ψ T) ≤
          (149/250 : ℝ)*Real.log ((q : ℝ)*T)+10895/1250) := by
  classical
  intro GRH point G P M count hGRH q _ hq χ ψ hχ hψ T hT
  rw [abs_le]
  constructor
  · have h := AlpogeSameConductorSymZeroCountAux.one_sided_discrepancy_bound hGRH hq hψ hχ hT
    change count q ψ T - count q χ T ≤ (149 / 250 : ℝ) * Real.log ((q : ℝ) * T) + 10895 / 1250 at h
    linarith
  · exact AlpogeSameConductorSymZeroCountAux.one_sided_discrepancy_bound hGRH hq hχ hψ hT
