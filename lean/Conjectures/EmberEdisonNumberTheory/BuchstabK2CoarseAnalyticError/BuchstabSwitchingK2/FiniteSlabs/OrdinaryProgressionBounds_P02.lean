import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression_P02
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction

open BuchstabSwitchingK2.SmoothExplicitFormula

open scoped BigOperators

noncomputable section

theorem quad_zero_sum_avg_bound_odd
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {M : ℕ} [NeZero M] (hM_odd : Odd M)
    (S : DirichletCharacter ℂ M → Finset ℂ)
    (hS : ∀ χ : DirichletCharacter ℂ M, ∀ ρ ∈ S χ,
      ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0) :
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
          ‖(ρ + 1) * (ρ + 2)‖ ≤
      max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (M : ℝ) - 115 / 386 +
        (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2)) := by
  classical
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  by_cases hM1 : M = 1
  · subst hM1
    have huniv : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
      ext χ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim χ 1
    rw [huniv, Finset.sum_singleton, Nat.totient_one]
    have hL : primitiveLFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
      primitiveLFunction_one_eq_riemannZeta
    have hS1 : ∀ ρ ∈ S 1, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
      simpa [hL] using hS 1 ρ hρ
    have hb := quad_zero_sum_bound_zeta hRH (S 1) hS1
    rw [hL]
    refine le_trans (by simpa using hb) (le_max_of_le_left (by norm_num))
  · have hM3 : 3 ≤ M := by rcases hM_odd with ⟨m, hm⟩; lia
    have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by lia))
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)

    have hper_char : ∀ χ : DirichletCharacter ℂ M,
        ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
          ‖(ρ + 1) * (ρ + 2)‖ ≤
        (50 / 193 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi +
          (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
           else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) +
          (if χ = 1 then 2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) else 0) +
          2 * (deriv (primitiveLFunction χ) ((243 / 100 : ℝ) : ℂ) /
            primitiveLFunction χ ((243 / 100 : ℝ) : ℂ)).re) := by
      intro χ
      by_cases hχ1 : χ = 1
      · subst hχ1
        have hL : primitiveLFunction (1 : DirichletCharacter ℂ M) = riemannZeta :=
          primitiveLFunction_one_eq_riemannZeta
        have hS1 : ∀ ρ ∈ S 1, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
          simpa [hL] using hS 1 ρ hρ
        have hpois := hadamard_poisson_zeta_real hRH (σ := 243 / 100) (by norm_num) (S 1) hS1
        have h2 : (((243 / 100 : ℝ) : ℂ) / 2) = ((243 / 200 : ℝ) : ℂ) := by push_cast; ring
        rw [h2] at hpois
        rw [hL]
        have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ M))
        have h1 : ∑ ρ ∈ S 1, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
            (50 / 193 : ℝ) * (2 * (1 / (243 / 100) + 1 / (243 / 100 - 1)) - Real.log Real.pi +
              (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re +
              2 * (deriv riemannZeta ((243 / 100 : ℝ) : ℂ) / riemannZeta ((243 / 100 : ℝ) : ℂ)).re) := by
          calc _ = ∑ ρ ∈ S 1, (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / ‖(ρ + 1) * (ρ + 2)‖) := by
                refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ ∑ ρ ∈ S 1, (analyticOrderNatAt riemannZeta ρ : ℝ) *
                  ((50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2))) :=
                Finset.sum_le_sum fun ρ hρ =>
                  mul_le_mul_of_nonneg_left (quad_kernel_le_poisson_193 (hS1 ρ hρ).1) (Nat.cast_nonneg _)
            _ = (50 / 193 : ℝ) * ∑ ρ ∈ S 1, (analyticOrderNatAt riemannZeta ρ : ℝ) *
                  (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hpois (by norm_num)
        have hneg1 : (1 : DirichletCharacter ℂ M) (-1) = 1 := DirichletCharacter.even_one
        simp only [hneg1, ↓reduceIte]
        linarith
      · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
        have hψ_ne1 : χ.primitiveCharacter ≠ 1 := by
          intro h1
          have hc1 : χ.conductor = 1 := by
            have := congrArg DirichletCharacter.conductor h1
            rw [χ.primitiveCharacter_isPrimitive, DirichletCharacter.conductor_one] at this
            exact this
          exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1)
        have hLdef : primitiveLFunction χ = DirichletCharacter.LFunction χ.primitiveCharacter := rfl
        rw [hLdef]
        have hSχ : ∀ ρ ∈ S χ, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 :=
          hS χ
        have hpois := hadamard_poisson_primitive χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
          hψ_ne1 hPrimLine (σ := 243 / 100) (by norm_num) 0 (S χ) hSχ
        simp only [ofReal_zero, zero_mul, add_zero, zero_sub, neg_sq] at hpois
        have hLne : DirichletCharacter.LFunction χ.primitiveCharacter ((243 / 100 : ℝ) : ℂ) ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl hψ_ne1) (by simp; norm_num)
        rw [completedLFunction_logDeriv_eq_right' _ hψ_ne1 (by simp) hLne, add_re,
          logDeriv_gammaFactor_eq _ (by simp)] at hpois
        have hcond_le : Real.log (χ.conductor : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
            (by exact_mod_cast Nat.le_of_dvd (by lia) χ.conductor_dvd_level)
        have hpar : χ.primitiveCharacter (-1) = χ (-1) := by
          have h := χ.primitiveCharacter_apply_of_isCoprime (a := (-1 : ℤ)) isCoprime_one_left.neg_left
          simpa using h
        have hgam_eq : 2 * (if χ.primitiveCharacter (-1) = 1 then
              -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((243 / 100 : ℝ) : ℂ) / 2)
            else
              -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((243 / 100 : ℝ) : ℂ) + 1) / 2)).re =
            -Real.log Real.pi +
              (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
               else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) := by
          rw [hpar]
          split_ifs
          · have h2 : (((243 / 100 : ℝ) : ℂ) / 2) = ((243 / 200 : ℝ) : ℂ) := by push_cast; ring
            rw [h2, add_re, div_ofNat_re, neg_re, ofReal_re,
              show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]; ring
          · have h2 : ((((243 / 100 : ℝ) : ℂ) + 1) / 2) = ((343 / 200 : ℝ) : ℂ) := by push_cast; ring
            rw [h2, add_re, div_ofNat_re, neg_re, ofReal_re,
              show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]; ring
        have hsum_le : ∑ ρ ∈ S χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) /
              ‖(ρ + 1) * (ρ + 2)‖ ≤
            (50 / 193 : ℝ) * (Real.log (χ.conductor : ℝ) +
              2 * ((deriv (DirichletCharacter.LFunction χ.primitiveCharacter) ((243 / 100 : ℝ) : ℂ) /
                DirichletCharacter.LFunction χ.primitiveCharacter ((243 / 100 : ℝ) : ℂ)).re +
              (if χ.primitiveCharacter (-1) = 1 then
                -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((243 / 100 : ℝ) : ℂ) / 2)
              else
                -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((243 / 100 : ℝ) : ℂ) + 1) / 2)).re)) := by
          calc _ = ∑ ρ ∈ S χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) *
                (1 / ‖(ρ + 1) * (ρ + 2)‖) := by refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ ∑ ρ ∈ S χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) *
                  ((50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2))) :=
                Finset.sum_le_sum fun ρ hρ =>
                  mul_le_mul_of_nonneg_left (quad_kernel_le_poisson_193 (hSχ ρ hρ).1) (Nat.cast_nonneg _)
            _ = (50 / 193 : ℝ) * ∑ ρ ∈ S χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) *
                  (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hpois (by norm_num)
        simp only [hχ1, ↓reduceIte, add_zero]
        linarith

    have hcard_univ : ((Finset.univ : Finset (DirichletCharacter ℂ M)).card : ℝ) = (Nat.totient M : ℝ) := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hdig_sum : ∑ χ : DirichletCharacter ℂ M,
        (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
         else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) =
        ((Nat.totient M : ℝ) / 2) *
          ((Complex.digamma ((243 / 200 : ℝ) : ℂ)).re + (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : DirichletCharacter ℂ M => χ (-1) = 1)]
      have hE : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) = 1),
          (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
           else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) =
          ((Nat.totient M : ℝ) / 2) * (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re := by
        have hc : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) = 1),
            (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
             else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) =
            (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re := fun χ hχ =>
          ite_eq_left_iff.mpr fun h => absurd (Finset.mem_filter.mp hχ).2 h
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, (card_even_odd_characters hM3).1]
      have hO : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ M => ¬ χ (-1) = 1),
          (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
           else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) =
          ((Nat.totient M : ℝ) / 2) * (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re := by
        have hc : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ M => ¬ χ (-1) = 1),
            (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
             else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) =
            (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re := fun χ hχ =>
          ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_filter.mp hχ).2
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, (card_even_odd_characters hM3).2]
      rw [hE, hO]; ring
    have hpole_sum : ∑ χ : DirichletCharacter ℂ M,
        (if χ = 1 then 2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) else 0) =
        2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) := by simp
    have hL_sum := sum_re_logDeriv_primitive_le_zero (M := M) (σ := 243 / 100) (by norm_num)
    have htot := Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hper_char χ
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, hcard_univ, hdig_sum, hpole_sum, ← Finset.mul_sum] at htot
    have havg : (1 / (Nat.totient M : ℝ)) *
        ∑ χ : DirichletCharacter ℂ M,
          ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
            ‖(ρ + 1) * (ρ + 2)‖ ≤
        (50 / 193 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi +
          (1 / 2 : ℝ) * ((Complex.digamma ((243 / 200 : ℝ) : ℂ)).re + (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) +
          2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) / (Nat.totient M : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
      refine h1.trans ?_
      have hL0 : (1 / (Nat.totient M : ℝ)) * ((50 / 193 : ℝ) * (2 * ∑ χ : DirichletCharacter ℂ M,
          (deriv (primitiveLFunction χ) ((243 / 100 : ℝ) : ℂ) /
            primitiveLFunction χ ((243 / 100 : ℝ) : ℂ)).re)) ≤ 0 := by
        have : 0 ≤ (1 / (Nat.totient M : ℝ)) * ((50 / 193 : ℝ) * 2) := by positivity
        nlinarith
      have heq : (1 / (Nat.totient M : ℝ)) * ((50 / 193 : ℝ) *
          ((Nat.totient M : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi) +
           (Nat.totient M : ℝ) / 2 * ((Complex.digamma ((243 / 200 : ℝ) : ℂ)).re +
             (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) +
           2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)))) =
          (50 / 193 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi +
            (1 / 2 : ℝ) * ((Complex.digamma ((243 / 200 : ℝ) : ℂ)).re +
              (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) +
            2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) / (Nat.totient M : ℝ)) := by
        field_simp [hphi_pos.ne']
      linarith
    have hexp_ge : 1 / (Nat.totient M : ℝ) ≤ Real.exp (-Real.log (M : ℝ) / 2) := by
      have hsq := sqrt_le_totient_of_odd hM_odd
      have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
      have hexp_eq : Real.exp (-Real.log (M : ℝ) / 2) = 1 / Real.sqrt (M : ℝ) := by
        rw [show -Real.log (M : ℝ) / 2 = -(Real.log (M : ℝ) / 2) by ring, Real.exp_neg,
          Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM_pos, one_div]
        congr 2; ring
      rw [hexp_eq]
      exact one_div_le_one_div_of_le hsqrt_pos hsq
    have hcoeff_pole : (50 / 193 : ℝ) * (2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1))) ≤ 3 / 5 := by norm_num
    have hterm_pole : (50 / 193 : ℝ) * (2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) / (Nat.totient M : ℝ)) ≤
        (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2) := by
      calc _ = ((50 / 193 : ℝ) * (2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)))) * (1 / (Nat.totient M : ℝ)) := by ring
        _ ≤ (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2) :=
          mul_le_mul hcoeff_pole hexp_ge (by positivity) (by norm_num)
    have harch : (50 / 193 : ℝ) * (-Real.log Real.pi +
        (1 / 2 : ℝ) * ((Complex.digamma ((243 / 200 : ℝ) : ℂ)).re +
          (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re)) ≤ -115 / 386 := by
      linarith [log_pi_gt_11447, re_digamma_1215_le, re_digamma_1715_le]
    refine le_trans (havg.trans (by linarith)) (le_max_right _ _)

lemma lin_kernel_three_poisson_le {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    (1 : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      (43 / 200 : ℝ) * (2 * (53 / 50 - 1 / 2) / ((53 / 50 - 1 / 2) ^ 2 + ρ.im ^ 2)) +
      (41 / 200 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2)) +
      (47 / 400 : ℝ) * (2 * (2 - 1 / 2) / ((2 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
  set u : ℝ := ρ.im ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hnorm_sq : ‖ρ * (ρ + 1)‖ ^ 2 = (1 / 4 + u) * (9 / 4 + u) := by
    rw [Complex.sq_norm, map_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, hre, add_zero, u]; ring
  set d₁ : ℝ := (14 / 25 : ℝ) ^ 2 + u
  set d₂ : ℝ := (1 : ℝ) + u
  set d₃ : ℝ := (9 / 4 : ℝ) + u
  have hd1 : 0 < d₁ := by positivity
  have hd2 : 0 < d₂ := by positivity
  have hd3 : 0 < d₃ := by positivity
  have hrhs_eq :
      (43 / 200 : ℝ) * (2 * (53 / 50 - 1 / 2) / ((53 / 50 - 1 / 2) ^ 2 + u)) +
      (41 / 200 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + u)) +
      (47 / 400 : ℝ) * (2 * (2 - 1 / 2) / ((2 - 1 / 2) ^ 2 + u)) =
      ((43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
        (47 / 400 : ℝ) * 3 * d₁ * d₂) / (d₁ * d₂ * d₃) := by
    have h1 : (53 / 50 - 1 / 2 : ℝ) ^ 2 + u = d₁ := by dsimp [d₁]; ring
    have h2 : (3 / 2 - 1 / 2 : ℝ) ^ 2 + u = d₂ := by dsimp [d₂]; ring
    have h3 : (2 - 1 / 2 : ℝ) ^ 2 + u = d₃ := by dsimp [d₃]; ring
    rw [h1, h2, h3]; field_simp [hd1.ne', hd2.ne', hd3.ne']; ring
  rw [hrhs_eq]
  have hN_pos : 0 < (43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
      (47 / 400 : ℝ) * 3 * d₁ * d₂ := by positivity
  have hnorm_pos : 0 < ‖ρ * (ρ + 1)‖ := by
    have h : 0 < ‖ρ * (ρ + 1)‖ ^ 2 := by rw [hnorm_sq]; positivity
    exact (sq_pos_iff.mp h |> fun hne => lt_of_le_of_ne (norm_nonneg _) hne.symm)
  rw [div_le_div_iff₀ hnorm_pos (by positivity), one_mul]
  refine le_of_sq_le_sq ?_ (by positivity)
  have hrhs_sq :
      (((43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
        (47 / 400 : ℝ) * 3 * d₁ * d₂) * ‖ρ * (ρ + 1)‖) ^ 2 =
      ((43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
        (47 / 400 : ℝ) * 3 * d₁ * d₂) ^ 2 * ((1 / 4 + u) * (9 / 4 + u)) := by
    rw [mul_pow, hnorm_sq]
  rw [hrhs_sq]

  have hpoly : (d₁ * d₂ * d₃) ^ 2 + (1 / 500 : ℝ) * u ^ 4 * (u - 1) ^ 2 ≤
      ((43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
        (47 / 400 : ℝ) * 3 * d₁ * d₂) ^ 2 * ((1 / 4 + u) * (9 / 4 + u)) := by
    have hdiff_eq :
        ((43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
          (47 / 400 : ℝ) * 3 * d₁ * d₂) ^ 2 * ((1 / 4 + u) * (9 / 4 + u)) -
        ((d₁ * d₂ * d₃) ^ 2 + (1 / 500 : ℝ) * u ^ 4 * (u - 1) ^ 2) =
        (8894529 / 10000000000 : ℝ) +
        (90596331 / 2500000000 : ℝ) * u +
        (134669237 / 10000000000 : ℝ) * u ^ 2 +
        (586525653 / 5000000000 : ℝ) * u ^ 3 +
        (499485121 / 40000000000 : ℝ) * u ^ 4 +
        (1925577 / 1000000000 : ℝ) * u ^ 5 +
        (461089 / 100000000 : ℝ) * u ^ 6 := by
      dsimp [d₁, d₂, d₃]; ring
    have hnn : 0 ≤ (8894529 / 10000000000 : ℝ) +
        (90596331 / 2500000000 : ℝ) * u +
        (134669237 / 10000000000 : ℝ) * u ^ 2 +
        (586525653 / 5000000000 : ℝ) * u ^ 3 +
        (499485121 / 40000000000 : ℝ) * u ^ 4 +
        (1925577 / 1000000000 : ℝ) * u ^ 5 +
        (461089 / 100000000 : ℝ) * u ^ 6 := by positivity
    linarith
  have hsq_nn : 0 ≤ (1 / 500 : ℝ) * u ^ 4 * (u - 1) ^ 2 := by positivity
  linarith

theorem lin_zero_sum_bound_zeta (hRH : CitedPremises.RiemannZetaZerosOnLine)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤ 3 := by
  have hkern : ∀ ρ : ℂ, ρ.re = 1 / 2 →
      (1 : ℝ) / ‖ρ * (ρ + 1)‖ ≤ (2 / 3 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
    intro ρ hre
    have hsimp : (2 / 3 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2)) =
        (4 / 3 : ℝ) / (1 + ρ.im ^ 2) := by ring
    rw [hsimp]
    have hnorm_sq : ‖ρ * (ρ + 1)‖ ^ 2 = (1 / 4 + ρ.im ^ 2) * (9 / 4 + ρ.im ^ 2) := by
      rw [Complex.sq_norm, map_mul, Complex.normSq_apply, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, hre, add_zero]; ring
    have hnorm_pos : 0 < ‖ρ * (ρ + 1)‖ := by
      have : 0 < ‖ρ * (ρ + 1)‖ ^ 2 := by rw [hnorm_sq]; positivity
      exact lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp this).symm
    rw [div_le_div_iff₀ hnorm_pos (by positivity), one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hnorm_sq]; nlinarith [sq_nonneg ρ.im]
  have hpois := hadamard_poisson_zeta_real hRH (σ := 3 / 2) (by norm_num) S hS
  have hzeta_le0 : (deriv riemannZeta ((3 / 2 : ℝ) : ℂ) / riemannZeta ((3 / 2 : ℝ) : ℂ)).re ≤ 0 := by
    have h := sum_re_logDeriv_primitive_le_zero (M := 1) (σ := 3 / 2) (by norm_num)
    have huniv : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
      ext χ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim χ 1
    rw [huniv, Finset.sum_singleton, primitiveLFunction_one_eq_riemannZeta] at h
    exact h
  have hdig : (Complex.digamma (((3 / 2 : ℝ) : ℂ) / 2)).re ≤ -220 / 1000 := by
    have h1 : (((3 / 2 : ℝ) : ℂ) / 2) = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [h1]
    exact (re_digamma_ofReal_mono (by norm_num) (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4)).trans re_digamma_125_le
  have hsum : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      (2 / 3 : ℝ) * (2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1)) - Real.log Real.pi +
        (Complex.digamma (((3 / 2 : ℝ) : ℂ) / 2)).re +
        2 * (deriv riemannZeta ((3 / 2 : ℝ) : ℂ) / riemannZeta ((3 / 2 : ℝ) : ℂ)).re) := by
    calc _ = ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / ‖ρ * (ρ + 1)‖) := by
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            ((2 / 3 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2))) :=
          Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (hkern ρ (hS ρ hρ).1) (Nat.cast_nonneg _)
      _ = (2 / 3 : ℝ) * ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpois (by norm_num)
  linarith [log_pi_gt_11447]

private lemma avg_poisson_bound_odd
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {M : ℕ} [NeZero M] (hM3 : 3 ≤ M) {σ D : ℝ} (hσ : 1 < σ)
    (hdig : (Complex.digamma ((((σ + 1) / 2 : ℝ) : ℂ))).re ≤ D)
    (S : DirichletCharacter ℂ M → Finset ℂ)
    (hS : ∀ χ : DirichletCharacter ℂ M, ∀ ρ ∈ S χ,
      ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0) :
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
          (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ρ.im ^ 2)) ≤
      Real.log (M : ℝ) - Real.log Real.pi + D +
        2 * (1 / σ + 1 / (σ - 1)) / (Nat.totient M : ℝ) := by
  classical
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by lia))
  have hdig0 : (Complex.digamma (((σ / 2 : ℝ) : ℂ))).re ≤ D :=
    (re_digamma_ofReal_mono (by linarith) (by linarith : σ / 2 ≤ (σ + 1) / 2)).trans hdig
  have hper : ∀ χ : DirichletCharacter ℂ M,
      ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ρ.im ^ 2)) ≤
      Real.log (M : ℝ) - Real.log Real.pi + D +
        (if χ = 1 then 2 * (1 / σ + 1 / (σ - 1)) else 0) +
        2 * (deriv (primitiveLFunction χ) (σ : ℂ) /
          primitiveLFunction χ (σ : ℂ)).re := by
    intro χ
    by_cases hχ1 : χ = 1
    · subst hχ1
      have hL : primitiveLFunction (1 : DirichletCharacter ℂ M) = riemannZeta :=
        primitiveLFunction_one_eq_riemannZeta
      have hS1 : ∀ ρ ∈ S 1, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
        simpa [hL] using hS 1 ρ hρ
      have hp := hadamard_poisson_zeta_real hRH hσ (S 1) hS1
      rw [show ((σ : ℂ) / 2) = ((σ / 2 : ℝ) : ℂ) by push_cast; ring] at hp
      rw [hL]; simp only [↓reduceIte]
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ M))
      linarith
    · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      have hψ_ne1 : χ.primitiveCharacter ≠ 1 := by
        intro h1
        have hc1 : χ.conductor = 1 := by
          have := congrArg DirichletCharacter.conductor h1
          rw [χ.primitiveCharacter_isPrimitive, DirichletCharacter.conductor_one] at this
          exact this
        exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1)
      have hLdef : primitiveLFunction χ = DirichletCharacter.LFunction χ.primitiveCharacter := rfl
      rw [hLdef]
      have hSχ : ∀ ρ ∈ S χ, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 :=
        hS χ
      have hp := hadamard_poisson_primitive χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
        hψ_ne1 hPrimLine hσ 0 (S χ) hSχ
      simp only [ofReal_zero, zero_mul, add_zero, zero_sub, neg_sq] at hp
      have hLne : DirichletCharacter.LFunction χ.primitiveCharacter (σ : ℂ) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl hψ_ne1) (by simp; linarith)
      rw [completedLFunction_logDeriv_eq_right' _ hψ_ne1 (by simp; linarith) hLne, add_re,
        logDeriv_gammaFactor_eq _ (by simp; linarith)] at hp
      have hcond_le : Real.log (χ.conductor : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (by exact_mod_cast Nat.le_of_dvd (by lia) χ.conductor_dvd_level)
      have hgam_le : 2 * (if χ.primitiveCharacter (-1) = 1 then
            -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((σ : ℂ) / 2)
          else
            -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((σ : ℂ) + 1) / 2)).re ≤
          -Real.log Real.pi + D := by
        split_ifs
        · rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; ring, add_re, div_ofNat_re,
            neg_re, ofReal_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
          linarith
        · rw [show ((σ : ℂ) + 1) / 2 = (((σ + 1) / 2 : ℝ) : ℂ) by push_cast; ring, add_re, div_ofNat_re,
            neg_re, ofReal_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
          linarith
      simp only [hχ1, ↓reduceIte, add_zero]
      linarith
  have htot := Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hper χ
  have hcard_univ : ((Finset.univ : Finset (DirichletCharacter ℂ M)).card : ℝ) = (Nat.totient M : ℝ) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_univ,
    ← Finset.mul_sum] at htot
  have hpole_sum : ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then 2 * (1 / σ + 1 / (σ - 1)) else 0) =
      2 * (1 / σ + 1 / (σ - 1)) := by simp
  rw [hpole_sum] at htot
  have hL_sum := sum_re_logDeriv_primitive_le_zero (M := M) hσ
  have h1 := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
  have h2 : (1 / (Nat.totient M : ℝ)) *
      ((Nat.totient M : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi + D) +
       2 * (1 / σ + 1 / (σ - 1))) =
      Real.log (M : ℝ) - Real.log Real.pi + D + 2 * (1 / σ + 1 / (σ - 1)) / (Nat.totient M : ℝ) := by
    field_simp [hphi_pos.ne']
  have hL0 : (1 / (Nat.totient M : ℝ)) * (2 * ∑ χ : DirichletCharacter ℂ M,
      (deriv (primitiveLFunction χ) (σ : ℂ) / primitiveLFunction χ (σ : ℂ)).re) ≤ 0 := by
    have : 0 ≤ (1 / (Nat.totient M : ℝ)) * 2 := by positivity
    nlinarith
  linarith

theorem lin_zero_sum_avg_bound_odd
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {M : ℕ} [NeZero M] (hM_odd : Odd M)
    (S : DirichletCharacter ℂ M → Finset ℂ)
    (hS : ∀ χ : DirichletCharacter ℂ M, ∀ ρ ∈ S χ,
      ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0) :
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
          ‖ρ * (ρ + 1)‖ ≤
      max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (M : ℝ)) := by
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  by_cases hM1 : M = 1
  · subst hM1
    have huniv : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
      ext χ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim χ 1
    rw [huniv, Finset.sum_singleton, Nat.totient_one]
    have hL : primitiveLFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
      primitiveLFunction_one_eq_riemannZeta
    have hS1 : ∀ ρ ∈ S 1, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
      simpa [hL] using hS 1 ρ hρ
    rw [hL]
    exact le_trans (by simpa using lin_zero_sum_bound_zeta hRH (S 1) hS1) (le_max_of_le_left (by norm_num))
  · have hM3 : 3 ≤ M := by rcases hM_odd with ⟨m, hm⟩; lia
    have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by lia))
    have hP1 := avg_poisson_bound_odd hGRH hM3 (σ := 53 / 50) (D := -521 / 1000) (by norm_num)
      (by simpa [show ((53 / 50 + 1) / 2 : ℝ) = 103 / 100 by norm_num] using re_digamma_103_le) S hS
    have hP2 := avg_poisson_bound_odd hGRH hM3 (σ := 3 / 2) (D := -220 / 1000) (by norm_num)
      (by simpa [show ((3 / 2 + 1) / 2 : ℝ) = 5 / 4 by norm_num] using re_digamma_125_le) S hS
    have hP3 := avg_poisson_bound_odd hGRH hM3 (σ := 2) (D := 229 / 1000) (by norm_num)
      ((re_digamma_ofReal_mono (by norm_num) (by norm_num : ((2 + 1) / 2 : ℝ) ≤ 343 / 200)).trans re_digamma_1715_le) S hS
    have hcomb : (1 / (Nat.totient M : ℝ)) *
        ∑ χ : DirichletCharacter ℂ M,
          ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
            ‖ρ * (ρ + 1)‖ ≤
        (43 / 200 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi - 521 / 1000 +
          2 * (1 / (53 / 50 : ℝ) + 1 / (53 / 50 - 1)) / (Nat.totient M : ℝ)) +
        (41 / 200 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi - 220 / 1000 +
          2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1)) / (Nat.totient M : ℝ)) +
        (47 / 400 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi + 229 / 1000 +
          2 * (1 / (2 : ℝ) + 1 / (2 - 1)) / (Nat.totient M : ℝ)) := by
      have hle_sum : ∑ χ : DirichletCharacter ℂ M,
            ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
              ‖ρ * (ρ + 1)‖ ≤
          (43 / 200 : ℝ) * ∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
            (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
              (2 * (53 / 50 - 1 / 2) / ((53 / 50 - 1 / 2) ^ 2 + ρ.im ^ 2)) +
          (41 / 200 : ℝ) * ∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
            (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
              (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2)) +
          (47 / 400 : ℝ) * ∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
            (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
              (2 * (2 - 1 / 2) / ((2 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ρ hρ => ?_
        have hk := lin_kernel_three_poisson_le (hS χ ρ hρ).1
        have hm := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt (primitiveLFunction χ) ρ))
        linarith [show (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
          ‖ρ * (ρ + 1)‖ = (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
          (1 / ‖ρ * (ρ + 1)‖) by ring]
      have hmul := mul_le_mul_of_nonneg_left hle_sum (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
      linarith

    have hsimp : (1 / (Nat.totient M : ℝ)) *
        ∑ χ : DirichletCharacter ℂ M,
          ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
            ‖ρ * (ρ + 1)‖ ≤
        (43 / 80 : ℝ) * Real.log (M : ℝ) - 74 / 100 + (91 / 10 : ℝ) / (Nat.totient M : ℝ) := by
      have hpi := log_pi_gt_11447
      have hphi_inv_nn : 0 ≤ 1 / (Nat.totient M : ℝ) := by positivity
      have hcoeff_phi :
          (43 / 200 : ℝ) * (2 * (1 / (53 / 50 : ℝ) + 1 / (53 / 50 - 1))) +
          (41 / 200 : ℝ) * (2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1))) +
          (47 / 400 : ℝ) * (2 * (1 / (2 : ℝ) + 1 / (2 - 1))) ≤ 91 / 10 := by norm_num
      have hphi_bd :
          ((43 / 200 : ℝ) * (2 * (1 / (53 / 50 : ℝ) + 1 / (53 / 50 - 1))) +
           (41 / 200 : ℝ) * (2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1))) +
           (47 / 400 : ℝ) * (2 * (1 / (2 : ℝ) + 1 / (2 - 1)))) / (Nat.totient M : ℝ) ≤
          (91 / 10 : ℝ) / (Nat.totient M : ℝ) :=
        div_le_div_of_nonneg_right hcoeff_phi hphi_pos.le
      have hdist :
          (43 / 200 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi - 521 / 1000 +
            2 * (1 / (53 / 50 : ℝ) + 1 / (53 / 50 - 1)) / (Nat.totient M : ℝ)) +
          (41 / 200 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi - 220 / 1000 +
            2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1)) / (Nat.totient M : ℝ)) +
          (47 / 400 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi + 229 / 1000 +
            2 * (1 / (2 : ℝ) + 1 / (2 - 1)) / (Nat.totient M : ℝ)) =
          (43 / 80 : ℝ) * Real.log (M : ℝ) - (43 / 80 : ℝ) * Real.log Real.pi - 521 / 4000 * (43 / 50) -
            220 / 1000 * (41 / 200) + 229 / 1000 * (47 / 400) +
          ((43 / 200 : ℝ) * (2 * (1 / (53 / 50 : ℝ) + 1 / (53 / 50 - 1))) +
           (41 / 200 : ℝ) * (2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1))) +
           (47 / 400 : ℝ) * (2 * (1 / (2 : ℝ) + 1 / (2 - 1)))) / (Nat.totient M : ℝ) := by ring
      linarith
    by_cases hphi13 : 13 ≤ Nat.totient M
    · have hphi13R : (13 : ℝ) ≤ (Nat.totient M : ℝ) := by exact_mod_cast hphi13
      have hdiv : (91 / 10 : ℝ) / (Nat.totient M : ℝ) ≤ 7 / 10 := by
        rw [div_le_iff₀ hphi_pos]; linarith
      exact le_trans (by linarith) (le_max_right _ _)
    · have hphi12 : Nat.totient M ≤ 12 := by lia
      have hM_le144 : M ≤ 144 := (nat_le_sq_totient_of_odd hM_odd).trans (by nlinarith)
      by_cases hM3_eq : M = 3
      · subst hM3_eq
        have hphi3 : (Nat.totient 3 : ℝ) = 2 := by
          have : Nat.totient 3 = 2 := by decide
          exact_mod_cast this
        have hlog3 : Real.log ((3 : ℕ) : ℝ) < 2 := by
          rw [Nat.cast_ofNat, Real.log_lt_iff_lt_exp (by norm_num)]
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h2 : (4 : ℝ) ≤ Real.exp 2 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
          linarith
        have hstep : (43 / 80 : ℝ) * Real.log ((3 : ℕ) : ℝ) - 74 / 100 + (91 / 10 : ℝ) / (Nat.totient 3 : ℝ) ≤
            3127 / 500 := by
          rw [hphi3]
          calc (43 / 80 : ℝ) * Real.log ((3 : ℕ) : ℝ) - 74 / 100 + (91 / 10 : ℝ) / 2
              ≤ (43 / 80 : ℝ) * 2 - 74 / 100 + (91 / 10 : ℝ) / 2 := by gcongr
            _ ≤ 3127 / 500 := by norm_num
        exact (hsimp.trans hstep).trans (le_max_left _ _)
      · have hM5 : 5 ≤ M := by rcases hM_odd with ⟨m, hm⟩; lia
        have hphi4 : (4 : ℝ) ≤ (Nat.totient M : ℝ) := by
          exact_mod_cast totient_ge_four_of_odd_ge_five hM_odd hM5
        have hdiv4 : (91 / 10 : ℝ) / (Nat.totient M : ℝ) ≤ 91 / 40 := by
          rw [div_le_iff₀ hphi_pos]; linarith
        have hlog144 : Real.log (M : ℝ) ≤ 5 := by
          rw [Real.log_le_iff_le_exp (by positivity)]
          have h1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by
            have := Real.exp_one_gt_d9; linarith
          have h5 : (144 : ℝ) ≤ (271 / 100 : ℝ) ^ (5 : ℕ) := by norm_num
          have hexp5 : (271 / 100 : ℝ) ^ (5 : ℕ) ≤ Real.exp (5 : ℝ) := by
            have h := pow_le_pow_left₀ (by norm_num) h1 5
            rwa [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * 1 = 5 by norm_num] at h
          have hM144R : (M : ℝ) ≤ 144 := by exact_mod_cast hM_le144
          linarith
        exact le_trans (by linarith) (le_max_left _ _)

def ordQuadKernel (u : ℝ) : ℝ :=
  if 0 < u ∧ u ≤ 1 then u * (1 - u) else 0

def ordQuadIocC (u : ℝ) : ℂ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) u -
    (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (2 : ℂ)) u

def ordMellinQuad (s : ℂ) : ℂ :=
  1 / ((s + 1) * (s + 2))

def ordQuadWeight (x : ℝ) (s : ℂ) : ℂ :=
  ordMellinQuad s * (x : ℂ) ^ s

theorem ordQuadKernel_nonneg (u : ℝ) : 0 ≤ ordQuadKernel u := by
  unfold ordQuadKernel
  split_ifs with h
  · exact mul_nonneg h.1.le (by linarith [h.2])
  · exact le_rfl

theorem ordQuadKernel_le_quarter (u : ℝ) : ordQuadKernel u ≤ 1 / 4 := by
  unfold ordQuadKernel
  split_ifs with h
  · nlinarith [sq_nonneg (u - 1 / 2)]
  · norm_num

theorem ordQuadKernel_of_gt_one {u : ℝ} (hu : 1 < u) : ordQuadKernel u = 0 := by
  unfold ordQuadKernel
  simp [not_le.mpr hu]

theorem ordQuadKernel_one : ordQuadKernel 1 = 0 := by
  unfold ordQuadKernel; norm_num

theorem ordQuadIocC_eq_of_pos {u : ℝ} (hu : 0 < u) :
    ordQuadIocC u = (ordQuadKernel u : ℂ) := by
  unfold ordQuadIocC ordQuadKernel
  by_cases hu1 : u ≤ 1
  · have hmem : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, hu1⟩
    simp only [Set.indicator_of_mem hmem, hu, hu1, and_self, ↓reduceIte, cpow_one]
    have h2 : (u : ℂ) ^ (2 : ℂ) = (u : ℂ) ^ (2 : ℕ) := Complex.cpow_natCast (u : ℂ) 2
    rw [h2]; push_cast; ring
  · simp [hu1]

theorem continuousAt_ordQuadIocC {u : ℝ} (hu : 0 < u) : ContinuousAt ordQuadIocC u := by
  let g : ℝ → ℂ := fun t => ((t * max (1 - t) 0 : ℝ) : ℂ)
  have hg : Continuous g :=
    Complex.continuous_ofReal.comp
      (continuous_id.mul ((continuous_const.sub continuous_id).max continuous_const))
  have hev : g =ᶠ[𝓝 u] ordQuadIocC := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
    rw [ordQuadIocC_eq_of_pos ht]
    dsimp [g, ordQuadKernel]
    by_cases ht1 : t ≤ 1
    · simp [ht, ht1]
    · simp [ht, ht1, max_eq_right (by linarith : 1 - t ≤ 0)]
  exact hg.continuousAt.congr hev

theorem hasMellin_ordQuadIocC {s : ℂ} (hs : -1 < s.re) :
    HasMellin ordQuadIocC s (ordMellinQuad s) := by
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h2 := hasMellin_cpow_Ioc (2 : ℂ) (s := s) (by simp; linarith)
  have hsub := hasMellin_sub h1.1 h2.1
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  rw [h1.2, h2.2]
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hs2 : s + 2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  unfold ordMellinQuad
  field_simp [hs1, hs2]
  ring

theorem norm_ordMellinQuad_le_of_re_ge {s : ℂ} (hs : -1 / 4 ≤ s.re) :
    ‖ordMellinQuad s‖ ≤ 1 / (1 + s.im ^ 2) := by
  unfold ordMellinQuad
  rw [norm_div, norm_one, norm_mul]
  have h1sq : 9 / 16 + s.im ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have h2sq : 49 / 16 + s.im ^ 2 ≤ ‖s + 2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hprod_sq : (1 + s.im ^ 2) ^ 2 ≤ (‖s + 1‖ * ‖s + 2‖) ^ 2 := by
    rw [mul_pow]
    have hmul := mul_le_mul h1sq h2sq (by positivity) (sq_nonneg _)
    nlinarith [sq_nonneg s.im]
  have hprod : 1 + s.im ^ 2 ≤ ‖s + 1‖ * ‖s + 2‖ :=
    le_of_sq_le_sq hprod_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hprod

theorem norm_ordMellinQuad_eq (s : ℂ) : ‖ordMellinQuad s‖ = 1 / ‖(s + 1) * (s + 2)‖ := by
  unfold ordMellinQuad; rw [norm_div, norm_one]

theorem norm_ordQuadWeight {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖ordQuadWeight x s‖ = ‖ordMellinQuad s‖ * x ^ s.re := by
  unfold ordQuadWeight
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]

theorem ordQuadWeight_one (x : ℝ) : ordQuadWeight x 1 = ((x / 6 : ℝ) : ℂ) := by
  unfold ordQuadWeight ordMellinQuad
  rw [Complex.cpow_one]; push_cast; ring

theorem ordQuadWeight_zero (x : ℝ) : ordQuadWeight x 0 = (1 / 2 : ℂ) := by
  unfold ordQuadWeight ordMellinQuad
  rw [Complex.cpow_zero]; norm_num

theorem differentiableAt_ordQuadWeight {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (ordQuadWeight x) s := by
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hs2 : s + 2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hden : DifferentiableAt ℂ (fun z : ℂ => (z + 1) * (z + 2)) s :=
    (differentiableAt_id.add_const (1 : ℂ)).mul (differentiableAt_id.add_const (2 : ℂ))
  have hmel : DifferentiableAt ℂ ordMellinQuad s :=
    (differentiableAt_const (1 : ℂ)).div hden (mul_ne_zero hs1 hs2)
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact hmel.mul hpow

theorem analyticAt_ordQuadWeight {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : -1 < s.re) :
    AnalyticAt ℂ (ordQuadWeight x) s := by
  have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (ordQuadWeight x) {z : ℂ | -1 < z.re} := fun z hz =>
    (differentiableAt_ordQuadWeight hx hz).differentiableWithinAt
  exact hdiff.analyticOnNhd hopen s hs

private lemma verticalIntegrable_mellin_ordQuadIocC :
    Integrable (fun y : ℝ => mellin ordQuadIocC ((3 / 2 : ℝ) + (y : ℂ) * I)) := by
  have hm : ∀ y : ℝ, mellin ordQuadIocC (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
      ordMellinQuad (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := fun y =>
    (hasMellin_ordQuadIocC (by simp; norm_num)).2
  simp_rw [hm]
  have hs : Continuous (fun y : ℝ => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h1 : Continuous (fun y : ℝ => (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) + 1) := hs.add continuous_const
  have h2 : Continuous (fun y : ℝ => (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) + 2) := hs.add continuous_const
  have hcont : Continuous (fun y : ℝ => ordMellinQuad (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    simp_rw [ordMellinQuad, one_div]
    exact (h1.mul h2).inv₀ fun y =>
      mul_ne_zero (Complex.ne_zero_of_re_pos (by simp; norm_num))
        (Complex.ne_zero_of_re_pos (by simp; norm_num))
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h := norm_ordMellinQuad_le_of_re_ge (s := ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) (by simp; norm_num)
  have him : (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I).im = y := by simp
  rw [him] at h
  rwa [inv_eq_one_div]

private lemma div_cpow_neg_eq_mul_ordQuad {n : ℕ} {x : ℝ} (hn : 0 < n) (hx : 0 < x) (s : ℂ) :
    (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s * ((n : ℂ) ^ s)⁻¹ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : 0 < (n : ℝ) / x := div_pos hnR hx
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdiv.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'),
    ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hdiv.le, ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hnR.le,
    Real.log_div hnR.ne' hx.ne', Complex.ofReal_sub, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; ring

theorem sum_Icc_eq_vertical_integral_LSeries_ordQuad
    (a : ℕ → ℂ) (hsum : LSeriesSummable a (3 / 2 : ℂ)) {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.Icc 1 (Nat.floor x), a n * (ordQuadKernel ((n : ℝ) / x) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) *
          ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I) := by
  let sLine : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hsLine_eq : ∀ y : ℝ, sLine y = (3 / 2 : ℂ) + (y : ℂ) * I := fun y => by
    dsimp [sLine]; push_cast; rfl
  have hs_cont : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs_re : ∀ y : ℝ, -1 < (sLine y).re := fun y => by simp [sLine]; norm_num
  have hm_eq : ∀ y : ℝ, mellin ordQuadIocC (sLine y) = ordMellinQuad (sLine y) := fun y =>
    (hasMellin_ordQuadIocC (hs_re y)).2
  have hvi : Integrable (fun y : ℝ => ordMellinQuad (sLine y)) :=
    verticalIntegrable_mellin_ordQuadIocC.congr (Eventually.of_forall fun y => hm_eq y)
  have hvi_norm : Integrable (fun y : ℝ => ‖ordMellinQuad (sLine y)‖) := hvi.norm
  have hterm_id : ∀ n : ℕ, 1 ≤ n →
      a n * (ordQuadKernel ((n : ℝ) / x) : ℂ) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, LSeries.term a (sLine y) n * (ordMellinQuad (sLine y) * (x : ℂ) ^ (sLine y)) := by
    intro n hn1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hux : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr hn_pos) hx
    have hinv := mellinInv_mellin_eq (3 / 2 : ℝ) ordQuadIocC hux
      (hasMellin_ordQuadIocC (by simp; norm_num)).1
      verticalIntegrable_mellin_ordQuadIocC
      (continuousAt_ordQuadIocC hux)
    rw [← ordQuadIocC_eq_of_pos hux, ← hinv, mellinInv, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpull : a n * ((1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-(sLine y)) • mellin ordQuadIocC (sLine y)) =
        (1 / (2 * (Real.pi : ℂ))) *
          (a n * ∫ y : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-(sLine y)) * mellin ordQuadIocC (sLine y)) := by
      simp only [smul_eq_mul]; ring
    rw [hpull, ← integral_const_mul]
    refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hm_eq y, div_cpow_neg_eq_mul_ordQuad hn_pos hx (sLine y),
      LSeries.term_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos)]
    simp only [div_eq_mul_inv]; ring
  have hfin_eq_tsum :
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), a n * (ordQuadKernel ((n : ℝ) / x) : ℂ) =
        ∑' n : ℕ, (if n = 0 then 0 else a n * (ordQuadKernel ((n : ℝ) / x) : ℂ)) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (Nat.floor x))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; lia
      simp only [hn0, ↓reduceIte]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hgt : Nat.floor x < n := by
          by_contra hle
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_of_not_gt hle⟩)
        have h1_lt : 1 < (n : ℝ) / x := (one_lt_div hx).mpr (Nat.lt_of_floor_lt hgt)
        rw [ordQuadKernel_of_gt_one h1_lt, Complex.ofReal_zero, mul_zero]
  rw [hfin_eq_tsum]
  let F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term a (sLine y) n * (ordMellinQuad (sLine y) * (x : ℂ) ^ (sLine y))
  have hLHS_terms : ∀ n : ℕ,
      (if n = 0 then 0 else a n * (ordQuadKernel ((n : ℝ) / x) : ℂ)) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F n y := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F, LSeries.term_zero]
    · simp only [hn0, ↓reduceIte]
      exact hterm_id n (Nat.one_le_iff_ne_zero.mpr hn0)
  simp_rw [hLHS_terms, tsum_mul_left]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
  have hc2 : Continuous (fun y : ℝ => ordMellinQuad (sLine y)) := by
    have h1 : Continuous (fun y : ℝ => sLine y + 1) := hs_cont.add continuous_const
    have h2 : Continuous (fun y : ℝ => sLine y + 2) := hs_cont.add continuous_const
    simp_rw [ordMellinQuad, one_div]
    exact (h1.mul h2).inv₀ fun y =>
      mul_ne_zero (Complex.ne_zero_of_re_pos (by simp [sLine]; norm_num))
        (Complex.ne_zero_of_re_pos (by simp [sLine]; norm_num))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
    have hc1 : Continuous (fun y : ℝ => LSeries.term a (sLine y) n) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn0]
        refine continuous_const.div (hs_cont.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl hn0
    have hc3 : Continuous (fun y : ℝ => (x : ℂ) ^ (sLine y)) :=
      hs_cont.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    exact (hc1.mul (hc2.mul hc3)).aestronglyMeasurable
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a (3 / 2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  have hF_norm_eq : ∀ (n : ℕ) (y : ℝ),
      ‖F n y‖ = ‖LSeries.term a (3 / 2 : ℂ) n‖ * (x ^ (3 / 2 : ℝ) * ‖ordMellinQuad (sLine y)‖) := fun n y => by
    simp only [F, norm_mul]
    have ht_norm : ‖LSeries.term a (sLine y) n‖ = ‖LSeries.term a (3 / 2 : ℂ) n‖ := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp [sLine]
    have hx_norm : ‖(x : ℂ) ^ (sLine y)‖ = x ^ (3 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [sLine]
    rw [ht_norm, hx_norm]; ring
  let Cy : ℝ → ℝ := fun y => x ^ (3 / 2 : ℝ) * ‖ordMellinQuad (sLine y)‖
  have hCy_int : Integrable Cy := hvi_norm.const_mul _
  have hCy_nn : ∀ y : ℝ, 0 ≤ Cy y := fun _ => by positivity
  have hCy_meas : Measurable Cy := (continuous_const.mul hc2.norm).measurable
  have hlint_ne_top : (∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ) ≠ ⊤ := by
    have hterm_lint : ∀ n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ =
        ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖ * ∫⁻ y : ℝ, ENNReal.ofReal (Cy y) := fun n => by
      have heq : (fun y : ℝ => ‖F n y‖ₑ) =
          fun y : ℝ => ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖ * ENNReal.ofReal (Cy y) := by
        ext y
        rw [← ofReal_norm, hF_norm_eq n y, ENNReal.ofReal_mul (norm_nonneg _)]
      rw [heq, lintegral_const_mul _ hCy_meas.ennreal_ofReal]
    simp_rw [hterm_lint, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_ne_top
    · have hfin := hCy_int.2
      rw [hasFiniteIntegral_iff_eNorm] at hfin
      have heq : (fun y : ℝ => ENNReal.ofReal (Cy y)) = fun y : ℝ => ‖Cy y‖ₑ := by
        ext y; rw [Real.eNorm_eq_ofReal (hCy_nn y)]
      rw [heq]
      exact hfin.ne
  rw [← integral_tsum hF_meas hlint_ne_top]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← hsLine_eq y]
  unfold LSeries ordQuadWeight
  rw [← tsum_mul_right]

lemma integrable_LSeries_ordQuadWeight (a : ℕ → ℂ)
    (hsum : LSeriesSummable a (3 / 2 : ℂ)) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ => LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) *
      ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
  have hvi : Integrable (fun y : ℝ => ‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖) := by
    have h1 := verticalIntegrable_mellin_ordQuadIocC.norm
    refine h1.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    have hre : -1 < (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    have heq : ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I = (3 / 2 : ℂ) + (y : ℂ) * I := by push_cast; rfl
    rw [(hasMellin_ordQuadIocC hre).2, heq]
  have hcont_w : Continuous (fun y : ℝ => ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (3 / 2 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 : Continuous (fun y : ℝ => ((3 / 2 : ℂ) + (y : ℂ) * I) + 1) := hs.add continuous_const
    have h2 : Continuous (fun y : ℝ => ((3 / 2 : ℂ) + (y : ℂ) * I) + 2) := hs.add continuous_const
    unfold ordQuadWeight ordMellinQuad
    exact (continuous_const.div (h1.mul h2) fun y =>
      mul_ne_zero (Complex.ne_zero_of_re_pos (by simp; norm_num))
        (Complex.ne_zero_of_re_pos (by simp; norm_num))).mul
      (hs.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne')))
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a (3 / 2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  have hcont_L : Continuous (fun y : ℝ => LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    unfold LSeries
    refine continuous_tsum (fun n => ?_) hsum_norm (fun n y => ?_)
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn0]
        refine continuous_const.div
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
            (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl hn0
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
  refine (hvi.const_mul ((∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * x ^ (3 / 2 : ℝ))).mono'
    (hcont_L.mul hcont_w).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_ordQuadWeight hx]
  have hL_bd : ‖LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ ∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖ := by
    unfold LSeries
    have hsumm_y : Summable (fun n : ℕ => ‖LSeries.term a ((3 / 2 : ℂ) + (y : ℂ) * I) n‖) := by
      refine hsum_norm.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
    refine (norm_tsum_le_tsum_norm hsumm_y).trans_eq ?_
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  have hre : ((3 / 2 : ℂ) + (y : ℂ) * I).re = 3 / 2 := by simp
  rw [hre]
  calc ‖LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * (‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * x ^ (3 / 2 : ℝ))
      ≤ (∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * (‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL_bd (by positivity)
    _ = (∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * x ^ (3 / 2 : ℝ) *
          ‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖ := by ring

theorem smoothedPsiAll_ordQuad_eq_vertical_integral {x : ℝ} (hx : 0 < x) :
    (smoothedPsiAll ordQuadKernel x : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (-(deriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I) := by
  have hsum := sum_Icc_eq_vertical_integral_LSeries_ordQuad ((fun n : ℕ => (Λ n : ℂ)))
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; norm_num)) hx
  unfold smoothedPsiAll
  push_cast
  rw [hsum]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) (integral_congr_ae (Eventually.of_forall fun y => ?_))
  dsimp only
  have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div]

theorem smoothedPsiChar_ordQuad_eq_vertical_integral {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) {x : ℝ} (hx : 0 < x) :
    smoothedPsiChar ordQuadKernel x χ =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction χ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction χ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I) := by
  have hsum := sum_Icc_eq_vertical_integral_LSeries_ordQuad ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ)))
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simp; norm_num)) hx
  have hlhs : smoothedPsiChar ordQuadKernel x χ =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) n * (ordQuadKernel ((n : ℝ) / x) : ℂ) := by
    unfold smoothedPsiChar
    refine Finset.sum_congr rfl fun n _ => by simp [Pi.mul_apply]; ring
  rw [hlhs, hsum]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) (integral_congr_ae (Eventually.of_forall fun y => ?_))
  dsimp only
  have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
  rw [LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ hre]

lemma Gammaℝ_add_two {s : ℂ} (hs : s ≠ 0) :
    Complex.Gammaℝ (s + 2) = (s / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ s := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1 : -(s + 2) / 2 = -s / 2 + (-1 : ℂ) := by ring
  have h2 : (s + 2) / 2 = s / 2 + 1 := by ring
  have hs2_ne : s / 2 ≠ 0 := div_ne_zero hs two_ne_zero
  rw [h1, Complex.cpow_add _ _ hpi_ne, Complex.cpow_neg_one, h2, Complex.Gamma_add_one (s / 2) hs2_ne]
  field_simp [hpi_ne]

lemma Gammaℝ_eq_mul_add_two {s : ℂ} (hs : s ≠ 0) :
    Complex.Gammaℝ s = (2 * (Real.pi : ℂ) / s) * Complex.Gammaℝ (s + 2) := by
  have h := Gammaℝ_add_two hs
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [h]; field_simp [hs, hpi_ne]

lemma Gammaℝ_ne_zero_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    Complex.Gammaℝ s ≠ 0 := by
  rw [Gammaℝ_eq_mul_add_two hs0]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hs0)
    (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))

lemma analyticAt_Gammaℝ_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    AnalyticAt ℂ Complex.Gammaℝ s := by
  have hopen : IsOpen ({w : ℂ | -2 < w.re} ∩ {w : ℂ | w ≠ 0}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : Complex.Gammaℝ =ᶠ[𝓝 s] fun w => (2 * (Real.pi : ℂ) / w) * Complex.Gammaℝ (w + 2) := by
    filter_upwards [hopen.mem_nhds ⟨hs, hs0⟩] with w ⟨_, hw0⟩
    exact Gammaℝ_eq_mul_add_two hw0
  have han2 : AnalyticAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) s :=
    (analyticAt_Gammaℝ (by simp; linarith)).comp (analyticAt_id.add analyticAt_const)
  exact ((analyticAt_const.div analyticAt_id hs0).mul han2).congr hev.symm

lemma logDeriv_Gammaℝ_eq_add_two_sub {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    deriv Complex.Gammaℝ s / Complex.Gammaℝ s =
      deriv Complex.Gammaℝ (s + 2) / Complex.Gammaℝ (s + 2) - 1 / s := by
  have hopen : IsOpen ({w : ℂ | -2 < w.re} ∩ {w : ℂ | w ≠ 0}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : Complex.Gammaℝ =ᶠ[𝓝 s] fun w => (2 * (Real.pi : ℂ) / w) * Complex.Gammaℝ (w + 2) := by
    filter_upwards [hopen.mem_nhds ⟨hs, hs0⟩] with w ⟨_, hw0⟩
    exact Gammaℝ_eq_mul_add_two hw0
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1_ne : 2 * (Real.pi : ℂ) / s ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hs0
  have h2_ne : Complex.Gammaℝ (s + 2) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hd1 : HasDerivAt (fun w : ℂ => 2 * (Real.pi : ℂ) / w) (-(2 * (Real.pi : ℂ)) / s ^ 2) s := by
    have h := (hasDerivAt_inv hs0).const_mul (2 * (Real.pi : ℂ))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => by ring) |>.congr_deriv ?_
    ring
  have hd2_base : DifferentiableAt ℂ Complex.Gammaℝ (s + 2) :=
    (analyticAt_Gammaℝ (by simp; linarith)).differentiableAt
  have hd2 : HasDerivAt (fun w : ℂ => Complex.Gammaℝ (w + 2)) (deriv Complex.Gammaℝ (s + 2)) s := by
    simpa [Function.comp_def] using hd2_base.hasDerivAt.comp s ((hasDerivAt_id s).add_const (2 : ℂ))
  change logDeriv Complex.Gammaℝ s = _
  have hld : logDeriv Complex.Gammaℝ s =
      logDeriv (fun w : ℂ => (2 * (Real.pi : ℂ) / w) * Complex.Gammaℝ (w + 2)) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s h1_ne h2_ne hd1.differentiableAt hd2.differentiableAt,
    logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv]
  field_simp [hs0, hpi_ne, h2_ne]
  ring

lemma gammaFactor_ne_zero_of_re_ge_neg_half {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : -1 / 2 ≤ s.re) (hs0 : s ≠ 0) :
    DirichletCharacter.gammaFactor ψ s ≠ 0 := by
  rcases ψ.even_or_odd with hev | hodd
  · rw [hev.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hs0
  · rw [hodd.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private lemma analyticAt_gammaFactor_of_re_ge_neg_half {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : -1 / 2 ≤ s.re) (hs0 : s ≠ 0) :
    AnalyticAt ℂ (DirichletCharacter.gammaFactor ψ) s := by
  rcases ψ.even_or_odd with hev | hodd
  · rw [show DirichletCharacter.gammaFactor ψ = Complex.Gammaℝ from funext hev.gammaFactor_def]
    exact analyticAt_Gammaℝ_of_re_gt_neg_two (by linarith) hs0
  · rw [show DirichletCharacter.gammaFactor ψ = fun w => Complex.Gammaℝ (w + 1) from funext hodd.gammaFactor_def]
    exact (analyticAt_Gammaℝ (by simp; linarith)).comp (analyticAt_id.add analyticAt_const)

private lemma norm_logDeriv_gammaFactor_neg_quarter_le {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : -1 / 4 ≤ s.re) (hs_le : s.re ≤ 1 / 4) (hs0 : s ≠ 0) :
    ‖deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s‖ ≤
      6 + 1 / ‖s‖ + (5 / 2 : ℝ) * Real.log (5 + |s.im|) := by
  rcases ψ.even_or_odd with hev | hodd
  · rw [show DirichletCharacter.gammaFactor ψ = Complex.Gammaℝ from funext hev.gammaFactor_def,
      logDeriv_Gammaℝ_eq_add_two_sub (by linarith) hs0]
    have h2 := norm_logDeriv_Gammaℝ_le_log (s := s + 2) (by simp; linarith)
    have hns : 2 + ‖s + 2‖ ≤ 5 + |s.im| := by
      have hre : |(s + 2).re| ≤ 9 / 4 := by
        simp only [add_re, Complex.re_ofNat]; rw [abs_le]; constructor <;> linarith
      have him : |(s + 2).im| = |s.im| := by simp
      have hnorm := Complex.norm_le_abs_re_add_abs_im (s + 2)
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_sub_le (deriv Complex.Gammaℝ (s + 2) / Complex.Gammaℝ (s + 2)) ((1 : ℂ) / s)
    have hinv : ‖(1 : ℂ) / s‖ = 1 / ‖s‖ := by rw [norm_div, norm_one]
    rw [hinv] at htri
    linarith
  · rw [show DirichletCharacter.gammaFactor ψ = fun w => Complex.Gammaℝ (w + 1) from funext hodd.gammaFactor_def]
    have hd_GR : DifferentiableAt ℂ Complex.Gammaℝ (s + 1) :=
      (analyticAt_Gammaℝ (by simp; linarith)).differentiableAt
    have hcomp : deriv (fun w : ℂ => Complex.Gammaℝ (w + 1)) s = deriv Complex.Gammaℝ (s + 1) := by
      simpa [Function.comp_def] using (hd_GR.hasDerivAt.comp s ((hasDerivAt_id s).add_const (1 : ℂ))).deriv
    rw [hcomp]
    have h1 := norm_logDeriv_Gammaℝ_le_log (s := s + 1) (by simp; linarith)
    have hns : 2 + ‖s + 1‖ ≤ 5 + |s.im| := by
      have hre : |(s + 1).re| ≤ 5 / 4 := by
        simp only [add_re, one_re]; rw [abs_le]; constructor <;> linarith
      have him : |(s + 1).im| = |s.im| := by simp
      have hnorm := Complex.norm_le_abs_re_add_abs_im (s + 1)
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have hinv_nn : 0 ≤ 1 / ‖s‖ := by positivity
    linarith

private lemma completedLFunction_logDeriv_eq_of_re_ge_neg_half {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) {s : ℂ} (hs : -1 / 2 ≤ s.re) (hs0 : s ≠ 0)
    (hL_ne : DirichletCharacter.LFunction ψ s ≠ 0) :
    deriv (DirichletCharacter.completedLFunction ψ) s / DirichletCharacter.completedLFunction ψ s =
      deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s +
        deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s := by
  have hf1 : f ≠ 1 := by
    intro h1; subst h1; exact hψ (Subsingleton.elim _ _)
  have hopen : IsOpen ({w : ℂ | -1 < w.re} ∩ {w : ℂ | w ≠ 0}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 s]
      fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w := by
    filter_upwards [hopen.mem_nhds ⟨show -1 < s.re by linarith, hs0⟩] with w ⟨hw, hw0⟩
    have hw' : -1 < w.re := hw
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hf1)
    have hg : DirichletCharacter.gammaFactor ψ w ≠ 0 := by
      rcases ψ.even_or_odd with hev' | hodd'
      · rw [hev'.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hw0
      · rw [hodd'.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    exact ((eq_div_iff hg).mp h1).symm
  have hd_L : DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) s :=
    DirichletCharacter.differentiable_LFunction hψ s
  have hd_g : DifferentiableAt ℂ (DirichletCharacter.gammaFactor ψ) s :=
    (analyticAt_gammaFactor_of_re_ge_neg_half ψ hs hs0).differentiableAt
  have hg_ne := gammaFactor_ne_zero_of_re_ge_neg_half ψ hs hs0
  change logDeriv (DirichletCharacter.completedLFunction ψ) s = _
  have hld : logDeriv (DirichletCharacter.completedLFunction ψ) s =
      logDeriv (fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s hL_ne hg_ne hd_L hd_g, logDeriv_apply, logDeriv_apply]

private lemma tsum_vonMangoldt_div_five_quarters_le :
    ∑' n : ℕ, (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) ≤ 72 := by
  have hdom_summ : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (5 / 4 : ℂ)) (by simp; norm_num)
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_num
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 8 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - (n : ℝ) ^ (-(1 / 8 : ℝ))) := by
    intro n hn
    set a : ℝ := ((n - 1 : ℕ) : ℝ)
    set b : ℝ := (n : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; exact_mod_cast (show 0 < n - 1 by lia)
    have hab : a < b := by dsimp [a, b]; exact_mod_cast (show n - 1 < n by lia)
    have hba : b - a = 1 := by
      have : n = (n - 1) + 1 := by lia
      have hR : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      dsimp [a, b]; linarith
    let f : ℝ → ℝ := fun t => -8 * t ^ (-(1 / 8 : ℝ))
    have hcont : ContinuousOn f (Set.Icc a b) :=
      (continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp only [id]; linarith [ht.1])).const_mul (-8)
    have hder : ∀ t ∈ Set.Ioo a b, HasDerivAt f (t ^ (-(9 / 8 : ℝ))) t := fun t ht => by
      have ht_pos : 0 < t := lt_trans ha_pos ht.1
      have h1 : HasDerivAt (fun u : ℝ => u ^ (-(1 / 8 : ℝ))) (-(1 / 8 : ℝ) * t ^ (-(1 / 8 : ℝ) - 1)) t := by
        simpa using (hasDerivAt_id t).rpow_const (p := -(1 / 8 : ℝ)) (Or.inl ht_pos.ne')
      refine (h1.const_mul (-8)).congr_deriv ?_
      have hexp : -(1 / 8 : ℝ) - 1 = -(9 / 8 : ℝ) := by norm_num
      rw [hexp]; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (-(9 / 8 : ℝ))) hab hcont hder
    have hfb : (f b - f a) / (b - a) = 8 * (a ^ (-(1 / 8 : ℝ)) - b ^ (-(1 / 8 : ℝ))) := by
      rw [hba, div_one]; dsimp [f]; ring
    rw [hfb] at hslope
    rw [← hslope]
    exact Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by norm_num)
  refine hdom_summ.tsum_le_of_sum_range_le fun N => ?_
  have hterm : ∀ n : ℕ, 1 ≤ n →
      (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) ≤ 8 * (n : ℝ) ^ (-(9 / 8 : ℝ)) := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) ^ (1 / 8 : ℝ) by positivity)
      rw [Real.log_rpow hn_pos] at h1; linarith
    have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans hlog
    calc (Λ n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)
        ≤ (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) ^ (5 / 4 : ℝ) :=
          div_le_div_of_nonneg_right hΛ (by positivity)
      _ = 8 * ((n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) := by ring
      _ = 8 * (n : ℝ) ^ (-(9 / 8 : ℝ)) := by
          rw [← Real.rpow_sub hn_pos, show (1 / 8 : ℝ) - 5 / 4 = -(9 / 8 : ℝ) by norm_num]
  by_cases hN2 : N ≤ 2
  · have hsub : Finset.range N ⊆ {0, 1} := by
      intro n hn; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hn ⊢; lia
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) hsub
      fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have h01 : ∑ n ∈ ({0, 1} : Finset ℕ), (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) = 0 := by
      simp [ArithmeticFunction.vonMangoldt_apply_one]
    linarith
  · push Not at hN2
    let M : ℕ := N - 2
    have hN_eq : N = 2 + M := by lia
    have hsplit : ∑ n ∈ Finset.range N, (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) =
        ∑ k ∈ Finset.range M, (Λ (k + 2) : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) := by
      rw [hN_eq, Finset.sum_range_add]
      have h01 : ∑ x ∈ Finset.range 2, (Λ x : ℝ) / ((x : ℝ) ^ (5 / 4 : ℝ)) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [ArithmeticFunction.vonMangoldt_apply_one]
      rw [h01, zero_add]
      refine Finset.sum_congr rfl fun k _ => by ring_nf
    rw [hsplit]
    have htel : ∑ k ∈ Finset.range M,
          (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) ≤ 1 := by
      have h := Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) M
      simp only [zero_add, Nat.cast_one, Real.one_rpow] at h
      have hnn : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
      have heq : ∑ k ∈ Finset.range M,
            (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) =
          ∑ k ∈ Finset.range M,
            (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - (((k + 1) + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) :=
        Finset.sum_congr rfl fun k _ => by ring_nf
      rw [heq, h]; linarith
    calc ∑ k ∈ Finset.range M, (Λ (k + 2) : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ))
        ≤ ∑ k ∈ Finset.range M, 8 * (((k + 2 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) :=
          Finset.sum_le_sum fun k _ => hterm (k + 2) (by lia)
      _ ≤ ∑ k ∈ Finset.range M, 64 * (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h := hstep (k + 2) (by lia)
          have hk1 : k + 2 - 1 = k + 1 := by lia
          rw [hk1] at h
          linarith
      _ = 64 * ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) := by
          rw [Finset.mul_sum]
      _ ≤ 64 * 1 := mul_le_mul_of_nonneg_left htel (by norm_num)
      _ ≤ 72 := by norm_num

theorem norm_logDeriv_LFunction_five_quarters_le {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) {s : ℂ} (hs : 5 / 4 ≤ s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ 72 := by
  have hs1 : 1 < s.re := by linarith
  have hL := LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ hs1
  rw [← norm_neg, ← hL]
  unfold LSeries
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) s n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (5 / 4 : ℂ)) (by simp; norm_num)
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_num
  have hpt : ∀ n : ℕ, ‖LSeries.term ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) s n‖ ≤ (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos]
      have h1 := mul_le_of_le_one_left (ArithmeticFunction.vonMangoldt_nonneg (n := n)) (χ.norm_le_one n)
      have h2 := Real.rpow_le_rpow_of_exponent_le hn1 hs
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
        (div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) h2)
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hpt hsum_dom).trans tsum_vonMangoldt_div_five_quarters_le)

theorem norm_logDeriv_zeta_five_quarters_le {s : ℂ} (hs : 5 / 4 ≤ s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 72 := by
  have hs1 : 1 < s.re := by linarith
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1
  rw [← norm_neg, ← neg_div, ← hL]
  unfold LSeries
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => (Λ n : ℂ))) s n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs1).norm
  have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (5 / 4 : ℂ)) (by simp; norm_num)
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_num
  have hpt : ∀ n : ℕ, ‖LSeries.term ((fun n : ℕ => (Λ n : ℂ))) s n‖ ≤ (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos]
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hn1 hs)
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hpt hsum_dom).trans tsum_vonMangoldt_div_five_quarters_le)

theorem norm_logDeriv_LFunction_neg_quarter_le {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine) (y : ℝ) :
    DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I) ≠ 0 ∧
    ‖deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      Real.log (f : ℝ) + 90 + 5 * Real.log (5 + |y|) := by
  set s : ℂ := (-1 / 4 : ℂ) + (y : ℂ) * I
  have hs_re : s.re = -1 / 4 := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hs_ne0 : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; rw [hs_re] at this; norm_num at this
  have hcomp_ne : DirichletCharacter.completedLFunction ψ s ≠ 0 := fun h0 => by
    have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s).mp h0).1
    linarith
  have hf1 : f ≠ 1 := fun h1 => hψ (by subst h1; exact Subsingleton.elim _ _)
  have hg_ne : DirichletCharacter.gammaFactor ψ s ≠ 0 :=
    gammaFactor_ne_zero_of_re_ge_neg_half ψ (by linarith) hs_ne0
  have hL_ne : DirichletCharacter.LFunction ψ s ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1)]
    exact div_ne_zero hcomp_ne hg_ne
  refine ⟨hL_ne, ?_⟩
  have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hcomp_ne
  have hld_s := completedLFunction_logDeriv_eq_of_re_ge_neg_half ψ hψ (by linarith) hs_ne0 hL_ne
  have h1s_re : (1 - s).re = 5 / 4 := by simp [s]; norm_num
  have h1s_im : (1 - s).im = -y := by simp [s]
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hL_1s_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by linarith)
  have hld_1s := completedLFunction_logDeriv_eq_right' ψ⁻¹ hψinv (by linarith) hL_1s_ne
  have hsolve : deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s =
      -((Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s) +
        deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s) +
        deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s) := by
    linear_combination -hfe - hld_s - hld_1s
  rw [hsolve, norm_neg]
  have h1 := norm_logDeriv_LFunction_five_quarters_le ψ⁻¹ (s := 1 - s) (by linarith)
  have h2 := norm_logDeriv_gammaFactor_le_log ψ⁻¹ (s := 1 - s) (by linarith)
  have hns_1s : 2 + ‖1 - s‖ ≤ 5 + |y| := by
    have hnorm := Complex.norm_le_abs_re_add_abs_im (1 - s)
    rw [h1s_re, h1s_im, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at hnorm
    linarith
  have hlog2 := Real.log_le_log (by positivity) hns_1s
  have h3 := norm_logDeriv_gammaFactor_neg_quarter_le ψ (s := s) (by linarith) (by linarith) hs_ne0
  rw [hs_im] at h3
  have hs_norm_ge : 1 / 4 ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    rw [hs_re, abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)] at this; linarith
  have hinv_s : 1 / ‖s‖ ≤ 4 := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hs_ne0)]; linarith
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hnorm_logf : ‖(Real.log (f : ℝ) : ℂ)‖ = Real.log (f : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn]
  have ht1 := norm_add_le
    ((Real.log (f : ℝ) : ℂ) +
      deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s) +
      deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
    (deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s)
  have ht2 := norm_add_le
    ((Real.log (f : ℝ) : ℂ) +
      deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s))
    (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
  have ht3 := norm_add_le (Real.log (f : ℝ) : ℂ)
    (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s))
  linarith

private lemma xiZeta_eq_mul_riemannZeta_of_ne_zero {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiZeta s = s * (s - 1) * Complex.Gammaℝ s * riemannZeta s := by
  have hG_ne : Complex.Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_gt_neg_two hs hs0
  have h1 := xiZeta_eq_mul_completed s hs0 hs1
  have h2 := riemannZeta_def_of_ne_zero hs0
  rw [h1, h2]
  field_simp [hG_ne]

theorem norm_logDeriv_zeta_neg_quarter_le (hRH : CitedPremises.RiemannZetaZerosOnLine) (y : ℝ) :
    riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) ≠ 0 ∧
    ‖deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
        riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      100 + 5 * Real.log (5 + |y|) := by
  set s : ℂ := (-1 / 4 : ℂ) + (y : ℂ) * I
  have hs_re : s.re = -1 / 4 := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hs_ne0 : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; rw [hs_re] at this; norm_num at this
  have hs_ne1 : s ≠ 1 := fun h1 => by have := congrArg Complex.re h1; rw [hs_re] at this; norm_num at this
  have hxi_ne : xiZeta s ≠ 0 := fun h0 => by
    have := ((xiZeta_eq_zero_iff_crit hRH s).mp h0).1; linarith
  have hG_ne : Complex.Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hs_ne0
  have hZ_ne : riemannZeta s ≠ 0 := by
    intro h0
    have h1 := xiZeta_eq_mul_riemannZeta_of_ne_zero (by linarith) hs_ne0 hs_ne1
    rw [h0, mul_zero] at h1
    exact hxi_ne h1
  refine ⟨hZ_ne, ?_⟩
  have hfe := xiZeta_neg_logDeriv_eq_one_sub hxi_ne
  have hld_s : deriv xiZeta s / xiZeta s =
      1 / s + 1 / (s - 1) + deriv Complex.Gammaℝ s / Complex.Gammaℝ s +
        deriv riemannZeta s / riemannZeta s := by
    have hopen : IsOpen (({w : ℂ | -2 < w.re} ∩ {w : ℂ | w ≠ 0}) ∩ {w : ℂ | w ≠ 1}) :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).inter isOpen_ne
    have hev : xiZeta =ᶠ[𝓝 s] fun w : ℂ => ((w * (w - 1)) * Complex.Gammaℝ w) * riemannZeta w := by
      filter_upwards [hopen.mem_nhds ⟨⟨show -2 < s.re by linarith, hs_ne0⟩, hs_ne1⟩] with w ⟨⟨hw, hw0⟩, hw1⟩
      simpa [mul_assoc] using xiZeta_eq_mul_riemannZeta_of_ne_zero hw hw0 hw1
    have hd_G : DifferentiableAt ℂ Complex.Gammaℝ s :=
      (analyticAt_Gammaℝ_of_re_gt_neg_two (by linarith) hs_ne0).differentiableAt
    have hd_Z : DifferentiableAt ℂ riemannZeta s := (analyticOn_riemannZeta s hs_ne1).differentiableAt
    have hd_id : DifferentiableAt ℂ (fun w : ℂ => w) s := differentiableAt_id
    have hd_sub : DifferentiableAt ℂ (fun w : ℂ => w - 1) s := differentiableAt_id.sub_const (1 : ℂ)
    have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    change logDeriv xiZeta s = _
    have h1 : logDeriv xiZeta s =
        logDeriv (fun w : ℂ => ((w * (w - 1)) * Complex.Gammaℝ w) * riemannZeta w) s := by
      simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [h1,
      logDeriv_fun_mul (f := fun w : ℂ => (w * (w - 1)) * Complex.Gammaℝ w) (g := riemannZeta)
        s (mul_ne_zero (mul_ne_zero hs_ne0 hs1_ne) hG_ne) hZ_ne ((hd_id.mul hd_sub).mul hd_G) hd_Z,
      logDeriv_fun_mul (f := fun w : ℂ => w * (w - 1)) (g := Complex.Gammaℝ)
        s (mul_ne_zero hs_ne0 hs1_ne) hG_ne (hd_id.mul hd_sub) hd_G,
      logDeriv_fun_mul (f := fun w : ℂ => w) (g := fun w : ℂ => w - 1)
        s hs_ne0 hs1_ne hd_id hd_sub]
    have hld_id : logDeriv (fun w : ℂ => w) s = 1 / s := by simp [logDeriv_apply]
    have hld_sub : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'']
    rw [hld_id, hld_sub, logDeriv_apply, logDeriv_apply]
  have h1s_re : (1 - s).re = 5 / 4 := by simp [s]; norm_num
  have h1s_im : (1 - s).im = -y := by simp [s]
  have h1s_ne1 : 1 - s ≠ 1 := fun h => by have := congrArg Complex.re h; rw [h1s_re] at this; norm_num at this
  have hZ_1s_ne : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hld_1s := xiZeta_logDeriv_eq_right (s := 1 - s) (by linarith) h1s_ne1 hZ_1s_ne
  have hsolve : deriv riemannZeta s / riemannZeta s =
      -(deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
        deriv Complex.Gammaℝ (1 - s) / Complex.Gammaℝ (1 - s) +
        deriv Complex.Gammaℝ s / Complex.Gammaℝ s +
        (1 / s + 1 / (s - 1) + 1 / (1 - s) + 1 / ((1 - s) - 1))) := by
    linear_combination -hfe - hld_s - hld_1s
  rw [hsolve, norm_neg]
  have h1 := norm_logDeriv_zeta_five_quarters_le (s := 1 - s) (by linarith)
  have h2 := norm_logDeriv_Gammaℝ_le_log (s := 1 - s) (by linarith)
  have hns_1s : 2 + ‖1 - s‖ ≤ 5 + |y| := by
    have hnorm := Complex.norm_le_abs_re_add_abs_im (1 - s)
    rw [h1s_re, h1s_im, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at hnorm
    linarith
  have hlog2 := Real.log_le_log (by positivity) hns_1s
  have h3 : ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖ ≤ 10 + (5 / 2 : ℝ) * Real.log (5 + |y|) := by
    rw [logDeriv_Gammaℝ_eq_add_two_sub (by linarith) hs_ne0]
    have hG2 := norm_logDeriv_Gammaℝ_le_log (s := s + 2) (by simp [s]; norm_num)
    have hns2 : 2 + ‖s + 2‖ ≤ 5 + |y| := by
      have hnorm := Complex.norm_le_abs_re_add_abs_im (s + 2)
      have hr : |(s + 2).re| = 7 / 4 := by simp [s]; norm_num
      have hi : |(s + 2).im| = |y| := by simp [s]
      linarith
    have hlogG := Real.log_le_log (by positivity) hns2
    have hns : 1 / 4 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s; rw [hs_re] at this; norm_num at this; linarith
    have hinv : ‖(1 : ℂ) / s‖ ≤ 4 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hs_ne0)]; linarith
    have htri := norm_sub_le (deriv Complex.Gammaℝ (s + 2) / Complex.Gammaℝ (s + 2)) (1 / s)
    linarith
  have hpoles_zero : (1 : ℂ) / s + 1 / (s - 1) + 1 / (1 - s) + 1 / ((1 - s) - 1) = 0 := by
    have h1 : (1 - s) - 1 = -s := by ring
    have h2 : 1 - s = -(s - 1) := by ring
    rw [h1, h2, div_neg, div_neg]; ring
  rw [hpoles_zero, add_zero]
  have ht1 := norm_add_le
    (deriv riemannZeta (1 - s) / riemannZeta (1 - s) + deriv Complex.Gammaℝ (1 - s) / Complex.Gammaℝ (1 - s))
    (deriv Complex.Gammaℝ s / Complex.Gammaℝ s)
  have ht2 := norm_add_le
    (deriv riemannZeta (1 - s) / riemannZeta (1 - s))
    (deriv Complex.Gammaℝ (1 - s) / Complex.Gammaℝ (1 - s))
  linarith

lemma integral_rpow_neg_three_halves_Icc_le_two {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in (1 : ℝ)..T, y ^ (-(3 / 2 : ℝ)) ≤ 2 := by
  have hder : ∀ y ∈ Set.uIcc (1 : ℝ) T,
      HasDerivAt (fun t : ℝ => -2 * t ^ (-(1 / 2 : ℝ))) (y ^ (-(3 / 2 : ℝ))) y := fun y hy => by
    rw [Set.uIcc_of_le hT] at hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * y ^ (-(1 / 2 : ℝ) - 1)) y := by
      simpa using (hasDerivAt_id y).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hy_pos.ne')
    refine (h1.const_mul (-2)).congr_deriv ?_
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have hcont : ContinuousOn (fun y : ℝ => y ^ (-(3 / 2 : ℝ))) (Set.uIcc 1 T) :=
    continuousOn_id.rpow_const fun y hy => Or.inl (by
      rw [Set.uIcc_of_le hT] at hy; dsimp only [id]; linarith [hy.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  simp only [Real.one_rpow]
  have hnn : 0 ≤ T ^ (-(1 / 2 : ℝ)) := by positivity
  linarith

private lemma integral_log_add_five_div_one_add_sq_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in -T..T, Real.log (5 + |y|) / (1 + y ^ 2) ≤ 20 := by
  have hlog_pt : ∀ y : ℝ, Real.log (5 + |y|) ≤ 2 + 2 * Real.sqrt |y| := fun y => by
    have h5 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      linarith
    have h1 : 5 + |y| ≤ 5 * (1 + |y|) := by linarith [abs_nonneg y]
    have h2 : Real.log (5 + |y|) ≤ Real.log 5 + Real.log (1 + |y|) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) h1
    have h3 : Real.log (1 + |y|) ≤ 2 * Real.sqrt |y| := by
      have hsq_pos : 0 < Real.sqrt (1 + |y|) := Real.sqrt_pos.mpr (by positivity)
      have hsq : Real.log (1 + |y|) = 2 * Real.log (Real.sqrt (1 + |y|)) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have hle1 := Real.log_le_sub_one_of_pos hsq_pos
      have hle2 : Real.sqrt (1 + |y|) ≤ 1 + Real.sqrt |y| := by
        have hsq_le : Real.sqrt (1 + |y|) ^ 2 ≤ (1 + Real.sqrt |y|) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith [Real.sq_sqrt (abs_nonneg y), Real.sqrt_nonneg |y|]
        exact le_of_sq_le_sq hsq_le (by positivity)
      linarith
    linarith
  have hden_ne : ∀ y : ℝ, (1 : ℝ) + y ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => (1 : ℝ) + y ^ 2) := continuous_const.add (continuous_pow 2)
  have hcont_lhs : Continuous (fun y : ℝ => Real.log (5 + |y|) / (1 + y ^ 2)) :=
    (Continuous.log (f := fun y : ℝ => 5 + |y|) (continuous_const.add continuous_abs)
      (fun y => by positivity)).div hcont_den hden_ne
  have hcont_rhs : Continuous (fun y : ℝ => (2 + 2 * Real.sqrt |y|) / (1 + y ^ 2)) :=
    (continuous_const.add (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs))).div
      hcont_den hden_ne
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) fun y _ =>
      div_le_div_of_nonneg_right (hlog_pt y) (by positivity)
  have hcont1 : Continuous (fun y : ℝ => (2 : ℝ) / (1 + y ^ 2)) := continuous_const.div hcont_den hden_ne
  have hcont2 : Continuous (fun y : ℝ => 2 * Real.sqrt |y| / (1 + y ^ 2)) :=
    (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)).div hcont_den hden_ne
  have hsplit_add : ∫ y : ℝ in -T..T, (2 + 2 * Real.sqrt |y|) / (1 + y ^ 2) =
      (∫ y : ℝ in -T..T, (2 : ℝ) / (1 + y ^ 2)) + ∫ y : ℝ in -T..T, 2 * Real.sqrt |y| / (1 + y ^ 2) := by
    rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have hint1 : ∫ y : ℝ in -T..T, (2 : ℝ) / (1 + y ^ 2) ≤ 2 * Real.pi := by
    have h := integral_inv_sq_add_le_pi_div (R := 1) (by norm_num) 0 T
    simp only [one_pow, sub_zero, div_one] at h
    have hmul : ∫ y : ℝ in -T..T, (2 : ℝ) / (1 + y ^ 2) = 2 * ∫ y : ℝ in -T..T, 1 / (1 + y ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    linarith
  have hint2 : ∫ y : ℝ in -T..T, 2 * Real.sqrt |y| / (1 + y ^ 2) ≤ 12 := by
    have hpos_int : ∫ y : ℝ in (0 : ℝ)..T, Real.sqrt y / (1 + y ^ 2) ≤ 3 := by
      have hcont_p : Continuous (fun y : ℝ => Real.sqrt y / (1 + y ^ 2)) :=
        Real.continuous_sqrt.div hcont_den hden_ne
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_p.intervalIntegrable 0 1) (hcont_p.intervalIntegrable 1 T)]
      have h01 : ∫ y : ℝ in (0 : ℝ)..1, Real.sqrt y / (1 + y ^ 2) ≤ 1 := by
        have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
          (hcont_p.intervalIntegrable 0 1) intervalIntegrable_const fun y hy => by
            have hsq : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hy.2
            exact (div_le_one (by positivity : 0 < 1 + y ^ 2)).mpr (by nlinarith [sq_nonneg y])
        simpa using h
      have h1T : ∫ y : ℝ in (1 : ℝ)..T, Real.sqrt y / (1 + y ^ 2) ≤ 2 := by
        have hrp := integral_rpow_neg_three_halves_Icc_le_two hT
        have hcont_r : ContinuousOn (fun y : ℝ => y ^ (-(3 / 2 : ℝ))) (Set.uIcc 1 T) :=
          continuousOn_id.rpow_const fun y hy => Or.inl (by
            rw [Set.uIcc_of_le hT] at hy; dsimp only [id]; linarith [hy.1])
        have h := intervalIntegral.integral_mono_on (μ := volume) hT
          (hcont_p.intervalIntegrable 1 T) hcont_r.intervalIntegrable fun y hy => by
            have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
            have hrw : Real.sqrt y / y ^ 2 = y ^ (-(3 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, show y ^ 2 = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hy_pos]
              congr 1; norm_num
            rw [← hrw]
            exact div_le_div_of_nonneg_left (Real.sqrt_nonneg y) (by positivity) (by linarith)
        linarith
      linarith
    have hsplit_sym : ∫ y : ℝ in -T..T, 2 * Real.sqrt |y| / (1 + y ^ 2) =
        (∫ y : ℝ in -T..(0 : ℝ), 2 * Real.sqrt |y| / (1 + y ^ 2)) +
        ∫ y : ℝ in (0 : ℝ)..T, 2 * Real.sqrt |y| / (1 + y ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont2.intervalIntegrable (-T) 0) (hcont2.intervalIntegrable 0 T)).symm
    have hneg_eq : ∫ y : ℝ in -T..(0 : ℝ), 2 * Real.sqrt |y| / (1 + y ^ 2) =
        ∫ y : ℝ in (0 : ℝ)..T, 2 * Real.sqrt |y| / (1 + y ^ 2) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
        (fun y : ℝ => 2 * Real.sqrt |y| / (1 + y ^ 2))
      simpa [abs_neg, neg_sq] using h.symm
    have hpos_eq : ∫ y : ℝ in (0 : ℝ)..T, 2 * Real.sqrt |y| / (1 + y ^ 2) =
        2 * ∫ y : ℝ in (0 : ℝ)..T, Real.sqrt y / (1 + y ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [abs_of_nonneg hy.1]; ring
    rw [hsplit_sym, hneg_eq, hpos_eq]; linarith
  have hpi : Real.pi < 4 := Real.pi_lt_four
  linarith

lemma left_edge_bound_ordQuad_LFunction {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {x T' : ℝ} (hx : 0 < x) (hT' : 1 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
        (-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      (Real.log (f : ℝ) + 70) * x ^ (-(1 / 4 : ℝ)) := by
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  have hpt : ∀ y ∈ Set.Icc (-T') T',
      ‖(-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (-(1 / 4 : ℝ)) *
          ((Real.log (f : ℝ) + 90) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := fun y _ => by
    rw [norm_mul, norm_neg, norm_ordQuadWeight hx]
    have hre : ((-1 / 4 : ℂ) + (y : ℂ) * I).re = -(1 / 4 : ℝ) := by simp; norm_num
    have him : ((-1 / 4 : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre]
    have hld := (norm_logDeriv_LFunction_neg_quarter_le ψ hprim hψ hPrimLine y).2
    have hm := norm_ordMellinQuad_le_of_re_ge (s := (-1 / 4 : ℂ) + (y : ℂ) * I) (by simp)
    rw [him] at hm
    have hmul := mul_le_mul hld hm (norm_nonneg _)
      (by have : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
          have : 0 ≤ Real.log (5 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
          linarith)
    calc ‖deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          (‖ordMellinQuad ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (-(1 / 4 : ℝ)))
        = (‖deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          ‖ordMellinQuad ((-1 / 4 : ℂ) + (y : ℂ) * I)‖) * x ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ ((Real.log (f : ℝ) + 90 + 5 * Real.log (5 + |y|)) * (1 / (1 + y ^ 2))) * x ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = x ^ (-(1 / 4 : ℝ)) *
          ((Real.log (f : ℝ) + 90) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := by ring
  have hden_ne : ∀ y : ℝ, (1 : ℝ) + y ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => (1 : ℝ) + y ^ 2) := continuous_const.add (continuous_pow 2)
  have hcont_rhs1 : Continuous (fun y : ℝ => (Real.log (f : ℝ) + 90) / (1 + y ^ 2)) :=
    continuous_const.div hcont_den hden_ne
  have hcont_rhs2 : Continuous (fun y : ℝ => 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) :=
    continuous_const.mul ((Continuous.log (f := fun y : ℝ => 5 + |y|)
      (continuous_const.add continuous_abs) (fun y => by positivity)).div hcont_den hden_ne)
  have hcont_lhs : Continuous (fun y : ℝ =>
      (-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (-1 / 4 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hL : Continuous (fun y : ℝ => DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      (DirichletCharacter.differentiable_LFunction hψ).continuous.comp hs
    have hdL : Continuous (fun y : ℝ => deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      ((DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn.comp_continuous
        hs (fun _ => Set.mem_univ _)
    have hw : Continuous (fun y : ℝ => ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (differentiableAt_ordQuadWeight hx (by simp; norm_num)).continuousAt.comp hs.continuousAt
    exact ((hdL.div hL fun y => (norm_logDeriv_LFunction_neg_quarter_le ψ hprim hψ hPrimLine y).1).neg).mul hw
  have hint_le : ‖∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y : ℝ in -T'..T', x ^ (-(1 / 4 : ℝ)) *
        ((Real.log (f : ℝ) + 90) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T' ≤ T')).trans ?_
    exact intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T' ≤ T')
      (hcont_lhs.norm.intervalIntegrable _ _)
      ((continuous_const.mul (hcont_rhs1.add hcont_rhs2)).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont_rhs1.intervalIntegrable _ _) (hcont_rhs2.intervalIntegrable _ _)] at hint_le
  have h1 : ∫ y : ℝ in -T'..T', (Real.log (f : ℝ) + 90) / (1 + y ^ 2) ≤ (Real.log (f : ℝ) + 90) * Real.pi := by
    have h := integral_inv_sq_add_le_pi_div (R := 1) (by norm_num) 0 T'
    simp only [one_pow, sub_zero, div_one] at h
    have heq : ∫ y : ℝ in -T'..T', (Real.log (f : ℝ) + 90) / (1 + y ^ 2) =
        (Real.log (f : ℝ) + 90) * ∫ y : ℝ in -T'..T', 1 / (1 + y ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [heq]
    have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
    exact mul_le_mul_of_nonneg_left h (by linarith)
  have h2 : ∫ y : ℝ in -T'..T', 5 * (Real.log (5 + |y|) / (1 + y ^ 2)) ≤ 100 := by
    rw [intervalIntegral.integral_const_mul]
    linarith [integral_log_add_five_div_one_add_sq_le hT']
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have h100_div : (100 : ℝ) / (2 * Real.pi) ≤ 20 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (x ^ (-(1 / 4 : ℝ)) * ((Real.log (f : ℝ) + 90) * Real.pi + 100)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
    _ = ((Real.log (f : ℝ) + 90) / 2 + 100 / (2 * Real.pi)) * x ^ (-(1 / 4 : ℝ)) := by
        field_simp [Real.pi_pos.ne']
    _ ≤ (Real.log (f : ℝ) + 70) * x ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma left_edge_bound_ordQuad_zeta
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x T' : ℝ} (hx : 0 < x) (hT' : 1 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
        (-(deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      70 * x ^ (-(1 / 4 : ℝ)) := by
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  have hpt : ∀ y ∈ Set.Icc (-T') T',
      ‖(-(deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (-(1 / 4 : ℝ)) *
          ((100 : ℝ) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := fun y _ => by
    rw [norm_mul, norm_neg, norm_ordQuadWeight hx]
    have hre : ((-1 / 4 : ℂ) + (y : ℂ) * I).re = -(1 / 4 : ℝ) := by simp; norm_num
    have him : ((-1 / 4 : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre]
    have hld := (norm_logDeriv_zeta_neg_quarter_le hRH y).2
    have hm := norm_ordMellinQuad_le_of_re_ge (s := (-1 / 4 : ℂ) + (y : ℂ) * I) (by simp)
    rw [him] at hm
    have hmul := mul_le_mul hld hm (norm_nonneg _)
      (by have : 0 ≤ Real.log (5 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y]); linarith)
    calc ‖deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          (‖ordMellinQuad ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (-(1 / 4 : ℝ)))
        = (‖deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          ‖ordMellinQuad ((-1 / 4 : ℂ) + (y : ℂ) * I)‖) * x ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ ((100 + 5 * Real.log (5 + |y|)) * (1 / (1 + y ^ 2))) * x ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = x ^ (-(1 / 4 : ℝ)) *
          ((100 : ℝ) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := by ring
  have hden_ne : ∀ y : ℝ, (1 : ℝ) + y ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => (1 : ℝ) + y ^ 2) := continuous_const.add (continuous_pow 2)
  have hcont_rhs1 : Continuous (fun y : ℝ => (100 : ℝ) / (1 + y ^ 2)) :=
    continuous_const.div hcont_den hden_ne
  have hcont_rhs2 : Continuous (fun y : ℝ => 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) :=
    continuous_const.mul ((Continuous.log (f := fun y : ℝ => 5 + |y|)
      (continuous_const.add continuous_abs) (fun y => by positivity)).div hcont_den hden_ne)
  have hcont_lhs : Continuous (fun y : ℝ =>
      (-(deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (-1 / 4 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hZ : Continuous (fun y : ℝ => riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (analyticOn_riemannZeta _ (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)).continuousAt.comp
          hs.continuousAt
    have hdZ : Continuous (fun y : ℝ => deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (analyticOn_riemannZeta _ (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)).deriv.continuousAt.comp
          hs.continuousAt
    have hw : Continuous (fun y : ℝ => ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (differentiableAt_ordQuadWeight hx (by simp; norm_num)).continuousAt.comp hs.continuousAt
    exact ((hdZ.div hZ fun y => (norm_logDeriv_zeta_neg_quarter_le hRH y).1).neg).mul hw
  have hint_le : ‖∫ y : ℝ in -T'..T',
      (-(deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y : ℝ in -T'..T', x ^ (-(1 / 4 : ℝ)) *
        ((100 : ℝ) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T' ≤ T')).trans ?_
    exact intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T' ≤ T')
      (hcont_lhs.norm.intervalIntegrable _ _)
      ((continuous_const.mul (hcont_rhs1.add hcont_rhs2)).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont_rhs1.intervalIntegrable _ _) (hcont_rhs2.intervalIntegrable _ _)] at hint_le
  have h1 : ∫ y : ℝ in -T'..T', (100 : ℝ) / (1 + y ^ 2) ≤ 100 * Real.pi := by
    have h := integral_inv_sq_add_le_pi_div (R := 1) (by norm_num) 0 T'
    simp only [one_pow, sub_zero, div_one] at h
    have heq : ∫ y : ℝ in -T'..T', (100 : ℝ) / (1 + y ^ 2) = 100 * ∫ y : ℝ in -T'..T', 1 / (1 + y ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    linarith
  have h2 : ∫ y : ℝ in -T'..T', 5 * (Real.log (5 + |y|) / (1 + y ^ 2)) ≤ 100 := by
    rw [intervalIntegral.integral_const_mul]
    linarith [integral_log_add_five_div_one_add_sq_le hT']
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have h100_div : (100 : ℝ) / (2 * Real.pi) ≤ 20 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (x ^ (-(1 / 4 : ℝ)) * (100 * Real.pi + 100)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
    _ = (50 + 100 / (2 * Real.pi)) * x ^ (-(1 / 4 : ℝ)) := by field_simp [Real.pi_pos.ne']; ring
    _ ≤ 70 * x ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma horizontal_LFunction_neg_quarter_bound {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {M : ℕ} (hM : 2 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s hs0 hs1 hz => hPrimLine f ψ hprim s hs0 hs1 hz
  obtain ⟨T', hT1, hT2, hhor⟩ := exists_good_shift_height_LFunction ψ hψ hLine (T := (M : ℝ)) (by exact_mod_cast hM)
  refine ⟨T', hT1, hT2, fun xr yr hxr1 hxr2 hyr => ?_⟩
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hlogM_ge1 : 1 ≤ Real.log (680 * ((M : ℝ) + 3)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith
  by_cases hxr_ge : 1 / 4 ≤ xr
  · obtain ⟨hne, hbd⟩ := hhor xr yr hxr_ge hxr2 hyr
    refine ⟨hne, hbd.trans ?_⟩
    nlinarith [sq_nonneg (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)))]
  · push Not at hxr_ge
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos (by linarith)
      · rw [abs_neg]; exact abs_of_pos (by linarith)
    have hz_ne0 : z ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0; simp [z] at this; rw [this] at hyr_abs; simp at hyr_abs; linarith
    have hf1 : f ≠ 1 := fun h1 => hψ (by subst h1; exact Subsingleton.elim _ _)
    have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ

    set w : ℂ := ((1 - xr : ℝ) : ℂ) + (yr : ℂ) * I
    have hw_conj : starRingEnd ℂ (1 - z) = w := by apply Complex.ext <;> simp [z, w]
    have hw_info := hhor (1 - xr) yr (by linarith) (by linarith) hyr
    have hL_1z_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - z) ≠ 0 := by
      rw [LFunction_inv_eq_conj ψ hψ (1 - z), hw_conj]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hw_info.1
    have hcomp_1z_ne : DirichletCharacter.completedLFunction ψ⁻¹ (1 - z) ≠ 0 := by
      intro h0
      have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - z) (Or.inr hf1)
      rw [h0, zero_div] at h1; exact hL_1z_ne h1
    have hcomp_z_ne : DirichletCharacter.completedLFunction ψ z ≠ 0 := by
      have hfe := hprim.completedLFunction_one_sub (1 - z)
      rw [show (1 : ℂ) - (1 - z) = z by ring] at hfe
      rw [hfe]
      have hfpow_ne : (f : ℂ) ^ ((1 - z) - 1 / 2) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]; exact fun h => (Nat.cast_ne_zero.mpr (NeZero.ne f)) h.1
      have hrne : DirichletCharacter.rootNumber ψ ≠ 0 := by
        have hcomp2 : DirichletCharacter.completedLFunction ψ 2 ≠ 0 := fun h0 => by
          have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine 2).mp h0).1; norm_num at this
        have hfe2 := hprim.completedLFunction_one_sub (-1 : ℂ)
        rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe2
        intro hr0; rw [hr0, mul_zero, zero_mul] at hfe2; exact hcomp2 hfe2
      exact mul_ne_zero (mul_ne_zero hfpow_ne hrne) hcomp_1z_ne
    have hg_z_ne : DirichletCharacter.gammaFactor ψ z ≠ 0 :=
      gammaFactor_ne_zero_of_re_ge_neg_half ψ (by simp [z]; linarith) hz_ne0
    have hL_z_ne : DirichletCharacter.LFunction ψ z ≠ 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ z (Or.inr hf1)]
      exact div_ne_zero hcomp_z_ne hg_z_ne
    refine ⟨hL_z_ne, ?_⟩
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hcomp_z_ne
    have hld_z := completedLFunction_logDeriv_eq_of_re_ge_neg_half ψ hψ (by simp [z]; linarith) hz_ne0 hL_z_ne
    have hld_1z := completedLFunction_logDeriv_eq_right' ψ⁻¹ hψinv (by simp [z]; linarith) hL_1z_ne
    have hsolve : deriv (DirichletCharacter.LFunction ψ) z / DirichletCharacter.LFunction ψ z =
        -((Real.log (f : ℝ) : ℂ) +
          deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z) +
          deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - z) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - z) +
          deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z) := by
      linear_combination -hfe - hld_z - hld_1z
    rw [hsolve, norm_neg]
    have h1 : ‖deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z)‖ ≤
        3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
      rw [logDeriv_LFunction_inv_eq_conj ψ hψ (1 - z), Complex.norm_conj, hw_conj]
      exact hw_info.2
    have h2 := norm_logDeriv_gammaFactor_le_log ψ⁻¹ (s := 1 - z) (by simp [z]; linarith)
    have h3 := norm_logDeriv_gammaFactor_neg_quarter_le ψ (s := z) (by simp [z]; linarith) (by simp [z]; linarith) hz_ne0
    have hns_1z : 2 + ‖1 - z‖ ≤ 680 * ((M : ℝ) + 3) := by
      have hn := Complex.norm_le_abs_re_add_abs_im (1 - z)
      have hr : |(1 - z).re| ≤ 5 / 4 := by simp [z]; rw [abs_le]; constructor <;> linarith
      have hi : |(1 - z).im| = T' := by simp [z, hyr_abs]
      linarith
    have hns_z : 5 + |z.im| ≤ 680 * ((M : ℝ) + 3) := by simp [z, hyr_abs]; linarith
    have hz_norm_ge2 : 2 ≤ ‖z‖ := by
      have := Complex.abs_im_le_norm z; simp [z, hyr_abs] at this; linarith
    have hinv_z : 1 / ‖z‖ ≤ 1 := by
      rw [div_le_one (norm_pos_iff.mpr hz_ne0)]; linarith
    have hlog2 := Real.log_le_log (by positivity) hns_1z
    have hlog3 := Real.log_le_log (by positivity) hns_z
    have hnorm_logf : ‖(Real.log (f : ℝ) : ℂ)‖ = Real.log (f : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn]
    set Lg : ℝ := Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))
    have hL1 : 1 ≤ Lg := by dsimp [Lg]; linarith
    have hL_le_sq : Lg ≤ Lg ^ 2 := by nlinarith
    have h1_le_sq : 1 ≤ Lg ^ 2 := by nlinarith
    have ht1 := norm_add_le
      ((Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z) +
        deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - z) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - z))
      (deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z)
    have ht2 := norm_add_le
      ((Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z))
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - z) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - z))
    have ht3 := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z))
    linarith

lemma horizontal_zeta_neg_quarter_bound
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {M : ℕ} (hM : 2 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 := by
  obtain ⟨T', hT1, hT2, hhor⟩ := exists_good_shift_height_zeta hRH (T := (M : ℝ)) (by exact_mod_cast hM)
  refine ⟨T', hT1, hT2, fun xr yr hxr1 hxr2 hyr => ?_⟩
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_ge1 : 1 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; nlinarith
  by_cases hxr_ge : 1 / 4 ≤ xr
  · obtain ⟨hne, hbd⟩ := hhor xr yr hxr_ge hxr2 hyr
    refine ⟨hne, hbd.trans ?_⟩
    nlinarith [sq_nonneg (Real.log (1440 * ((M : ℝ) + 3) ^ 2))]
  · push Not at hxr_ge
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos (by linarith)
      · rw [abs_neg]; exact abs_of_pos (by linarith)
    have hz_ne0 : z ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0; simp [z] at this; rw [this] at hyr_abs; simp at hyr_abs; linarith
    have hz_ne1 : z ≠ 1 := fun h1 => by
      have := congrArg Complex.im h1; simp [z] at this; rw [this] at hyr_abs; simp at hyr_abs; linarith
    have hyr_neg : (-yr = T' ∨ -yr = -T') := by
      rcases hyr with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg T')
    have h1z_eq : 1 - z = ((1 - xr : ℝ) : ℂ) + ((-yr : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [z]
    have h1z_info := hhor (1 - xr) (-yr) (by linarith) (by linarith) hyr_neg
    rw [← h1z_eq] at h1z_info
    have h1z_ne0 : 1 - z ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [z] at this; linarith
    have h1z_ne1 : 1 - z ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [z] at this; rw [this] at hyr_abs; simp at hyr_abs; linarith
    have hxi_1z_ne : xiZeta (1 - z) ≠ 0 := by
      rw [xiZeta_eq_mul_riemannZeta_of_ne_zero (by simp [z]; linarith) h1z_ne0 h1z_ne1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1z_ne0 (sub_ne_zero.mpr h1z_ne1))
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simp [z]; linarith))) h1z_info.1
    have hxi_z_ne : xiZeta z ≠ 0 := by rwa [xiZeta_one_sub] at hxi_1z_ne
    have hZ_z_ne : riemannZeta z ≠ 0 := fun h0 => by
      have h := xiZeta_eq_mul_riemannZeta_of_ne_zero (by simp [z]; linarith) hz_ne0 hz_ne1
      rw [h0, mul_zero] at h; exact hxi_z_ne h
    refine ⟨hZ_z_ne, ?_⟩
    have hfe := xiZeta_neg_logDeriv_eq_one_sub hxi_z_ne
    have hG_ne : Complex.Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_gt_neg_two (by simp [z]; linarith) hz_ne0
    have hld_z : deriv xiZeta z / xiZeta z =
        1 / z + 1 / (z - 1) + deriv Complex.Gammaℝ z / Complex.Gammaℝ z +
          deriv riemannZeta z / riemannZeta z := by
      have hopen : IsOpen (({w : ℂ | -2 < w.re} ∩ {w : ℂ | w ≠ 0}) ∩ {w : ℂ | w ≠ 1}) :=
        ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).inter isOpen_ne
      have hev : xiZeta =ᶠ[𝓝 z] fun w : ℂ => ((w * (w - 1)) * Complex.Gammaℝ w) * riemannZeta w := by
        filter_upwards [hopen.mem_nhds ⟨⟨by simp [z]; linarith, hz_ne0⟩, hz_ne1⟩] with w ⟨⟨hw, hw0⟩, hw1⟩
        simpa [mul_assoc] using xiZeta_eq_mul_riemannZeta_of_ne_zero hw hw0 hw1
      have hd_G : DifferentiableAt ℂ Complex.Gammaℝ z :=
        (analyticAt_Gammaℝ_of_re_gt_neg_two (by simp [z]; linarith) hz_ne0).differentiableAt
      have hd_Z : DifferentiableAt ℂ riemannZeta z := (analyticOn_riemannZeta z hz_ne1).differentiableAt
      have hd_id : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
      have hd_sub : DifferentiableAt ℂ (fun w : ℂ => w - 1) z := differentiableAt_id.sub_const (1 : ℂ)
      have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
      change logDeriv xiZeta z = _
      have h1 : logDeriv xiZeta z =
          logDeriv (fun w : ℂ => ((w * (w - 1)) * Complex.Gammaℝ w) * riemannZeta w) z := by
        simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
      rw [h1,
        logDeriv_fun_mul (f := fun w : ℂ => (w * (w - 1)) * Complex.Gammaℝ w) (g := riemannZeta)
          z (mul_ne_zero (mul_ne_zero hz_ne0 hz1_ne) hG_ne) hZ_z_ne ((hd_id.mul hd_sub).mul hd_G) hd_Z,
        logDeriv_fun_mul (f := fun w : ℂ => w * (w - 1)) (g := Complex.Gammaℝ)
          z (mul_ne_zero hz_ne0 hz1_ne) hG_ne (hd_id.mul hd_sub) hd_G,
        logDeriv_fun_mul (f := fun w : ℂ => w) (g := fun w : ℂ => w - 1)
          z hz_ne0 hz1_ne hd_id hd_sub]
      have hld_id : logDeriv (fun w : ℂ => w) z = 1 / z := by simp [logDeriv_apply]
      have hld_sub : logDeriv (fun w : ℂ => w - 1) z = 1 / (z - 1) := by
        rw [logDeriv_apply, deriv_sub_const, deriv_id'']
      rw [hld_id, hld_sub, logDeriv_apply, logDeriv_apply]
    have hld_1z := xiZeta_logDeriv_eq_right (s := 1 - z) (by simp [z]; linarith) h1z_ne1 h1z_info.1
    have hpoles_zero : (1 : ℂ) / z + 1 / (z - 1) + 1 / (1 - z) + 1 / ((1 - z) - 1) = 0 := by
      have h1 : (1 - z) - 1 = -z := by ring
      have h2 : 1 - z = -(z - 1) := by ring
      rw [h1, h2, div_neg, div_neg]; ring
    have hsolve : deriv riemannZeta z / riemannZeta z =
        -(deriv riemannZeta (1 - z) / riemannZeta (1 - z) +
          deriv Complex.Gammaℝ (1 - z) / Complex.Gammaℝ (1 - z) +
          deriv Complex.Gammaℝ z / Complex.Gammaℝ z) := by
      linear_combination -hfe - hld_z - hld_1z - hpoles_zero
    rw [hsolve, norm_neg]
    have h2 := norm_logDeriv_Gammaℝ_le_log (s := 1 - z) (by simp [z]; linarith)
    have h3 : ‖deriv Complex.Gammaℝ z / Complex.Gammaℝ z‖ ≤ 7 + (5 / 2 : ℝ) * Real.log (5 + T') := by
      rw [logDeriv_Gammaℝ_eq_add_two_sub (by simp [z]; linarith) hz_ne0]
      have hG2 := norm_logDeriv_Gammaℝ_le_log (s := z + 2) (by simp [z]; linarith)
      have hns2 : 2 + ‖z + 2‖ ≤ 5 + T' := by
        have hn := Complex.norm_le_abs_re_add_abs_im (z + 2)
        have hr : |(z + 2).re| ≤ 9 / 4 := by simp [z]; rw [abs_le]; constructor <;> linarith
        have hi : |(z + 2).im| = T' := by simp [z, hyr_abs]
        linarith
      have hlogG := Real.log_le_log (by positivity) hns2
      have hnz : 2 ≤ ‖z‖ := by
        have := Complex.abs_im_le_norm z; simp [z, hyr_abs] at this; linarith
      have hinv : ‖(1 : ℂ) / z‖ ≤ 1 := by
        rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr hz_ne0)]; linarith
      have htri := norm_sub_le (deriv Complex.Gammaℝ (z + 2) / Complex.Gammaℝ (z + 2)) (1 / z)
      linarith
    have hns_1z : 2 + ‖1 - z‖ ≤ 1440 * ((M : ℝ) + 3) ^ 2 := by
      have hn := Complex.norm_le_abs_re_add_abs_im (1 - z)
      have hr : |(1 - z).re| ≤ 5 / 4 := by simp [z]; rw [abs_le]; constructor <;> linarith
      have hi : |(1 - z).im| = T' := by simp [z, hyr_abs]
      nlinarith
    have hns_T : 5 + T' ≤ 1440 * ((M : ℝ) + 3) ^ 2 := by nlinarith
    have hlog2 := Real.log_le_log (by positivity) hns_1z
    have hlog3 := Real.log_le_log (by linarith : 0 < 5 + T') hns_T
    set Lg : ℝ := Real.log (1440 * ((M : ℝ) + 3) ^ 2)
    have hL_le_sq : Lg ≤ Lg ^ 2 := by nlinarith
    have h1_le_sq : 1 ≤ Lg ^ 2 := by nlinarith
    have ht1 := norm_add_le
      (deriv riemannZeta (1 - z) / riemannZeta (1 - z) + deriv Complex.Gammaℝ (1 - z) / Complex.Gammaℝ (1 - z))
      (deriv Complex.Gammaℝ z / Complex.Gammaℝ z)
    have ht2 := norm_add_le
      (deriv riemannZeta (1 - z) / riemannZeta (1 - z))
      (deriv Complex.Gammaℝ (1 - z) / Complex.Gammaℝ (1 - z))
    linarith

end

end BuchstabSwitchingK2.FiniteSlabs
