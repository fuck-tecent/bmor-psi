import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.CriticalPolynomialEnergy
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.DirichletLFunctions.CharacterPolynomialSquares
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DivisorProblems.DivisorPowerMeans

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.DirichletLFunctions.CriticalPolynomialFourth (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Complex Finset
open LixiangAnalyticNumberTheory.DirichletSeries LixiangAnalyticNumberTheory.DivisorProblems

namespace LixiangAnalyticNumberTheory.DirichletLFunctions

theorem fixed_modulus_length_cost_le {q : ℕ} [NeZero q] (N : ℕ) :
    (q.totient : ℝ)*(1+(N : ℝ)/q) ≤ q+N := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  calc
    _ ≤ (q : ℝ)*(1+(N : ℝ)/q) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (by positivity)
    _ = _ := by field_simp

theorem critical_polynomial_fourth_energy {q N : ℕ} [NeZero q] (a : ℕ → ℂ)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 N) {s : ℂ} (hs : s.re = 1/2) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n*χ n*(n : ℂ)^(-s)‖^4) ≤
      q.totient*(1+((N^2 : ℕ) : ℝ)/q)*∑ n ∈ Icc 1 (N^2), ‖factorPairWeight S a n‖^2/(n : ℝ) := by
  have he (χ : DirichletCharacter ℂ q) :
      ‖∑ n ∈ S, a n*χ n*(n : ℂ)^(-s)‖^4 =
      ‖dirichletPoly (fun n => factorPairWeight S a n * χ n) (N^2) s‖^2 := by
    rw [show (4 : ℕ)=2*2 by decide, pow_mul, ← norm_pow, weighted_characterPolynomial_square χ a S hS]
    rfl
  simp_rw [he]
  exact critical_polynomial_energy _ _ hs

theorem bounded_critical_polynomial_fourth {q N : ℕ} [NeZero q] (a : ℕ → ℂ)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 N) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1) {s : ℂ} (hs : s.re = 1/2) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n*χ n*(n : ℂ)^(-s)‖^4) ≤
      ((q : ℝ)+((N^2 : ℕ) : ℝ))*(1+Real.log ((N^2 : ℕ) : ℝ))^4 := by
  apply (critical_polynomial_fourth_energy a hS hs).trans
  apply mul_le_mul (fixed_modulus_length_cost_le _) _ (sum_nonneg fun _ _ => by positivity) (by positivity)
  apply le_trans _ (sum_card_divisors_pow_div_le 2 (N^2))
  apply sum_le_sum
  intro n hn
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_factorPairWeight_le ha (mem_Icc.mp hn).1) 2)
    (Nat.cast_nonneg _)

end LixiangAnalyticNumberTheory.DirichletLFunctions
