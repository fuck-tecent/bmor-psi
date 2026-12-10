import Mathlib
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.TailsAndSieve
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.ChainAsymptotic

open Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.TailsAndSieve
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.ChainAsymptotic

theorem Conjectures.Goldbach.KcOmegaShift2ExpJ60 : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let H2 : ℕ → ℕ → ℝ := fun j x => 2 * C₂ * (x:ℝ) * (Real.log (Real.log (x:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (x:ℝ))^2)
    let pi2 : ℕ → ℕ → ℕ := fun j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p+2) = j)).card
    let pi2b : ℕ → ℕ → ℕ := fun j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (p+2) ∧ (p+2).primeFactors.card = j)).card
    ∀ j : ℕ, 60 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      (1 - Real.exp (-(j:ℝ)/40) - ε) * H2 j x ≤ (pi2b j x : ℝ) ∧ (pi2b j x : ℝ) ≤ (pi2 j x : ℝ) ∧
      (pi2 j x : ℝ) ≤ (1 + 3 * Real.exp (-(j:ℝ)/40) + ε) * H2 j x) := by
  classical
  dsimp only
  intro j hj ε hε
  obtain ⟨hgm_lo, hgm_hi⟩ := good_and_upper_margins hj
  obtain ⟨x₁, hx₁⟩ := pi2b_good_sep_asymptotic hj hε
  obtain ⟨x₂, hx₂⟩ := pi2_sub_good_sep_le hj hε
  refine ⟨max (max x₁ x₂) 16, fun x hx => ?_⟩
  have h1 : x₁ ≤ x := ((le_max_left x₁ x₂).trans (le_max_left _ _)).trans hx
  have h2 : x₂ ≤ x := ((le_max_right x₁ x₂).trans (le_max_left _ _)).trans hx
  have h16 : 16 ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hc, hgs_lo, hgs_hi⟩ := hx₁ x h1
  obtain ⟨_, hdiff_hi⟩ := hx₂ x h2
  have hH2_pos : 0 < H2 j x := H2_pos h16
  have hgs_le_pi2b : (pi2b_good_sep x (min (ε / (10000 * (j : ℝ) ^ 3)) (1 / 2000000)) j : ℝ) ≤
      (pi2b j x : ℝ) := by
    exact_mod_cast pi2b_good_sep_le_pi2b hc (by omega : 1 ≤ j)
  have hpi2b_le_pi2 : (pi2b j x : ℝ) ≤ (pi2 j x : ℝ) := by
    exact_mod_cast pi2b_le_pi2 j x
  have hpi2_eq : ((Finset.range (x + 1)).filter (fun p =>
      Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j)).card = pi2 j x := by
    unfold pi2; congr 1
  have hpi2b_eq : ((Finset.range (x + 1)).filter (fun p =>
      Nat.Prime p ∧ Squarefree (p + 2) ∧ (p + 2).primeFactors.card = j)).card = pi2b j x := by
    unfold pi2b; congr 1
  rw [hpi2_eq, hpi2b_eq]
  change (1 - Real.exp (-(j : ℝ) / 40) - ε) * H2 j x ≤ (pi2b j x : ℝ) ∧
    (pi2b j x : ℝ) ≤ (pi2 j x : ℝ) ∧
    (pi2 j x : ℝ) ≤ (1 + 3 * Real.exp (-(j : ℝ) / 40) + ε) * H2 j x
  refine ⟨?_, hpi2b_le_pi2, ?_⟩
  · have hcoef : 1 - Real.exp (-(j : ℝ) / 40) - ε ≤ goodMassR (j - 1) - ε / 4 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hH2_pos.le
    linarith
  · have hcoef : goodMassR (j - 1) + 4 * badMassR (j - 1) + 3 * ε / 4 ≤
        1 + 3 * Real.exp (-(j : ℝ) / 40) + ε := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hH2_pos.le
    linarith
