import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylGoodDifferencesV1
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylPolynomialDegreeV1

open Finset
open scoped Classical

noncomputable section
namespace KcNpcShift

def polyNatWave (P : Polynomial ℝ) (ℓ : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 ℓ, KcNpc.eK (P.eval (n : ℝ))

theorem diffChild_initial (ℓ h : ℕ) :
    diffChild (Icc 1 ℓ) h = Icc 1 (ℓ - h) := by
  ext n
  simp only [diffChild, Finset.mem_filter, Finset.mem_Icc]
  omega

theorem poly_difference_wave (P : Polynomial ℝ) (ℓ h : ℕ) :
    phaseWave KcNpc.eK (diffChild (Icc 1 ℓ) h)
      (phaseDiff (fun n => P.eval (n : ℝ)) h) =
      polyNatWave (polyForwardDiff P (h : ℝ)) (ℓ - h) := by
  rw [diffChild_initial]
  unfold phaseWave polyNatWave
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  exact (polyForwardDiff_nat_eval P h n).symm

theorem many_good_polynomial_differences (P : Polynomial ℝ) (ℓ N : ℕ) (T : ℝ)
    (hℓ : ℓ ≤ N) (hT : 0 < T) (hN : 4 * T ^ 2 ≤ (N : ℝ))
    (hlarge : (N : ℝ) / T ≤ ‖polyNatWave P ℓ‖) :
    (N : ℝ) / (4 * T ^ 2) ≤
      (((Icc (1 : ℕ) N).filter (fun h : ℕ => (N : ℝ) / (8 * T ^ 2) ≤
        ‖polyNatWave (polyForwardDiff P (h : ℝ)) (ℓ - h)‖)).card : ℝ) := by
  have hA : Icc 1 ℓ ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hn1, hnℓ⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hn1, hnℓ.trans hℓ⟩
  have hlarge' : (N : ℝ) / T ≤
      ‖phaseWave KcNpc.eK (Icc 1 ℓ) (fun n => P.eval (n : ℝ) + 0 * (n : ℝ))‖ := by
    simpa only [zero_mul, add_zero, phaseWave, polyNatWave] using hlarge
  have hm := many_good_differences (Icc 1 ℓ) N (fun n => P.eval (n : ℝ)) 0 T
    hA hT hN hlarge'
  simpa only [poly_difference_wave] using hm

theorem taylor_nat_window (P : Polynomial ℝ) (u n : ℕ) :
    (Polynomial.taylor (u : ℝ) P).eval (n : ℝ) = P.eval ((u + n : ℕ) : ℝ) := by
  simp only [Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add]
  congr 1
  ring

theorem taylor_int_window (P : Polynomial ℝ) (u : ℤ) (n : ℕ) :
    (Polynomial.taylor (u : ℝ) P).eval (n : ℝ) =
      P.eval ((u + (n : ℤ) : ℤ) : ℝ) := by
  simp only [Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Int.cast_add, Int.cast_natCast]
  congr 1
  ring

end KcNpcShift
