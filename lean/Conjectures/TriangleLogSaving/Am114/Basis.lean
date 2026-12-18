import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
namespace MEdge
open Finset Real MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def wing (L u : ℝ) : ℝ := max 0 (Real.exp (-|u-L|) - Real.exp (-L))
def band (x : ℝ) := Icc 1 ⌊x^2⌋₊
def coeff (x : ℝ) (n : ℕ) := Λ n * wing (Real.log x) (Real.log n) / Real.sqrt n
def diag (x : ℝ) : ℝ := ∑ n ∈ band x, coeff x n ^ 2
def wave (a t : ℝ) := Complex.exp (((a*t : ℝ):ℂ) * Complex.I)
def primes (x t : ℝ) : ℂ :=
  ∑ n ∈ band x, (coeff x n : ℂ) * wave (Real.log n) t
def mean (x T : ℝ) := ∫ t in Set.Icc (0:ℝ) T, ‖primes x t‖ ^ 2

theorem wing_cont (L : ℝ) : Continuous (wing L) := by unfold wing; fun_prop

theorem wing_out {L u : ℝ} (hu : u ≤ 0 ∨ 2*L ≤ u) : wing L u = 0 := by
  unfold wing
  apply max_eq_left
  rw [sub_nonpos, Real.exp_le_exp, neg_le_neg_iff]
  rcases hu with h|h
  · exact le_trans (by linarith) (neg_le_abs (u-L))
  · exact le_trans (by linarith) (le_abs_self (u-L))

theorem wing_in {L u : ℝ} (h : 0 ≤ u) (h' : u ≤ 2*L) :
    wing L u = Real.exp (-|u-L|) - Real.exp (-L) := by
  unfold wing
  apply max_eq_right
  rw [sub_nonneg, Real.exp_le_exp, neg_le_neg_iff, abs_le]
  constructor <;> linarith

theorem coeff_nonneg (x : ℝ) (n : ℕ) : 0 ≤ coeff x n :=
  div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_max_left _ _))
    (Real.sqrt_nonneg _)

theorem wave_norm (a t : ℝ) : ‖wave a t‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem primes_cont (x : ℝ) : Continuous (primes x) := by unfold primes wave; fun_prop

end
end MEdge
