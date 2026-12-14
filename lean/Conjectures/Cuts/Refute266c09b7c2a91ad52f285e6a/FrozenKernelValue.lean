import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.AnnulusCompletion
import Mathlib.Tactic.Ring

open MeasureTheory AnalyticNumberTheory.AdditiveNumberTheory
open scoped Interval FourierTransform
namespace SignedArcs

theorem wholeWindowKernel_eq_fourier (X : ℝ) (n : ℤ) :
    wholeWindowKernel X n = 𝓕 (fun v => FrozenPeakWeight.Wfun v^2) ((n:ℝ)/X) := by
  unfold wholeWindowKernel
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  dsimp only
  rw [e_def,smul_eq_mul,mul_comm]
  congr 2
  push_cast
  ring

theorem winningWindowKernel (X : ℝ) (n : ℤ)
    (hw : (n:ℝ)/X ∈ Set.Icc (9/10:ℝ) (11/10)) :
    Real.exp (-7200)/10 ≤ (wholeWindowKernel X n).re := by
  rw [wholeWindowKernel_eq_fourier]
  exact FrozenPeakWeight.fourier_square_real_lower _ hw

end SignedArcs
