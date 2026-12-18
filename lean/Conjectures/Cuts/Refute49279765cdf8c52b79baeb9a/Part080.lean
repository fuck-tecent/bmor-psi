import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part002
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part027
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part056
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part057
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part068
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part070
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part075
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part079

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

open Asymptotics Filter

theorem not_linear_asymptotic_of_intrinsic_step_descent
    (hdescent : PrimeUniformity.PrimeCramerStepDescent 4 PrimeUniformity.intrinsicPrimeTests) :
    ¬ ∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ => c * x) :=
  not_linear_asymptotic_of_prime_uniformity
    (PrimeUniformity.gowersUniformityEstimate_of_intrinsic_step_descent hdescent)

theorem not_linear_asymptotic_of_intrinsic_vertical_step_descent
    (hdescent : PrimeUniformity.NativePrimeVerticalStepDescent 4) :
    ¬ ∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ => c * x) :=
  not_linear_asymptotic_of_intrinsic_step_descent
    (PrimeUniformity.intrinsic_prime_step_descent_of_vertical hdescent)

theorem not_linear_asymptotic_of_intrinsic_rank_step_descent
    (hdescent : PrimeUniformity.NativePrimeRankStepDescent 4) :
    ¬ ∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ => c * x) :=
  not_linear_asymptotic_of_intrinsic_step_descent
    (PrimeUniformity.intrinsic_prime_step_descent_of_rank_step hdescent)

theorem not_linear_asymptotic_of_intrinsic_prepared_rank_step_descent
    (hdescent : PrimeUniformity.NativePrimePreparedRankStepDescent 4) :
    ¬ ∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ => c * x) :=
  not_linear_asymptotic_of_intrinsic_rank_step_descent
    (PrimeUniformity.intrinsic_prime_rank_step_descent_of_prepared hdescent)

theorem not_linear_asymptotic : ¬ ∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ => c * x) :=
  not_linear_asymptotic_of_intrinsic_step_descent
    (PrimeUniformity.intrinsic_prime_step_descent_of_prepared_branches
      (fun k _ => PrimeUniformity.intrinsic_prime_prepared_typeI_branch k)
      (fun k _ => PrimeUniformity.intrinsic_prime_prepared_typeII_branch k))

theorem erdos_1061 : ¬ OriginalQuestion :=
  fun h => not_linear_asymptotic (originalQuestion_iff.mp h)

end Jsp000881

end
