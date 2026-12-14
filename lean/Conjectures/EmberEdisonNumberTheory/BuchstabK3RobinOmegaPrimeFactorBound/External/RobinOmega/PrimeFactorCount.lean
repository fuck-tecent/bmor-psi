import Conjectures.EmberEdisonNumberTheory.BuchstabK3RobinOmegaPrimeFactorBound.External.RobinOmega.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK3RobinOmegaPrimeFactorBound.External.RobinOmega.Reduction
import Conjectures.EmberEdisonNumberTheory.BuchstabK3RobinOmegaPrimeFactorBound.External.RobinOmega.ChebyshevLower
import Conjectures.EmberEdisonNumberTheory.BuchstabK3RobinOmegaPrimeFactorBound.External.RobinOmega.Asymptotic
import Conjectures.EmberEdisonNumberTheory.BuchstabK3RobinOmegaPrimeFactorBound.External.RobinOmega.FiniteCheck

/-
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/External/RobinOmega/PrimeFactorCount.lean
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitching.External

theorem robin_primeCounting_lt_theta {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (Nat.primeCounting p : ℝ) <
      (1.3841 : ℝ) * Chebyshev.theta (p : ℝ) / Real.log (Chebyshev.theta (p : ℝ)) := by
  rcases lt_or_ge p 13000 with hp_lt | hp_ge
  · exact robin_primeCounting_lt_of_lt_13000 hp hp7 hp_lt
  · exact robin_primeCounting_lt_of_ge_13000 log_two_gt_nine_div_thirteen log_two_lt_25_div_36
      (fun _ hm => chebyshev_theta_ge_linear hm) hp_ge

theorem robinOmegaBound_holds : RobinOmegaBound :=
  robinOmegaBound_of_prime_theta_bound (fun _ hp hp7 => robin_primeCounting_lt_theta hp hp7)

theorem card_primeFactors_lt_omegaUpperFn {N : ℕ} (hN : 3 ≤ N) :
    (N.primeFactors.card : ℝ) < omegaUpperFn (N : ℝ) :=
  robinOmegaBound_holds N hN

end BuchstabSwitching.External
