import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part033
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part054
import Conjectures.EmberEdisonNumberTheory.OaiJacobsthalMain.Jacobsthal.Sieve.LargeModulusSiegelWalfisz

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open Filter
open OAI.Erdos970.Erdos970Dependency.SiegelWalfisz (cubeHeight residuePsi residuePsi_exponential)

theorem upstream_uniformPrimePrefix : UniformPrimePrefixEstimate := by
  refine UniformPrimePrefixEstimate.of_real_range ?_
  obtain ⟨c, C, hc, _, hC, h⟩ := residuePsi_exponential
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [h] with Y hY
  intro q _ a ha hq
  simpa only [cubeHeight, residuePsi, ArithmeticFunction.vonMangoldt.residueClass,
    Set.indicator_apply, Set.mem_ofPred_eq] using hY q a ha hq

end PrimeUniformity

end

section
namespace PrimeUniformity

theorem gowersUniformityEstimate_of_intrinsic_step_descent
    (hdescent : PrimeCramerStepDescent 4 intrinsicPrimeTests) :
    GowersUniformityEstimate 5 1280 :=
  gowersUniformityEstimate_of_intrinsic_prime_descent upstream_uniformPrimePrefix hdescent

end PrimeUniformity

end
