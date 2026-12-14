import Conjectures.Goldbach.Ogp00ElliottMoving.LiteratureInputs
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

-- Adapted from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667, Apache 2.0.
-- AllScalesEPSElliott.Community.MertensBridge with relocated dependencies and adjusted expressions for the proof bundle.

namespace AllScalesEPSElliott

open Finset Filter Real
open AnalyticNumberTheory.PrimeDistribution

noncomputable section

theorem proved_mertens_input : MertensInput := by
  refine ⟨meisselMertensConstant, 2 * mertensOneBound, by linarith [mertensOneBound_pos], ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have h := abs_mertens_two_sub_le hx
  unfold primeMass primesTo
  rwa [sub_add_eq_sub_sub] at h

end
end AllScalesEPSElliott
