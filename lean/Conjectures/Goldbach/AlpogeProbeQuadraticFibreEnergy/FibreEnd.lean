import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreSix
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreBounds
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Pairs
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Frames
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Diagonal
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Multiplicity
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.SumRays

noncomputable section
namespace ProbeSieve
open Filter

theorem fibre_end (hr : RayBound) :
    ∀ᶠ N : ℕ in atTop, ((quad N).card:ℝ) * Real.log (N:ℝ)^3 ≤ (N:ℝ)^2 := by
  filter_upwards [sum_rays hr, pair_bound upper,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 20000)] with N hp hm hl
  refine fibre_bounds hl (Nat.cast_nonneg _) hp hm ?_
  have h : (quad N).card ≤ 128 * (params N).card + 64 * (pairs N).card^2 := by
    have h₁ := diagonal N
    have h₂ := multiplicity N
    have h₃ := frames N
    omega
  exact_mod_cast h

end ProbeSieve
