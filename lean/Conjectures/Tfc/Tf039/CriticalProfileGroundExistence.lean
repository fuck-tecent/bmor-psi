import Conjectures.Tfc.Tf039.CriticalProfileOwnPMinimum
import Conjectures.Tfc.Tf039.CriticalProfilePhysicalNormalization

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Original critical finite-alpha ground existence, without an oracle

F042 / TF029, complete original Section 1 at EVERY N>=1,p>1,q=2p and
0<alpha<min(N,N(p-1)). The original physical equation, own-P membership,
sharp quotient and optimal moment ratio are constructed by the actual
density optimizer chain. The proved all-real own-P minimum then supplies
the literal original GroundState predicate. No ground, Euler equation,
compactness, radial optimizer or minimum is a premise of this theorem.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- Original finite-alpha nonvacuity at EVERY fixed parameter in the full
source interval. Competitors in the ground predicate are all real original
L2/intersection-L2p own-P functions, without a sign or radial restriction. -/
theorem original_critical_ground_exists {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hap : alpha < (N : ℝ) * (p - 1)) :
    ∃ u : Profile N, IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u := by
  obtain ⟨u, hsolution, hP, hQ, hopt⟩ :=
    exists_sharp_physical_solution hN hp ha haN hap
  have hparams := criticalParameters_isAdmissible hN hp ha haN hap
  exact ⟨u, hparams, hsolution, hP,
    critical_minimizes_of_sharp_quotient hN hp ha haN hap hP hQ hopt⟩

end TfcTf000.CriticalProfile
