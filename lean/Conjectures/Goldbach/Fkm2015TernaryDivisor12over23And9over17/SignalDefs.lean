import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.RowDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpPhase

noncomputable section
namespace Dwork.FKM
open Dwork.Tau

/-- The Fourier transform of one projective row, with a second additive twist. -/
def signal {p c : ℕ} [Fact p.Prime] [NeZero c] (u l j : ZMod p) (x : ZMod c) (w : ℕ) : ℂ :=
  phase (-(x * (w : ZMod c))) *
    ∑ r : ZMod p, phase (-(r * (w : ZMod p))) * traceRow u l j r

end Dwork.FKM
