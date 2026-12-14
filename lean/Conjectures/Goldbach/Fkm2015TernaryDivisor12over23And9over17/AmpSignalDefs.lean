import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpDefs

noncomputable section
namespace Dwork.FKM
open Dwork.Tau

/-- The row with an integral product frequency, before moving the sign into the phases. -/
def ampSignal {p : ℕ} [Fact p.Prime] (a : ZMod p) (i : AmpIndex) (w : ℤ) : ℂ :=
  letI : Fact i.1.val.Prime := ⟨i.1.property⟩
  phase (-(ampX p 1 i * (w : ZMod i.1.val))) *
    ∑ r : ZMod p, phase (-(r * (w : ZMod p))) *
      traceRow (ampU a 1 i) (i.2.1 : ZMod p) (ampJ p 1 i) r

end Dwork.FKM
