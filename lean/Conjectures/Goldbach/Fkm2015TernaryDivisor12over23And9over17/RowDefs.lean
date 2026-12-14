import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.CorrelationDefs

noncomputable section
namespace Dwork.FKM

/-- The projective row, omitting the zero argument and the pole. -/
def traceRow {p : ℕ} [Fact p.Prime] (u l j r : ZMod p) : ℂ :=
  if r = 0 ∨ l - j*r = 0 then 0 else kl (u*r/(l-j*r))

end Dwork.FKM
