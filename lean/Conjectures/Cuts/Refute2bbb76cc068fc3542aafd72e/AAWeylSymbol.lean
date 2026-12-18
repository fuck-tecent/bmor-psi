import Mathlib.Algebra.MvPolynomial.Basic
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAWeylPresentation

-- Derived from itpplasma/algebraic-analysis, Apache-2.0, revision 22b3946.

namespace AlgebraicAnalysis.Weyl

abbrev SymbolRing (k : Type*) [CommRing k] (n : ℕ) :=
  MvPolynomial (PhaseVar n) k

def fibreWeight {n : ℕ} : PhaseVar n → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

end AlgebraicAnalysis.Weyl
