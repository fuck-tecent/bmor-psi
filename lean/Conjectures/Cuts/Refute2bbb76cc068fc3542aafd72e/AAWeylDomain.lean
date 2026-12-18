import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAFiltrationSymbolDomain
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAWeylBernsteinSymbol

-- Derived from itpplasma/algebraic-analysis, Apache-2.0, revision 22b3946.

namespace AlgebraicAnalysis.Weyl

variable (k : Type*) [Field k] (n : ℕ)

theorem noZeroDivisors : NoZeroDivisors (WeylAlg k n) :=
  (BernsteinSymbol.symbol k n).noZeroDivisors

instance isDomain : IsDomain (WeylAlg k n) :=
  (BernsteinSymbol.symbol k n).isDomain (MvPolynomial.isWeightedHomogeneous_one k _)

end AlgebraicAnalysis.Weyl
