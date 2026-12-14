import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Line
import Conjectures.Goldbach.BealValuationHeight.Assembly
import Conjectures.Goldbach.BealValuationHeight.Obstruction
import Conjectures.Goldbach.BealValuationHeight.Transport
import Conjectures.Goldbach.BealValuationHeight.Heights

/- OpenAI, Effective abc and exceptional hypersurfaces for higher sums,
Theorem A. Adaptation of OAI.NumberTheory.ABC.Effective.OneTarget and
OAI.NumberTheory.ABC.Effective.Main for v4.36.0. Apache License 2.0.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
The qualitative source is imported from the verified B01 package.
Scale inequalities are supplied as ordinary mathematical proofs and
integer certificates with all comparisons checked by the kernel. -/

namespace OAI.NumberTheory.ABC.ValuationEffective

theorem one_target : Criterion :=
  Assembly.criterion_of_transport Fold.simultaneous_transport Price.obstruction

theorem log_radical_bound : LogRadicalBound :=
  Rational.log_radical_bound_of_nonvanishing Line.nonvanishing one_target

end OAI.NumberTheory.ABC.ValuationEffective
