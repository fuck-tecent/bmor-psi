import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118Defs
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118Prime
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118TypeI
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118TypeII

/-!
# Shifted Proposition 11.8 (`prop118_shift_proof : Prop118Stmt`)

Top-level assembly combining the prime-power reduction (`blk118Prime_proof`),
the shifted Type II bilinear cancellation (`blk118TypeII_proof`), and
the shifted Type I asymptotic (`blk118TypeI_proof`).
-/

namespace KcSatheShift

noncomputable section

/-- **Shifted Proposition 11.8** for any fixed nonzero shift `b : ℤ` and 1-bounded weights `cs`. -/
theorem prop118_shift_proof : Prop118Stmt :=
  prop118_of_blocks blk118Prime_proof blk118TypeII_proof blk118TypeI_proof

end

end KcSatheShift
