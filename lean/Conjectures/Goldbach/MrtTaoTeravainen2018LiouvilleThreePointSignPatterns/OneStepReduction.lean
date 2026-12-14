import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionCore
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModel

/-!
# One-Step Reduction: Orthogonality of `Λ - Λ_Q` to Bohr-Localized Locally Quadratic Phases

Thin wrapper combining `OneStepReductionCore.lambda_sub_lambdaQ_orthog_locQuad_core`
with `GrhRoughModel.grh_lambda_sub_lambdaQ_exp_sum`.
-/

namespace MrtTt2018

/-- Uniform orthogonality of `Λ - Λ_Q` on W-tricked progressions against Bohr-localized locally
quadratic phases (`LambdaSubLambdaQOrthogProp`). -/
theorem lambda_sub_lambdaQ_orthog_locQuad : LambdaSubLambdaQOrthogProp :=
  lambda_sub_lambdaQ_orthog_locQuad_core grh_lambda_sub_lambdaQ_exp_sum

end MrtTt2018
