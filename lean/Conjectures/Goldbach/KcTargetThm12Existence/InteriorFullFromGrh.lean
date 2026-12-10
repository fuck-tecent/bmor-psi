import Conjectures.Goldbach.KcTargetThm12Existence.InteriorBoxBridge
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorMertensAdapter
import Conjectures.Goldbach.KcTargetThm12Existence.KcMertensOfRh
import Conjectures.Goldbach.KcTargetThm12Existence.KcTargetLem169VaughanIdentityCutoffs
import Conjectures.Goldbach.GrhProgressionError

namespace KcSieveInterior

/-- For local checking, the two root theorems supplied by `Main` are explicit
parameters. The analytic hypotheses remaining are the normalized box bounds. -/
theorem frozen_of_grh_and_interior_boxes (hGRH : Goldbach.GRH) (hRh : RiemannHypothesis)
    (hboxes : EventualSevenBoxes) : FrozenExistence := by
  have hMertens : ZeroFree → MertensBand :=
    mertensBand_of_short (Conjectures.Goldbach.kc_mertens_of_rh hRh)
  have hVaughan (ζ : ℝ) (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) : VaughanPartition ζ :=
    fun N hN hEven F hF => Conjectures.Goldbach.KcTargetLem169VaughanIdentityCutoffs ζ hζ₀ hζ₁ N hN hEven F hF
  exact frozen_of_typeII_inputs (Conjectures.Goldbach.GrhProgressionError hGRH)
    hMertens hVaughan (eventualSevenTypeII_of_boxes hMertens hboxes)

end KcSieveInterior
