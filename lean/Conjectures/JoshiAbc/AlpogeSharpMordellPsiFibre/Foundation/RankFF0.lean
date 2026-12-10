import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankDefs
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFDefs

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FF0 at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem FF0 (hK : FFHyp k K) [CharZero k] :
    ∃ (_ : Algebra (RatFunc k) K) (_ : IsScalarTower k (RatFunc k) K), FFSetting k K := by
  obtain ⟨t, ht, hdt, hfin⟩ := hK.sep
  let L := IntermediateField.adjoin k {t}
  let e : RatFunc k ≃ₐ[k] L := RatFunc.algEquivOfTranscendental t ht
  let algL : Algebra (RatFunc k) L := e.toRingHom.toAlgebra
  let algK : Algebra (RatFunc k) K := ((algebraMap L K).comp e.toRingHom).toAlgebra
  have hsc : IsScalarTower k (RatFunc k) K := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change algebraMap k K c = (algebraMap L K) (e (algebraMap k (RatFunc k) c))
    rw [e.commutes]
    rfl
  have : IsScalarTower (RatFunc k) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (RatFunc k) L := by
    have := (e.toRingEquiv.finite)
    exact this
  have : Module.Finite (RatFunc k) K := Module.Finite.trans L K
  refine ⟨algK, hsc, ?_⟩
  have htt : tt k K = t := by
    change ((e RatFunc.X : L) : K) = t
    exact RatFunc.algEquivOfTranscendental_X t ht
  exact
    { charZero := inferInstance
      fin := inferInstance
      dt_ne := by rw [htt]; exact hdt
      const := hK.const
      local_gen := fun R hR => hK.local_gen R hR.1 hR.2 }

end

end PsiFibrePluriRank
