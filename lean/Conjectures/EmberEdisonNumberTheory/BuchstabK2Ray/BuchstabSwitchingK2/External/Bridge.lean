import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.FiniteVerification.SmallEven
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.CharacterSums.DirichletGRH
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.LargeSieve.MultiplicativeLargeSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.MultiplicativeBounds.SlabSieveEnclosure
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.LinearSieve.AsymptoticRayEnclosure

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/External/Bridge.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.External

structure RayExternalPremisesK2 : Prop where
  ray_enclosure : AsymptoticRayEnclosurePremiseK2

structure ExternalPremisesK2 : Prop where
  small_even : SmallEvenPremise
  slab_gap_enclosure : LowDecadeGapPremiseK2
  ray_enclosure : AsymptoticRayEnclosurePremiseK2

theorem ExternalPremisesK2.toRay (hExt : ExternalPremisesK2) : RayExternalPremisesK2 :=
  ⟨hExt.ray_enclosure⟩

theorem ExternalPremisesK2.ofSlabChain
    (hSmall : SmallEvenPremise)
    (hchain :
      BuchstabSwitchingK2.checkSlabChain
        (4 * 10 ^ 18) BuchstabSwitchingK2.asymptoticCert.X_LS BuchstabSwitchingK2.allSlabs = true)
    (hSlab : SlabSieveEnclosurePremiseK2)
    (hRay : AsymptoticRayEnclosurePremiseK2) :
    ExternalPremisesK2 where
  small_even := hSmall
  slab_gap_enclosure := lowDecadeGapPremiseK2_of_slabChain hchain hSlab
  ray_enclosure := hRay

end BuchstabSwitchingK2.External
