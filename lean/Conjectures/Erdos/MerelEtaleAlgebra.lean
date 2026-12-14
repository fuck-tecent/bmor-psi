import Mathlib.RingTheory.TotallySplit
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions


theorem Conjectures.Erdos.MerelEtaleAlgebra : (by
  classical
  exact
    ∀ (F A : Type) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
      [Module.Finite F A] [Algebra.Etale F A],
    Set.encard (Set.univ : Set (A →ₐ[F] F)) = (Module.finrank F A : ENat)) := by
  classical
  intro F A _ _ _ _ _ _
  have : IsArtinianRing A := isArtinian_of_tower F inferInstance
  let := Fintype.ofFinite (PrimeSpectrum A)
  let e := Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum F A
  let s := Algebra.FormallyEtale.equivPiOfIsSepClosed F A
  rw [Set.encard_univ, ENat.card_congr e, s.toLinearEquiv.finrank_eq,
    Module.finrank_pi, ENat.card_eq_coe_fintype_card]
