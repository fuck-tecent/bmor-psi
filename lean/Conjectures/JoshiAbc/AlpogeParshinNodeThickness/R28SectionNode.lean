import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28Lifted
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28DerivativeOpen
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28CriticalSquare

open AlgebraicGeometry CategoryTheory Algebra MvPolynomial
open scoped TensorProduct

namespace ParshinThickness
open Surface Critical

variable {A E S k : Type} [CommRing A] [CommRing E] [CommRing S] [Field k]
    [Algebra A S] [Algebra A E] [Algebra A k] [Algebra.Etale A E] [IsAlgClosed k]

private theorem tensorRightEtale :
    (Algebra.TensorProduct.includeRight : S →ₐ[A] E ⊗[A] S).Etale := by
  let b := Algebra.TensorProduct.comm A S E
  have eq : (Algebra.TensorProduct.includeRight (R := A) (A := E) (B := S)).toRingHom =
      b.toRingHom.comp (algebraMap S (S ⊗[A] E)) := by
    ext x
    change (1 : E) ⊗ₜ[A] x = b (x ⊗ₜ[A] (1 : E))
    simp [b]
  rw [show (Algebra.TensorProduct.includeRight : S →ₐ[A] E ⊗[A] S).Etale =
    RingHom.Etale (Algebra.TensorProduct.includeRight : S →ₐ[A] E ⊗[A] S).toRingHom from rfl, eq]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.mpr inferInstance)
    (.of_bijective b.bijective)

theorem liftedNode_of_section_square (u : Fin 2 → S) (he : (aeval (R := A) u).Etale)
    (f : S →ₐ[A] E) (e : E →ₐ[A] k) (F : S)
    (hsq : centered f F ∈ (RingHom.ker (retraction f).toRingHom)^2)
    (hu : FormallyUnramified A (S ⧸ criticalIdeal (coordinateDerivation u he 0) (coordinateDerivation u he 1) F))
    (q : PrimeSpectrum (S ⧸ Ideal.span {F}))
    (hq : ∀ s : S, Ideal.Quotient.mk _ s ∈ q.asIdeal ↔ e (f s)=0) :
    LiftedNode (R := A) (Spec.map (CommRingCat.ofHom (algebraMap A (S ⧸ Ideal.span {F})))) q := by
  have hs : Square.TensorDifferenceInSquare f F := by
    have H := congrArg AlgHom.toRingHom (retraction_restrictScalars f)
    change (retraction f).toRingHom = _ at H
    rw [H] at hsq
    exact hsq
  obtain ⟨t,ht,rem⟩ := tensor_square_on_open f u (etale_tensor_coordinates u he) F hs
  let T := Localization.Away t
  let g := (IsScalarTower.toAlgHom A (E ⊗[A] S) T).comp Algebra.TensorProduct.includeRight
  have hg : g.Etale := RingHom.Etale.stableUnderComposition _ _ tensorRightEtale
    (RingHom.etale_algebraMap.mpr inferInstance)
  let c := fun j => f (u j)
  let v := openTensorCoordinates u t c
  have hv := openTensorCoordinates_etale u he t c
  let := e.toRingHom.toAlgebra
  let φ : T →ₐ[E] k := (Algebra.ofId E k).comp (openSection (retraction f) t (ht ▸ isUnit_one))
  have val (s : S) : φ (g s) = e (f s) := by
    change e (openSection (retraction f) t (ht ▸ isUnit_one) (algebraMap (E ⊗[A] S) T (1 ⊗ₜ[A] s))) = _
    rw [openSection_algebraMap, retraction_tmul, one_mul]
  have remap (s : S) : intoAway t (centered f s) = g s - algebraMap E T (f s) := by
    rw [centered, map_sub]
    change _ - algebraMap (E ⊗[A] S) T (algebraMap E (E ⊗[A] S) (f s)) = _
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have hvj (j : Fin 2) : v j = g (u j) - algebraMap E T (c j) := rfl
  refine liftedNode_of_shifted_square g hg v hv F (f F) φ ?_ ?_ ?_ q ?_
  · rw [hvj 0, hvj 1]
    simpa only [remap,c] using rem
  · exact critical_quotient_on_translated_open u he F hu t c
  · intro j
    rw [hvj, map_sub, val, φ.commutes]
    exact sub_self _
  · intro s
    rw [val]
    exact hq s

end ParshinThickness
