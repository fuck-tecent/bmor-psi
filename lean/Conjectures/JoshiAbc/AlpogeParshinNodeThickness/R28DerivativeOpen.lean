import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28Coordinates
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28DerivativeQuotient

open Algebra MvPolynomial
open scoped TensorProduct

namespace ParshinThickness.Surface

variable {A S E : Type} [CommRing A] [CommRing S] [CommRing E] [Algebra A S] [Algebra A E]

noncomputable abbrev openTensorValue (t : E ⊗[A] S) (x : S) : Localization.Away t :=
  algebraMap (E ⊗[A] S) (Localization.Away t) (1 ⊗ₜ[A] x)

noncomputable abbrev openTensorCoordinates (u : Fin 2 → S) (t : E ⊗[A] S) (c : Fin 2 → E) :
    Fin 2 → Localization.Away t := fun j => openTensorValue t (u j) - algebraMap E _ (c j)

theorem openTensorCoordinates_etale (u : Fin 2 → S) (he : (aeval (R := A) u).Etale)
    (t : E ⊗[A] S) (c : Fin 2 → E) :
    (aeval (R := E) (openTensorCoordinates u t c)).Etale :=
  etale_translated_coordinates _ (etale_localized_coordinates _
    (etale_tensor_coordinates (E := E) _ he) t) c

noncomputable abbrev openTensorPartial (u : Fin 2 → S) (he : (aeval (R := A) u).Etale)
    (t : E ⊗[A] S) (c : Fin 2 → E) (l : Fin 2) :=
  coordinateDerivation _ (openTensorCoordinates_etale u he t c) l

theorem critical_quotient_on_translated_open (u : Fin 2 → S) (he : (aeval (R := A) u).Etale)
    (F : S) (hu : FormallyUnramified A
      (S ⧸ criticalIdeal (coordinateDerivation u he 0) (coordinateDerivation u he 1) F))
    (t : E ⊗[A] S) (c : Fin 2 → E) :
    FormallyUnramified E (Localization.Away t ⧸ criticalIdeal
      (openTensorPartial u he t c 0) (openTensorPartial u he t c 1) (openTensorValue t F)) := by
  let g := IsScalarTower.toAlgHom E (E ⊗[A] S) (Localization.Away t)
  have hg : g.FormallyUnramified := RingHom.formallyUnramified_algebraMap.mpr
    (FormallyUnramified.of_isLocalization (Submonoid.powers t))
  exact critical_unramified_after_tensor_and_shrink u he F hu g hg _ (openTensorCoordinates_etale u he t c)
    c (fun _ => rfl)

theorem model_critical_quotient_on_open {B : Type} [CommRing B] [Algebra A B] {n : ℕ}
    (P : Presentation A B (Fin (n+1+1)) (Fin (n+1))) (i : Fin (n+1))
    (a : Fin (n+1+1)) (j : Fin (n+1))
    (d : Derivation A B B)
    (hd : ∀ p, d (aeval P.val p) = aeval P.val (ParshinJacobian.determinant P.relation p))
    (hu : FormallyUnramified A (B ⧸ Ideal.span (Set.range d)))
    (t : E ⊗[A] LocalSurface P i a j) (c : Fin 2 → E) :
    let D := openTensorPartial _ (etale_planeCoords P i a j) t c
    FormallyUnramified E (Localization.Away t ⧸ criticalIdeal (D 0) (D 1)
      (openTensorValue t (localEquation P i a j))) :=
  critical_quotient_on_translated_open _ (etale_planeCoords P i a j) _
    (critical_quotient_unramified P i a j d hd hu) t c

end ParshinThickness.Surface
