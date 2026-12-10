import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28Derivative
import Mathlib.RingTheory.TensorProduct.Quotient

open Algebra MvPolynomial
open scoped TensorProduct

namespace ParshinThickness.Surface

variable {A E S T : Type} [CommRing A] [CommRing E] [CommRing S] [CommRing T]
    [Algebra A E] [Algebra A S] [Algebra A T] [Algebra E T] [IsScalarTower A E T]

/-- A formally unramified quotient over A stays formally unramified over E
after arbitrary scalar extension and then any formally unramified morphism. -/
theorem unramified_after_tensor_and_shrink (I : Ideal S) (hu : FormallyUnramified A (S ⧸ I))
    (g : (E ⊗[A] S) →ₐ[E] T) (hg : g.FormallyUnramified) :
    FormallyUnramified E (T ⧸ I.map (((g.restrictScalars A).comp
      Algebra.TensorProduct.includeRight).toRingHom)) := by
  let inc : S →ₐ[A] E ⊗[A] S := Algebra.TensorProduct.includeRight
  let J := I.map inc.toRingHom
  have hu' : FormallyUnramified E ((E ⊗[A] S) ⧸ J) :=
    FormallyUnramified.of_equiv (Algebra.TensorProduct.tensorQuotientEquiv (R := A) E S E I)
  have he : I.map (((g.restrictScalars A).comp inc).toRingHom) = J.map g.toRingHom :=
    (Ideal.map_map inc.toRingHom g.toRingHom).symm
  change FormallyUnramified E (T ⧸ I.map (((g.restrictScalars A).comp inc).toRingHom))
  rw [he]
  exact unramified_after_extension g hg J _ le_rfl hu'

theorem critical_unramified_after_tensor_and_shrink (u : Fin 2 → S) (he : (aeval (R := A) u).Etale)
    (F : S) (hu : FormallyUnramified A
      (S ⧸ criticalIdeal (coordinateDerivation u he 0) (coordinateDerivation u he 1) F))
    (g : (E ⊗[A] S) →ₐ[E] T) (hg : g.FormallyUnramified)
    (v : Fin 2 → T) (he' : (aeval (R := E) v).Etale) (c : Fin 2 → E)
    (h : ∀ i, v i = g (1 ⊗ₜ[A] u i) - algebraMap E T (c i)) :
    FormallyUnramified E (T ⧸ criticalIdeal
      (coordinateDerivation v he' 0) (coordinateDerivation v he' 1) (g (1 ⊗ₜ[A] F))) := by
  let f := (g.restrictScalars A).comp (Algebra.TensorProduct.includeRight (A := E) (R := A) (B := S))
  have hm := map_criticalIdeal_coordinates u he f v he' c h F
  change FormallyUnramified E (T ⧸ criticalIdeal
    (coordinateDerivation v he' 0) (coordinateDerivation v he' 1) (f F))
  rw [← hm]
  exact unramified_after_tensor_and_shrink _ hu g hg

theorem local_critical_unramified_after_tensor_and_shrink {B : Type} [CommRing B] [Algebra A B]
    {n : ℕ} (P : Presentation A B (Fin (n+1+1)) (Fin (n+1))) (i : Fin (n+1))
    (a : Fin (n+1+1)) (j : Fin (n+1))
    (d : Derivation A B B)
    (hd : ∀ p, d (aeval P.val p) = aeval P.val (ParshinJacobian.determinant P.relation p))
    (hu : FormallyUnramified A (B ⧸ Ideal.span (Set.range d)))
    (g : (E ⊗[A] LocalSurface P i a j) →ₐ[E] T) (hg : g.FormallyUnramified)
    (v : Fin 2 → T) (he' : (aeval (R := E) v).Etale) (c : Fin 2 → E)
    (h : ∀ l, v l = g (1 ⊗ₜ[A] planeCoords P i a j l) - algebraMap E T (c l)) :
    FormallyUnramified E (T ⧸ criticalIdeal
      (coordinateDerivation v he' 0) (coordinateDerivation v he' 1)
      (g (1 ⊗ₜ[A] localEquation P i a j))) :=
  critical_unramified_after_tensor_and_shrink _ (etale_planeCoords P i a j) _
    (critical_quotient_unramified P i a j d hd hu) g hg v he' c h

end ParshinThickness.Surface
