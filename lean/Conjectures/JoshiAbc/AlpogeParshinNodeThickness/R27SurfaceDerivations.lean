import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfacePlane
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Crit26EtaleDerivations

open Algebra MvPolynomial

namespace ParshinThickness.Surface

theorem exists_coordinate_derivation {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (x : Fin 2 → S) (he : (aeval (R := A) x).Etale) (i : Fin 2) :
    ∃ d : Derivation A S S, ∀ j, d (x j) = (Pi.single i 1 : Fin 2 → S) j := by
  let φ := aeval (R := A) x
  letI := φ.toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin 2) A) S := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Etale (MvPolynomial (Fin 2) A) S := he
  obtain ⟨d,hd⟩ := (ParshinNodeThickness.formallyEtale_bijective_restrict_derivations
    A (MvPolynomial (Fin 2) A) S S).2 (mkDerivation A (Pi.single i 1))
  refine ⟨d, fun j => ?_⟩
  have eq := congrArg (fun D : Derivation A (MvPolynomial (Fin 2) A) S => D (X j)) hd
  change d (φ (X j)) = _ at eq
  simpa [φ, MvPolynomial.mkDerivation_X] using eq

noncomputable def coordinateDerivation {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (u : Fin 2 → S) (he : (aeval (R := A) u).Etale) (l : Fin 2) : Derivation A S S :=
  (exists_coordinate_derivation u he l).choose

@[simp] theorem coordinateDerivation_apply {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (u : Fin 2 → S) (he : (aeval (R := A) u).Etale) (l j : Fin 2) :
    coordinateDerivation u he l (u j) = (Pi.single l 1 : Fin 2 → S) j :=
  (exists_coordinate_derivation u he l).choose_spec j

end ParshinThickness.Surface
