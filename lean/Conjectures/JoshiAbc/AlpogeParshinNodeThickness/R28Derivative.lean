import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfaceUnramified

open Algebra MvPolynomial

namespace ParshinThickness.Surface

variable {A E S T : Type} [CommRing A] [CommRing E] [CommRing S] [CommRing T]
    [Algebra A E] [Algebra A S] [Algebra A T] [Algebra E T] [IsScalarTower A E T]

/-- An ambient derivation commutes with a changed-base derivation if it does
so on the two étale coordinates, even after shrinking the ambient algebra. -/
theorem derivative_map_of_coordinates (u : Fin 2 → S) (he : (aeval (R := A) u).Etale)
    (f : S →ₐ[A] T) (d : Derivation A S S) (e : Derivation E T T)
    (hc : ∀ j, f (d (u j)) = e (f (u j))) (x : S) : f (d x) = e (f x) := by
  let P := MvPolynomial (Fin 2) A
  let φ := aeval (R := A) u
  letI := f.toRingHom.toAlgebra
  letI := φ.toRingHom.toAlgebra
  letI := (f.comp φ).toRingHom.toAlgebra
  have : IsScalarTower A S T := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower A P S := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : IsScalarTower A P T := .of_algebraMap_eq' (f.comp φ).comp_algebraMap.symm
  have : IsScalarTower P S T := .of_algebraMap_eq' rfl
  have : Etale P S := he
  let D : Derivation A S T := (Algebra.linearMap S T).compDer d
  let D' : Derivation A S T := (e.restrictScalars A).compAlgebraMap S
  have eq : D = D' := by
    apply (ParshinNodeThickness.formallyEtale_bijective_restrict_derivations A P S T).1
    apply MvPolynomial.derivation_ext
    intro j
    change f (d (φ (X j))) = e (f (φ (X j)))
    simpa [φ] using hc j
  exact congrArg (fun D : Derivation A S T => D x) eq

/-- The two coordinate derivations commute with base change, also when
the target coordinates are translated by coefficients of the new base. -/
theorem coordinateDerivation_map (u : Fin 2 → S) (he : (aeval (R := A) u).Etale)
    (f : S →ₐ[A] T) (v : Fin 2 → T) (he' : (aeval (R := E) v).Etale)
    (c : Fin 2 → E) (h : ∀ j, v j = f (u j) - algebraMap E T (c j))
    (i : Fin 2) (x : S) :
    f (coordinateDerivation u he i x) = coordinateDerivation v he' i (f x) := by
  apply derivative_map_of_coordinates u he
  intro j
  have hh := coordinateDerivation_apply v he' i j
  rw [h j, map_sub, Derivation.map_algebraMap, sub_zero] at hh
  rw [coordinateDerivation_apply, hh]
  by_cases e : j = i <;> simp [Pi.single_apply, e, eq_comm]

theorem map_criticalIdeal_coordinates (u : Fin 2 → S) (he : (aeval (R := A) u).Etale)
    (f : S →ₐ[A] T) (v : Fin 2 → T) (he' : (aeval (R := E) v).Etale)
    (c : Fin 2 → E) (h : ∀ j, v j = f (u j) - algebraMap E T (c j)) (F : S) :
    (criticalIdeal (coordinateDerivation u he 0) (coordinateDerivation u he 1) F).map f.toRingHom =
      criticalIdeal (coordinateDerivation v he' 0) (coordinateDerivation v he' 1) (f F) := by
  simp only [criticalIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  change Ideal.span {f F, f (coordinateDerivation u he 0 F), f (coordinateDerivation u he 1 F)} = _
  rw [coordinateDerivation_map u he f v he' c h 0 F, coordinateDerivation_map u he f v he' c h 1 F]

end ParshinThickness.Surface
