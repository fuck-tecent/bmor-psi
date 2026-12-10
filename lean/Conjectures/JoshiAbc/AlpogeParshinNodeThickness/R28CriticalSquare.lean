import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28CriticalOpen

open Algebra MvPolynomial
open scoped TensorProduct
namespace ParshinThickness.Critical

variable {A E S T : Type} [CommRing A] [CommRing E] [CommRing S] [CommRing T]
  [Algebra E T] [Algebra A E] [Algebra A S]

theorem finitePresentation_of_coordinate_etale (u : Fin 2 → T) (hu : (aeval (R := E) u).Etale) :
    FinitePresentation E T := by
  let P := MvPolynomial (Fin 2) E
  let f := aeval (R := E) u
  let := f.toRingHom.toAlgebra
  have : IsScalarTower E P T := IsScalarTower.of_algebraMap_eq (R := E) (S := P) (A := T)
    (fun c => (f.commutes c).symm)
  have : Etale P T := hu
  exact FinitePresentation.trans E P T

theorem section_square_on_open (s : T →ₐ[E] E) (u : Fin 2 → T) (he : (aeval (R := E) u).Etale)
    (z : T) (hz : z ∈ (RingHom.ker s.toRingHom)^2) :
    ∃ t : T, s t = 1 ∧ intoAway t z ∈
      (Ideal.span {intoAway t (u 0 - algebraMap E T (s (u 0))),
        intoAway t (u 1 - algebraMap E T (s (u 1)))})^2 := by
  have : FinitePresentation E T := finitePresentation_of_coordinate_etale u he
  obtain ⟨t,ht,hm⟩ := Surface.section_ideal_on_principal_open u he.formallyUnramified s
  let l := intoAway t
  let c := fun k : Fin 2 => u k - algebraMap E T (s (u k))
  have hc : (Surface.sectionCoordinates s u).map l = Ideal.span {l (c 0), l (c 1)} := by
    rw [Surface.sectionCoordinates, Ideal.map_span, ← Set.range_comp]
    apply congrArg Ideal.span
    ext x
    constructor
    · rintro ⟨k,rfl⟩
      fin_cases k <;> simp [c]
    · rintro (h | h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  refine ⟨t,ht,?_⟩
  have hmem := Ideal.mem_map_of_mem l hz
  rw [Ideal.map_pow] at hmem
  change l z ∈ (Ideal.span {l (c 0), l (c 1)})^2
  rwa [← hc, ← hm]

theorem tensor_square_on_open (f : S →ₐ[A] E) (u : Fin 2 → S)
    (hu : (aeval (R := E) (fun k => (1 : E) ⊗ₜ[A] u k)).Etale)
    (F : S) (hF : Square.TensorDifferenceInSquare f F) :
    ∃ t : E ⊗[A] S, retraction f t = 1 ∧
      intoAway t (centered f F) ∈ (Ideal.span {intoAway t (centered f (u 0)), intoAway t (centered f (u 1))})^2 := by
  obtain ⟨t,ht,hm⟩ := section_square_on_open (retraction f) _ hu (centered f F) (centered_mem_square _ _ hF)
  refine ⟨t,ht,?_⟩
  simpa only [retraction_tmul, one_mul, centered, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self_apply] using hm

end ParshinThickness.Critical
