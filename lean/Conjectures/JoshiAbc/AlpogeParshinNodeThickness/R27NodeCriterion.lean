import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27PlaneNode
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfaceHessian

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module

namespace ParshinThickness

private theorem expand_square {S : Type} [CommRing S] (x y z : S)
    (hz : z ∈ (Ideal.span ({x,y} : Set S))^2) :
    ∃ a b c : S, z = a*x^2 + b*x*y + c*y^2 := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro p hp t ht
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hp
    obtain ⟨d,e,rfl⟩ := Ideal.mem_span_pair.mp ht
    exact ⟨a*d,a*e+b*d,b*e, by ring⟩
  · rintro p t ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
    exact ⟨a+d,b+e,c+f,by ring⟩

/-- A square-ideal remainder and an unramified critical algebra suffice to
produce the specified node at the given geometric point, in all characteristics. -/
theorem node_of_unramified_critical_square
    {R S k : Type} [CommRing R] [CommRing S] [Algebra R S] [Field k] [IsAlgClosed k]
    [Algebra R k] [Algebra.Smooth R S] (φ : S →ₐ[R] k) (e : Basis (Fin 2) S Ω[S⁄R])
    (d₀ d₁ : Derivation R S S) (F x y : S) (h : R)
    (hsq : F - algebraMap R S h ∈ (Ideal.span ({x,y} : Set S))^2)
    (he₀ : D R S x = e 0) (he₁ : D R S y = e 1)
    (hx₀ : d₀ x=1) (hy₀ : d₀ y=0) (hx₁ : d₁ x=0) (hy₁ : d₁ y=1)
    [Algebra.FormallyUnramified R (S ⧸ Surface.criticalIdeal d₀ d₁ F)]
    (hx : φ x=0) (hy : φ y=0)
    (q : PrimeSpectrum (S ⧸ Ideal.span {F}))
    (hq : ∀ s : S, Ideal.Quotient.mk _ s ∈ q.asIdeal ↔ φ s=0) :
    Node (Spec.map (CommRingCat.ofHom (algebraMap R (S ⧸ Ideal.span {F})))) q (-h) := by
  obtain ⟨a,b,c,habc⟩ := expand_square x y _ hsq
  have hF : F = algebraMap R S h + (a*x^2 + b*x*y + c*y^2) := by linear_combination habc
  have hzero : φ F = 0 := (hq F).mp (by simp)
  have hd := Surface.quad_discriminant_ne_zero φ d₀ d₁ F x y a b c h
    (by simpa only [add_assoc] using hF) hx hy hzero hx₀ hy₀ hx₁ hy₁
  exact Plane.node_of_quadratic_expansion φ.toRingHom e F x y a b c h hF he₀ he₁ hx hy hd q hq

end ParshinThickness
