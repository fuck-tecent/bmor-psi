import Mathlib

/-!
# The exceptional octic

The equation is written as in the plane octic statements of the project
by Alpöge and collaborators. The congruence argument below is specific to
the unramified integer case. The first argument of the quartic is also
(x + y)^2 - 4*(x*y + z*w), which makes the parity calculation symmetric.
-/

namespace Goldbach.Boundary

open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R]

def quartic (m p t : R) : R :=
  m^4 - p*t*(5248*m^2 + 81920*m*(p+t) + 262144*(p^2+t^2) + 192512*p*t)

def plane (x y z w : R) := quartic ((x-y)^2-4*(z*w)) (x*y) (z*w)

def special (x y z w : R) : Prop :=
  plane x y z w = 0 ∨ plane x z y w = 0 ∨ plane x w z y = 0

theorem plane_sym (x y z w : R) :
    plane x y z w = quartic ((x+y)^2-4*(x*y+z*w)) (x*y) (z*w) := by
  unfold plane
  rw [show (x-y)^2-4*(z*w)=(x+y)^2-4*(x*y+z*w) by ring]

theorem plane_hom (x y z w u : R) :
    plane (u*x) (u*y) (u*z) (u*w) = u^8 * plane x y z w := by
  have h₁ : (u*x-u*y)^2-4*(u*z*(u*w)) = u^2*((x-y)^2-4*(z*w)) := by ring
  unfold plane
  rw [h₁,show u*x*(u*y)=u^2*(x*y) by ring,show u*z*(u*w)=u^2*(z*w) by ring]
  unfold quartic
  ring

theorem special_hom {x y z w : R} (h : special x y z w) (u : R) :
    special (u*x) (u*y) (u*z) (u*w) := by
  unfold special
  rw [plane_hom,plane_hom,plane_hom]
  rcases h with h|h|h
  · exact .inl (by rw [h,mul_zero])
  · exact .inr (.inl (by rw [h,mul_zero]))
  · exact .inr (.inr (by rw [h,mul_zero]))

end
end Goldbach.Boundary
