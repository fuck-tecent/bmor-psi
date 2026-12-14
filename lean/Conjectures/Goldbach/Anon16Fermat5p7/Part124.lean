import Conjectures.Goldbach.Anon16Fermat5p7.Part121
import Conjectures.Goldbach.Anon16Fermat5p7.Part122
import Conjectures.Goldbach.Anon16Fermat5p7.Part123

namespace F57Half.CPole
open Polynomial COverlap CLocalTwo
open LocalTwo (B down)

theorem c7_affine : ∀ u v : ℚ, v^2=20*u^7+5 → u=1 := by
  apply affine_of_finite
  intro x z he hz
  by_contra hn
  obtain ⟨k,u,hk,hx,hu⟩ := dyadic_finite he hn
  refine no_finite_near (finiteI x z) (finiteGood x z) hk hx hu ?_ ?_
  · intro m t ht
    rw [map_ofNat]
    exact finiteDvd he m ht
  · intro m
    exact retarget (finite_lift he hz hx) Fast.seedApprox m

end F57Half.CPole
