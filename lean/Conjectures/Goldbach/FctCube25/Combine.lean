import Conjectures.Goldbach.FctCube25.DegreeSix
import Conjectures.Goldbach.FctCube25.PGlobal
import Conjectures.Goldbach.FctCube25.Small

namespace CubeTwentyFive

/-- Above the finite range, one of two height bounds applies.
    Both bounds are invariant under changing the signs of the odd powers. -/
theorem bound_of_local (loc : ∀ a b c : ℤ, Core a b c → Price.LocalInput b c)
    {x y z : ℕ} (h : Input x y z) : max (y^3) (z^25) ≤ 2^734 := by
  by_cases hz : max (y^3) (z^25) ≤ 2*z^25
  · exact large_z h hz
  obtain ⟨b,c,hb,hc,k⟩ := normalize h
  have hy : Price.M b c ≤ 2*b.natAbs^3 := by
    unfold Price.M
    rw [hb, hc]
    omega
  have HH := Price.large_y k hy (loc _ _ _ k)
  rwa [Price.M, hb, hc] at HH

theorem complete (loc : ∀ a b c : ℤ, Core a b c → Price.LocalInput b c)
    {x y z : ℕ} (h : Input x y z) : False := by
  obtain ⟨b,c,hb,hc,k⟩ := normalize h
  apply no_small k
  rw [hb,hc]
  exact bound_of_local loc h

end CubeTwentyFive
