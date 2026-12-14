import Mathlib

namespace GroundTilt

/-- A positive tilt controls the coordinate spread of two minimizing states. -/
theorem finite_tilt {X : Type*} (K : Set X) (A coord : X → ℝ)
    (x y : X) (hx : x ∈ K) (hy : y ∈ K) (hxy : A y = A x)
    (s : ℝ) (hs : 0 < s)
    (hplus : BddBelow ((fun z => A z + s * coord z) '' K))
    (hminus : BddBelow ((fun z => A z + (-s) * coord z) '' K)) :
    coord y - coord x ≤ (2*A x -
        sInf ((fun z => A z + s * coord z) '' K) -
        sInf ((fun z => A z + (-s) * coord z) '' K))/s := by
  have hp := csInf_le hplus (Set.mem_image_of_mem (fun z => A z+s*coord z) hx)
  have hm := csInf_le hminus (Set.mem_image_of_mem (fun z => A z+(-s)*coord z) hy)
  rw [hxy] at hm
  apply (le_div_iff₀ hs).mpr
  linarith

end GroundTilt
