import Conjectures.Goldbach.FctCube8.P10

/- C31Exact9 -/
section Bundled_C31Exact9

namespace FctCube8.C31.Test
open FctCube8.Bruin03.Cross Code

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
noncomputable def a9 : Coordinates Twelve := coded form9
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
noncomputable def i9 : Twelve := Form.coded ⟨-16,4,-4,-8,-4,-20,-8,-16,-8,-40,-20,-16⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem good9 : Good a9 i9 9 := by
  unfold Good Coordinates.On Pencil.Valid Pencil.Fiber Pencil.Root
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem discr9_code :
    discriminant a9.pencil a9.γ =
      target9 b₀ t₀ (W9 b₀ t₀ w₀) ((a9.γ*a9.pencil.D^2)^2) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem root9_code : (W9 b₀ t₀ w₀)^2=D9 b₀ t₀ := by decide +kernel

end FctCube8.C31.Test

end Bundled_C31Exact9
