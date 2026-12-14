import Conjectures.Goldbach.FctCube8.P10

/- C31Exact7 -/
section Bundled_C31Exact7

namespace FctCube8.C31.Test
open FctCube8.Bruin03.Cross Code

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
noncomputable def a7 : Coordinates Twelve := coded form7
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
noncomputable def i7 : Twelve := Form.coded ⟨-8,-4,-8,8,4,8,8,-8,-4,-8,-4,-8⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem good7 : Good a7 i7 1 := by
  unfold Good Coordinates.On Pencil.Valid Pencil.Fiber Pencil.Root
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem discr7_code :
    discriminant a7.pencil a7.γ =
      target7 b₀ t₀ (W7 b₀ t₀ w₀) ((a7.γ*a7.pencil.D^2)^2) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem root7_code : (W7 b₀ t₀ w₀)^2=D7 b₀ t₀ := by decide +kernel

end FctCube8.C31.Test

end Bundled_C31Exact7
