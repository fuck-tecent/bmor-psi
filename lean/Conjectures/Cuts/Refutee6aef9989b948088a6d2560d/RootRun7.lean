import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.FourSquares

namespace Ref939.Roots

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem range7 : tab.Blocks 7 968 211 := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

end Ref939.Roots
