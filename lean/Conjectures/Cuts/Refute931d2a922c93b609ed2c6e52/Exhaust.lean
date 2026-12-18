import Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52.Sieve
import Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52.Part0
import Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52.Part1
import Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52.Part2
import Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52.Part3
import Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52.Part4
import Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52.Part5
import Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52.Part6
import Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52.Part7

namespace PairedWin

def groups : List (List ℕ) := [ps00, ps01, ps02, ps03, ps04, ps05, ps06, ps07, ps08, ps09, ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23]

theorem misses : groups.any scan = false := by
  simp only [groups, List.any_cons, List.any_nil, Bool.false_or, pass00, pass01, pass02, pass03, pass04, pass05, pass06, pass07, pass08, pass09, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, pass20, pass21, pass22, pass23]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem cover : ((bits row divisors ||| bits (bits flag) groups) &&& zone) = zone := by rfl

end PairedWin
