import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Terminal
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Routing0
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Routing1
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Routing2

namespace Vizing13Inter


def vertexMap : Matrix := fun i j =>
  atC (((mapRows0 ++ mapRows1 ++ mapRows2)[i]?).getD []) j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem iso_check : finalTest deck411 vertexMap = true := by decide +kernel

theorem terminal_won (h : Covered 4 11 deck411)
    (G : SimpleGraph V) (hg : Good G) (hn : Normal G 4) : Transfer G :=
  final_sound h iso_check G hg hn

end Vizing13Inter
