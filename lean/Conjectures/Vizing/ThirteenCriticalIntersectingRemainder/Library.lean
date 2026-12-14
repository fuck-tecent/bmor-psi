import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint0
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint1
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint2
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint3
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint4
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint5
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint6
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint7
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint8
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint9
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint10
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint11
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Paint12

namespace Vizing13Inter

def library : List Code := bank0 ++ bank1 ++ bank2 ++ bank3 ++ bank4 ++ bank5 ++ bank6 ++ bank7 ++ bank8 ++ bank9 ++ bank10 ++ bank11 ++ bank12

theorem all_won : WonAll library :=
  ((((((((((((bankWon0.join bankWon1).join bankWon2).join bankWon3).join bankWon4).join bankWon5).join bankWon6).join bankWon7).join bankWon8).join bankWon9).join bankWon10).join bankWon11).join bankWon12)

end Vizing13Inter
