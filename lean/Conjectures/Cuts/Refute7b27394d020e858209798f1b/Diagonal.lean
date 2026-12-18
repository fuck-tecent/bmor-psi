import Mathlib
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Path00
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Path01
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Path02
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Path03

namespace GoldbachBoard

theorem diagonal : segment 13679709952 393216 10922 786329 4293918749 5904 :=
  (segment_join (segment_join longPath00 longPath01 (by unfold down cell; dsimp only; decide +kernel)) (segment_join longPath02 longPath03 (by unfold down cell; dsimp only; decide +kernel)) (by unfold down cell; dsimp only; decide +kernel))

end GoldbachBoard
