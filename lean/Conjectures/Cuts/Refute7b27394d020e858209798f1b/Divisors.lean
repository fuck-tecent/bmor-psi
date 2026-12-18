import Mathlib
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Moduli00
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Moduli01
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Moduli02
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Moduli03
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Moduli04
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Moduli05

namespace GoldbachBoard

open Screen

def divisors : Screen := (join (join table00 (join table01 table02)) (join table03 (join table04 table05)))

theorem certify_divisors : divisors.valid = true := by
  unfold divisors
  simp only [Screen.valid, check00, check01, check02, check03, check04, check05, Bool.and_true]

end GoldbachBoard
