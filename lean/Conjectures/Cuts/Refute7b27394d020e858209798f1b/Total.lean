import Mathlib
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Wheel
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count000
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count001
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count002
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count003
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count004
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count005
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count006
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count007
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count008
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count009
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count010
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count011
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count012
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count013
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count014
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count015
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count016
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count017
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count018
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count019
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count020
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count021
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count022
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count023
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count024
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count025
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count026
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count027
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count028
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count029
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count030
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count031
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count032
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count033
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count034
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count035
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count036
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count037
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count038
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count039
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count040
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count041
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count042
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count043
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count044
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count045
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count046
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Count047

namespace GoldbachBoard

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 4096 in
theorem whole : Span 0 5005 11585942 :=
  (concat_span (concat_span (concat_span (concat_span (concat_span start_span (concat_span bound000 bound001)) (concat_span bound002 (concat_span bound003 bound004))) (concat_span (concat_span bound005 (concat_span bound006 bound007)) (concat_span bound008 (concat_span bound009 bound010)))) (concat_span (concat_span (concat_span bound011 (concat_span bound012 bound013)) (concat_span bound014 (concat_span bound015 bound016))) (concat_span (concat_span bound017 (concat_span bound018 bound019)) (concat_span bound020 (concat_span bound021 bound022))))) (concat_span (concat_span (concat_span (concat_span bound023 (concat_span bound024 bound025)) (concat_span bound026 (concat_span bound027 bound028))) (concat_span (concat_span bound029 (concat_span bound030 bound031)) (concat_span bound032 (concat_span bound033 bound034)))) (concat_span (concat_span (concat_span bound035 (concat_span bound036 bound037)) (concat_span bound038 (concat_span bound039 bound040))) (concat_span (concat_span bound041 (concat_span bound042 bound043)) (concat_span (concat_span bound044 bound045) (concat_span bound046 bound047))))))

theorem lit_bound : (board 13679709952 393216 10922).card ≤ 11605964 :=
  board_cap whole

end GoldbachBoard
