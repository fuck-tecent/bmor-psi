import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K14

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K30 : links 4 5 deck405 deck406 41250 42625 :=
  checked (n := 2) (len := 1375) (base := 51067) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K31 : links 4 5 deck405 deck406 42625 43262 :=
  checked (n := 2) (len := 637) (base := 53149) (by decide) (by decide) (by decide +kernel)

theorem cov406 : Covered 4 6 deck406 :=
  cov405.push (((((((((((((((((((((((((((((((arc406K0.join arc406K1).join arc406K2).join arc406K3).join arc406K4).join arc406K5).join arc406K6).join arc406K7).join arc406K8).join arc406K9).join arc406K10).join arc406K11).join arc406K12).join arc406K13).join arc406K14).join arc406K15).join arc406K16).join arc406K17).join arc406K18).join arc406K19).join arc406K20).join arc406K21).join arc406K22).join arc406K23).join arc406K24).join arc406K25).join arc406K26).join arc406K27).join arc406K28).join arc406K29).join arc406K30).join arc406K31) (by decide)

end Vizing13Inter
