import Conjectures.LonelyRunner.CoreForbiddenOverlap.Numeric

namespace CoreOverlap

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem boxAt0 : (List.range' 0 2).all boxRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem boxAt2 : (List.range' 2 2).all boxRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem boxAt4 : (List.range' 4 2).all boxRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem boxAt6 : (List.range' 6 2).all boxRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem boxAt8 : (List.range' 8 2).all boxRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem boxAt10 : (List.range' 10 2).all boxRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem boxAt12 : (List.range' 12 2).all boxRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem boxAt14 : (List.range' 14 2).all boxRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem boxAt16 : (List.range' 16 2).all boxRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem boxAt18 : (List.range' 18 2).all boxRow = true := by
  decide +kernel

end CoreOverlap
