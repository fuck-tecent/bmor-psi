import Conjectures.LonelyRunner.CoreForbiddenOverlap.Numeric

namespace CoreOverlap

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem edgeAt0 : (List.range' 0 4).all edgeRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem edgeAt4 : (List.range' 4 4).all edgeRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem edgeAt8 : (List.range' 8 4).all edgeRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem edgeAt12 : (List.range' 12 4).all edgeRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem edgeAt16 : (List.range' 16 4).all edgeRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem edgeAt20 : (List.range' 20 4).all edgeRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem edgeAt24 : (List.range' 24 4).all edgeRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem edgeAt28 : (List.range' 28 4).all edgeRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem edgeAt32 : (List.range' 32 4).all edgeRow = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem edgeAt36 : (List.range' 36 4).all edgeRow = true := by
  decide +kernel

end CoreOverlap
