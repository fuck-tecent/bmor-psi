import Conjectures.Vizing.TwelveVertexRankFourAllPartners.SeedCatalog

section

namespace Vizing12

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem earlyEight0 : (aEarlyStart 0).flatMap (aStep 8 6) = aEarlyEnd 0 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem earlyEight1 : (aEarlyStart 1).flatMap (aStep 8 6) = aEarlyEnd 1 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem earlyEight2 : (aEarlyStart 2).flatMap (aStep 8 6) = aEarlyEnd 2 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem earlyEight3 : (aEarlyStart 3).flatMap (aStep 8 6) = aEarlyEnd 3 := by
  apply beq_iff_eq.mp
  decide +kernel

end Vizing12

end

section

namespace Vizing12

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem earlyEight4 : (aEarlyStart 4).flatMap (aStep 8 6) = aEarlyEnd 4 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem earlyEight5 : (aEarlyStart 5).flatMap (aStep 8 6) = aEarlyEnd 5 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem earlyEight6 : (aEarlyStart 6).flatMap (aStep 8 6) = aEarlyEnd 6 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem earlyEight7 : (aEarlyStart 7).flatMap (aStep 8 6) = aEarlyEnd 7 := by
  apply beq_iff_eq.mp
  decide +kernel

end Vizing12

end

section

namespace Vizing12

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem earlySeed8 : aLevel 8 6 = (List.range 8).flatMap aEarlyStart := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem earlyAll8 : (List.range 8).flatMap aEarlyEnd = (List.range 31).flatMap aSeedPart := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem earlyEight (i : ℕ) (hi : i < 8) : (aEarlyStart i).flatMap (aStep 8 6) = aEarlyEnd i := by
  interval_cases i
  · exact earlyEight0
  · exact earlyEight1
  · exact earlyEight2
  · exact earlyEight3
  · exact earlyEight4
  · exact earlyEight5
  · exact earlyEight6
  · exact earlyEight7

theorem seed8_split : aLevel 8 7 = (List.range 31).flatMap aSeedPart := by
  change (aLevel 8 6).flatMap (aStep 8 6) = _
  rw [earlySeed8,List.flatMap_assoc,← earlyAll8]
  apply List.flatMap_congr
  intro i hi
  exact earlyEight i (List.mem_range.mp hi)

end Vizing12

end
