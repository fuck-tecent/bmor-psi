import Conjectures.Vizing.TwelveVertexRankFourAllPartners.SeedCatalog

section

namespace Vizing12

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven0 : finishA 7 6 (aSevenStart 0) = aSevenEnd 0 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven1 : finishA 7 6 (aSevenStart 1) = aSevenEnd 1 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven2 : finishA 7 6 (aSevenStart 2) = aSevenEnd 2 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven3 : finishA 7 6 (aSevenStart 3) = aSevenEnd 3 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven4 : finishA 7 6 (aSevenStart 4) = aSevenEnd 4 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven5 : finishA 7 6 (aSevenStart 5) = aSevenEnd 5 := by
  apply beq_iff_eq.mp
  decide +kernel

end Vizing12

end

section

namespace Vizing12

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven6 : finishA 7 6 (aSevenStart 6) = aSevenEnd 6 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven7 : finishA 7 6 (aSevenStart 7) = aSevenEnd 7 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven8 : finishA 7 6 (aSevenStart 8) = aSevenEnd 8 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven9 : finishA 7 6 (aSevenStart 9) = aSevenEnd 9 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven10 : finishA 7 6 (aSevenStart 10) = aSevenEnd 10 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven11 : finishA 7 6 (aSevenStart 11) = aSevenEnd 11 := by
  apply beq_iff_eq.mp
  decide +kernel

end Vizing12

end

section

namespace Vizing12

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven12 : finishA 7 6 (aSevenStart 12) = aSevenEnd 12 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven13 : finishA 7 6 (aSevenStart 13) = aSevenEnd 13 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem finishSeven14 : finishA 7 6 (aSevenStart 14) = aSevenEnd 14 := by
  apply beq_iff_eq.mp
  decide +kernel

end Vizing12

end

section

namespace Vizing12

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem seed7 : aLevel 7 6 = (List.range 15).flatMap aSevenStart := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem finishSeven (i : ℕ) (hi : i < 15) : finishA 7 6 (aSevenStart i) = aSevenEnd i := by
  interval_cases i
  · exact finishSeven0
  · exact finishSeven1
  · exact finishSeven2
  · exact finishSeven3
  · exact finishSeven4
  · exact finishSeven5
  · exact finishSeven6
  · exact finishSeven7
  · exact finishSeven8
  · exact finishSeven9
  · exact finishSeven10
  · exact finishSeven11
  · exact finishSeven12
  · exact finishSeven13
  · exact finishSeven14

theorem aCodes7_eq_parts : aCodes 7 = (List.range 15).flatMap aSevenEnd := by
  change finishA 7 6 (aLevel 7 6) = _
  rw [seed7,finishA_flatMap]
  apply List.flatMap_congr
  intro i hi
  exact finishSeven i (List.mem_range.mp hi)

theorem codes7 :
    aSort 28 (aCodes 7) = aSort 28 (aTable 7 ++ (orderFailures 7).map OrderFailure.code) := by
  rw [aCodes7_eq_parts]
  exact codeParts7


end Vizing12

end
