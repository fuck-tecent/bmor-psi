import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q23Terminal
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeEnvelope
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q13Powers
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11Scalar
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Knots13

noncomputable section
namespace AP3361.Q13Terminal

open PrimeCyclic PrimeGeometry PrimeMomentCache PrimeTerminal
open PrimeMoments (Rows)
open PrimeLayers (width)

private def inputs (c : ℕ) (hc : c < size 13) : Family 13 (res 13 c) :=
  family
    (fromLayer Q13Powers.allowed hc (by decide)
      (Q13Scalar.small 1 (by decide) (by decide)) Q13Powers.layer1)
    (fromLayer Q13Powers.allowed hc (by decide)
      (Q13Scalar.small 2 (by decide) (by decide)) Q13Powers.layer2)
    (fromLayer Q13Powers.allowed hc (by decide)
      (Q13Scalar.small 3 (by decide) (by decide)) Q13Powers.layer3)
    (fromLayer Q13Powers.allowed hc (by decide)
      (Q13Scalar.small 4 (by decide) (by decide)) Q13Powers.layer4)
    (fromLayer Q13Powers.allowed hc (by decide)
      (Q13Scalar.small 5 (by decide) (by decide)) Q13Powers.layer5)
    (fromLayer Q13Powers.allowed hc (by decide)
      (Q13Scalar.small 6 (by decide) (by decide)) Q13Powers.layer6)
    (fromLayer Q13Powers.allowed hc (by decide)
      (Q13Scalar.small 7 (by decide) (by decide)) Q13Powers.layer7)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo0 : Threshold 13 0 314298 Knots13.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi0 : Threshold 13 0 314298 Knots13.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

private def rows0 (c : ℕ) (hc : c < size 13) :
    Rows 13 (res 13 c) (width 13) (64*0) 314298 :=
  let f := inputs c hc
  f.run (d := 19) (f.start (s := 64*0) (by decide)) (by decide) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem run (c : ℕ) (hc : c < size 13)
    (ok0 : cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true)
    : Interval 13 (res 13 c) 0 (cellCount 13) := by
  have p0 := certify_cached (b := 0) Q13Powers.allowed Knots13.valid (rows0 c hc)
    (by decide) (by decide) (by decide) lo0 hi0 ok0
  exact p0


private theorem both (c : ℕ) (hc : c < size 13)
    (hl : JoinedRows.lower (inputs c hc) 314298 19 lo0.val = true)
    (hu : JoinedRows.upper (inputs c hc) 314298 19 hi0.val = true) :
    cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true :=
  JoinedRows.both (inputs c hc) (by decide) (by decide) hl hu

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done0 : PLift (Interval 13 (res 13 0) 0 (cellCount 13)) :=
  ⟨run 0 (by decide) (both 0 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Interval 13 (res 13 1) 0 (cellCount 13)) :=
  ⟨run 1 (by decide) (both 1 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Interval 13 (res 13 2) 0 (cellCount 13)) :=
  ⟨run 2 (by decide) (both 2 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Interval 13 (res 13 3) 0 (cellCount 13)) :=
  ⟨run 3 (by decide) (both 3 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done4 : PLift (Interval 13 (res 13 4) 0 (cellCount 13)) :=
  ⟨run 4 (by decide) (both 4 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done5 : PLift (Interval 13 (res 13 5) 0 (cellCount 13)) :=
  ⟨run 5 (by decide) (both 5 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done6 : PLift (Interval 13 (res 13 6) 0 (cellCount 13)) :=
  ⟨run 6 (by decide) (both 6 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done7 : PLift (Interval 13 (res 13 7) 0 (cellCount 13)) :=
  ⟨run 7 (by decide) (both 7 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done8 : PLift (Interval 13 (res 13 8) 0 (cellCount 13)) :=
  ⟨run 8 (by decide) (both 8 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done9 : PLift (Interval 13 (res 13 9) 0 (cellCount 13)) :=
  ⟨run 9 (by decide) (both 9 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done10 : PLift (Interval 13 (res 13 10) 0 (cellCount 13)) :=
  ⟨run 10 (by decide) (both 10 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done11 : PLift (Interval 13 (res 13 11) 0 (cellCount 13)) :=
  ⟨run 11 (by decide) (both 11 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem complete : All 13 := by
  intro c hc
  change c < 12 at hc
  interval_cases c
  · exact done0.down
  · exact done1.down
  · exact done2.down
  · exact done3.down
  · exact done4.down
  · exact done5.down
  · exact done6.down
  · exact done7.down
  · exact done8.down
  · exact done9.down
  · exact done10.down
  · exact done11.down

end AP3361.Q13Terminal
end
