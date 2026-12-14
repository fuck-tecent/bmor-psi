import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeEnvelope
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q17Powers
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q17Scalar
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Knots17

noncomputable section
namespace AP3361.Q17Terminal

open PrimeCyclic PrimeGeometry PrimeMomentCache PrimeTerminal
open PrimeMoments (Rows)
open PrimeLayers (width)

private def inputs (c : ℕ) (hc : c < size 17) : Family 17 (res 17 c) :=
  family
    (fromLayer Q17Powers.allowed hc (by decide)
      (Q17Scalar.small 1 (by decide) (by decide)) Q17Powers.layer1)
    (fromLayer Q17Powers.allowed hc (by decide)
      (Q17Scalar.small 2 (by decide) (by decide)) Q17Powers.layer2)
    (fromLayer Q17Powers.allowed hc (by decide)
      (Q17Scalar.small 3 (by decide) (by decide)) Q17Powers.layer3)
    (fromLayer Q17Powers.allowed hc (by decide)
      (Q17Scalar.small 4 (by decide) (by decide)) Q17Powers.layer4)
    (fromLayer Q17Powers.allowed hc (by decide)
      (Q17Scalar.small 5 (by decide) (by decide)) Q17Powers.layer5)
    (fromLayer Q17Powers.allowed hc (by decide)
      (Q17Scalar.small 6 (by decide) (by decide)) Q17Powers.layer6)
    (fromLayer Q17Powers.allowed hc (by decide)
      (Q17Scalar.small 7 (by decide) (by decide)) Q17Powers.layer7)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo0 : Threshold 17 0 157149 Knots17.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi0 : Threshold 17 0 157149 Knots17.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

private def rows0 (c : ℕ) (hc : c < size 17) :
    Rows 17 (res 17 c) (width 17) (64*0) 157149 :=
  let f := inputs c hc
  f.run (d := 18) (f.start (s := 64*0) (by decide)) (by decide) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem run (c : ℕ) (hc : c < size 17)
    (ok0 : cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true)
    : Interval 17 (res 17 c) 0 (cellCount 17) := by
  have p0 := certify_cached (b := 0) Q17Powers.allowed Knots17.valid (rows0 c hc)
    (by decide) (by decide) (by decide) lo0 hi0 ok0
  exact p0


private theorem both (c : ℕ) (hc : c < size 17)
    (hl : JoinedRows.lower (inputs c hc) 157149 18 lo0.val = true)
    (hu : JoinedRows.upper (inputs c hc) 157149 18 hi0.val = true) :
    cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true :=
  JoinedRows.both (inputs c hc) (by decide) (by decide) hl hu

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done0 : PLift (Interval 17 (res 17 0) 0 (cellCount 17)) :=
  ⟨run 0 (by decide) (both 0 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Interval 17 (res 17 1) 0 (cellCount 17)) :=
  ⟨run 1 (by decide) (both 1 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Interval 17 (res 17 2) 0 (cellCount 17)) :=
  ⟨run 2 (by decide) (both 2 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Interval 17 (res 17 3) 0 (cellCount 17)) :=
  ⟨run 3 (by decide) (both 3 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done4 : PLift (Interval 17 (res 17 4) 0 (cellCount 17)) :=
  ⟨run 4 (by decide) (both 4 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done5 : PLift (Interval 17 (res 17 5) 0 (cellCount 17)) :=
  ⟨run 5 (by decide) (both 5 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done6 : PLift (Interval 17 (res 17 6) 0 (cellCount 17)) :=
  ⟨run 6 (by decide) (both 6 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done7 : PLift (Interval 17 (res 17 7) 0 (cellCount 17)) :=
  ⟨run 7 (by decide) (both 7 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done8 : PLift (Interval 17 (res 17 8) 0 (cellCount 17)) :=
  ⟨run 8 (by decide) (both 8 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done9 : PLift (Interval 17 (res 17 9) 0 (cellCount 17)) :=
  ⟨run 9 (by decide) (both 9 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done10 : PLift (Interval 17 (res 17 10) 0 (cellCount 17)) :=
  ⟨run 10 (by decide) (both 10 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done11 : PLift (Interval 17 (res 17 11) 0 (cellCount 17)) :=
  ⟨run 11 (by decide) (both 11 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done12 : PLift (Interval 17 (res 17 12) 0 (cellCount 17)) :=
  ⟨run 12 (by decide) (both 12 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done13 : PLift (Interval 17 (res 17 13) 0 (cellCount 17)) :=
  ⟨run 13 (by decide) (both 13 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done14 : PLift (Interval 17 (res 17 14) 0 (cellCount 17)) :=
  ⟨run 14 (by decide) (both 14 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done15 : PLift (Interval 17 (res 17 15) 0 (cellCount 17)) :=
  ⟨run 15 (by decide) (both 15 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem complete : All 17 := by
  intro c hc
  change c < 16 at hc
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
  · exact done12.down
  · exact done13.down
  · exact done14.down
  · exact done15.down

end AP3361.Q17Terminal
end
