import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q31Terminal
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeEnvelope
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11Powers
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11Scalar
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Knots11

noncomputable section
namespace AP3361.Q11Terminal

open PrimeCyclic PrimeGeometry PrimeMomentCache PrimeTerminal
open PrimeMoments (Rows)
open PrimeLayers (width)

private def inputs (c : ℕ) (hc : c < size 11) : Family 11 (res 11 c) :=
  family
    (fromLayer Q11Powers.allowed hc (by decide)
      (Q11Scalar.small 1 (by decide) (by decide)) Q11Powers.layer1)
    (fromLayer Q11Powers.allowed hc (by decide)
      (Q11Scalar.small 2 (by decide) (by decide)) Q11Powers.layer2)
    (fromLayer Q11Powers.allowed hc (by decide)
      (Q11Scalar.small 3 (by decide) (by decide)) Q11Powers.layer3)
    (fromLayer Q11Powers.allowed hc (by decide)
      (Q11Scalar.small 4 (by decide) (by decide)) Q11Powers.layer4)
    (fromLayer Q11Powers.allowed hc (by decide)
      (Q11Scalar.small 5 (by decide) (by decide)) Q11Powers.layer5)
    (fromLayer Q11Powers.allowed hc (by decide)
      (Q11Scalar.small 6 (by decide) (by decide)) Q11Powers.layer6)
    (fromLayer Q11Powers.allowed hc (by decide)
      (Q11Scalar.small 7 (by decide) (by decide)) Q11Powers.layer7)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo0 : Threshold 11 0 314298 Knots11.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi0 : Threshold 11 0 314298 Knots11.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

private def rows0 (c : ℕ) (hc : c < size 11) :
    Rows 11 (res 11 c) (width 11) (64*0) 314298 :=
  let f := inputs c hc
  f.run (d := 19) (f.start (s := 64*0) (by decide)) (by decide) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem run (c : ℕ) (hc : c < size 11)
    (ok0 : cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true)
    : Interval 11 (res 11 c) 0 (cellCount 11) := by
  have p0 := certify_cached (b := 0) Q11Powers.allowed Knots11.valid (rows0 c hc)
    (by decide) (by decide) (by decide) lo0 hi0 ok0
  exact p0


private theorem both (c : ℕ) (hc : c < size 11)
    (hl : JoinedRows.lower (inputs c hc) 314298 19 lo0.val = true)
    (hu : JoinedRows.upper (inputs c hc) 314298 19 hi0.val = true) :
    cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true :=
  JoinedRows.both (inputs c hc) (by decide) (by decide) hl hu

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done0 : PLift (Interval 11 (res 11 0) 0 (cellCount 11)) :=
  ⟨run 0 (by decide) (both 0 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Interval 11 (res 11 1) 0 (cellCount 11)) :=
  ⟨run 1 (by decide) (both 1 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Interval 11 (res 11 2) 0 (cellCount 11)) :=
  ⟨run 2 (by decide) (both 2 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Interval 11 (res 11 3) 0 (cellCount 11)) :=
  ⟨run 3 (by decide) (both 3 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done4 : PLift (Interval 11 (res 11 4) 0 (cellCount 11)) :=
  ⟨run 4 (by decide) (both 4 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done5 : PLift (Interval 11 (res 11 5) 0 (cellCount 11)) :=
  ⟨run 5 (by decide) (both 5 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done6 : PLift (Interval 11 (res 11 6) 0 (cellCount 11)) :=
  ⟨run 6 (by decide) (both 6 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done7 : PLift (Interval 11 (res 11 7) 0 (cellCount 11)) :=
  ⟨run 7 (by decide) (both 7 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done8 : PLift (Interval 11 (res 11 8) 0 (cellCount 11)) :=
  ⟨run 8 (by decide) (both 8 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done9 : PLift (Interval 11 (res 11 9) 0 (cellCount 11)) :=
  ⟨run 9 (by decide) (both 9 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem complete : All 11 := by
  intro c hc
  change c < 10 at hc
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

end AP3361.Q11Terminal
end
