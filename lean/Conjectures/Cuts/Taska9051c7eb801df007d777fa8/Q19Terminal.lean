import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeEnvelope
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q19Powers
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q17Scalar
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Knots17

noncomputable section
namespace AP3361.Q19Terminal

open PrimeCyclic PrimeGeometry PrimeMomentCache PrimeTerminal
open PrimeMoments (Rows)
open PrimeLayers (width)

private def inputs (c : ℕ) (hc : c < size 19) : Family 19 (res 19 c) :=
  family
    (fromLayer Q19Powers.allowed hc (by decide)
      (Q19Scalar.small 1 (by decide) (by decide)) Q19Powers.layer1)
    (fromLayer Q19Powers.allowed hc (by decide)
      (Q19Scalar.small 2 (by decide) (by decide)) Q19Powers.layer2)
    (fromLayer Q19Powers.allowed hc (by decide)
      (Q19Scalar.small 3 (by decide) (by decide)) Q19Powers.layer3)
    (fromLayer Q19Powers.allowed hc (by decide)
      (Q19Scalar.small 4 (by decide) (by decide)) Q19Powers.layer4)
    (fromLayer Q19Powers.allowed hc (by decide)
      (Q19Scalar.small 5 (by decide) (by decide)) Q19Powers.layer5)
    (fromLayer Q19Powers.allowed hc (by decide)
      (Q19Scalar.small 6 (by decide) (by decide)) Q19Powers.layer6)
    (fromLayer Q19Powers.allowed hc (by decide)
      (Q19Scalar.small 7 (by decide) (by decide)) Q19Powers.layer7)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo0 : Threshold 19 0 157149 Knots19.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi0 : Threshold 19 0 157149 Knots19.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

private def rows0 (c : ℕ) (hc : c < size 19) :
    Rows 19 (res 19 c) (width 19) (64*0) 157149 :=
  let f := inputs c hc
  f.run (d := 18) (f.start (s := 64*0) (by decide)) (by decide) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem run (c : ℕ) (hc : c < size 19)
    (ok0 : cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true)
    : Interval 19 (res 19 c) 0 (cellCount 19) := by
  have p0 := certify_cached (b := 0) Q19Powers.allowed Knots19.valid (rows0 c hc)
    (by decide) (by decide) (by decide) lo0 hi0 ok0
  exact p0


private theorem both (c : ℕ) (hc : c < size 19)
    (hl : JoinedRows.lower (inputs c hc) 157149 18 lo0.val = true)
    (hu : JoinedRows.upper (inputs c hc) 157149 18 hi0.val = true) :
    cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true :=
  JoinedRows.both (inputs c hc) (by decide) (by decide) hl hu

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done0 : PLift (Interval 19 (res 19 0) 0 (cellCount 19)) :=
  ⟨run 0 (by decide) (both 0 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Interval 19 (res 19 1) 0 (cellCount 19)) :=
  ⟨run 1 (by decide) (both 1 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Interval 19 (res 19 2) 0 (cellCount 19)) :=
  ⟨run 2 (by decide) (both 2 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Interval 19 (res 19 3) 0 (cellCount 19)) :=
  ⟨run 3 (by decide) (both 3 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done4 : PLift (Interval 19 (res 19 4) 0 (cellCount 19)) :=
  ⟨run 4 (by decide) (both 4 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done5 : PLift (Interval 19 (res 19 5) 0 (cellCount 19)) :=
  ⟨run 5 (by decide) (both 5 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done6 : PLift (Interval 19 (res 19 6) 0 (cellCount 19)) :=
  ⟨run 6 (by decide) (both 6 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done7 : PLift (Interval 19 (res 19 7) 0 (cellCount 19)) :=
  ⟨run 7 (by decide) (both 7 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done8 : PLift (Interval 19 (res 19 8) 0 (cellCount 19)) :=
  ⟨run 8 (by decide) (both 8 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done9 : PLift (Interval 19 (res 19 9) 0 (cellCount 19)) :=
  ⟨run 9 (by decide) (both 9 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done10 : PLift (Interval 19 (res 19 10) 0 (cellCount 19)) :=
  ⟨run 10 (by decide) (both 10 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done11 : PLift (Interval 19 (res 19 11) 0 (cellCount 19)) :=
  ⟨run 11 (by decide) (both 11 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done12 : PLift (Interval 19 (res 19 12) 0 (cellCount 19)) :=
  ⟨run 12 (by decide) (both 12 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done13 : PLift (Interval 19 (res 19 13) 0 (cellCount 19)) :=
  ⟨run 13 (by decide) (both 13 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done14 : PLift (Interval 19 (res 19 14) 0 (cellCount 19)) :=
  ⟨run 14 (by decide) (both 14 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done15 : PLift (Interval 19 (res 19 15) 0 (cellCount 19)) :=
  ⟨run 15 (by decide) (both 15 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done16 : PLift (Interval 19 (res 19 16) 0 (cellCount 19)) :=
  ⟨run 16 (by decide) (both 16 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done17 : PLift (Interval 19 (res 19 17) 0 (cellCount 19)) :=
  ⟨run 17 (by decide) (both 17 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem complete : All 19 := by
  intro c hc
  change c < 18 at hc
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
  · exact done16.down
  · exact done17.down

end AP3361.Q19Terminal
end
