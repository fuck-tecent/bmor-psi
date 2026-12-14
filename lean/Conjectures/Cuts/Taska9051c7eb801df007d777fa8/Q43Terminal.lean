import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeEnvelope
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q43Powers
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q37Scalar
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Knots11

noncomputable section
namespace AP3361.Q43Terminal

open PrimeCyclic PrimeGeometry PrimeMomentCache PrimeTerminal
open PrimeMoments (Rows)
open PrimeLayers (width)

private def inputs (c : ℕ) (hc : c < size 43) : Family 43 (res 43 c) :=
  family
    (fromLayer Q43Powers.allowed hc (by decide)
      (Q43Scalar.small 1 (by decide) (by decide)) Q43Powers.layer1)
    (fromLayer Q43Powers.allowed hc (by decide)
      (Q43Scalar.small 2 (by decide) (by decide)) Q43Powers.layer2)
    (fromLayer Q43Powers.allowed hc (by decide)
      (Q43Scalar.small 3 (by decide) (by decide)) Q43Powers.layer3)
    (fromLayer Q43Powers.allowed hc (by decide)
      (Q43Scalar.small 4 (by decide) (by decide)) Q43Powers.layer4)
    (fromLayer Q43Powers.allowed hc (by decide)
      (Q43Scalar.small 5 (by decide) (by decide)) Q43Powers.layer5)
    (fromLayer Q43Powers.allowed hc (by decide)
      (Q43Scalar.small 6 (by decide) (by decide)) Q43Powers.layer6)
    (fromLayer Q43Powers.allowed hc (by decide)
      (Q43Scalar.small 7 (by decide) (by decide)) Q43Powers.layer7)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo0 : Threshold 43 0 78575 Knots43.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi0 : Threshold 43 0 78575 Knots43.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

private def rows0 (c : ℕ) (hc : c < size 43) :
    Rows 43 (res 43 c) (width 43) (64*0) 78575 :=
  let f := inputs c hc
  f.run (d := 17) (f.start (s := 64*0) (by decide)) (by decide) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem run (c : ℕ) (hc : c < size 43)
    (ok0 : cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true)
    : Interval 43 (res 43 c) 0 (cellCount 43) := by
  have p0 := certify_cached (b := 0) Q43Powers.allowed Knots43.valid (rows0 c hc)
    (by decide) (by decide) (by decide) lo0 hi0 ok0
  exact p0


private theorem both (c : ℕ) (hc : c < size 43)
    (hl : JoinedRows.lower (inputs c hc) 78575 17 lo0.val = true)
    (hu : JoinedRows.upper (inputs c hc) 78575 17 hi0.val = true) :
    cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true :=
  JoinedRows.both (inputs c hc) (by decide) (by decide) hl hu

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done0 : PLift (Interval 43 (res 43 0) 0 (cellCount 43)) :=
  ⟨run 0 (by decide) (both 0 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Interval 43 (res 43 1) 0 (cellCount 43)) :=
  ⟨run 1 (by decide) (both 1 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Interval 43 (res 43 2) 0 (cellCount 43)) :=
  ⟨run 2 (by decide) (both 2 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Interval 43 (res 43 3) 0 (cellCount 43)) :=
  ⟨run 3 (by decide) (both 3 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done4 : PLift (Interval 43 (res 43 4) 0 (cellCount 43)) :=
  ⟨run 4 (by decide) (both 4 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done5 : PLift (Interval 43 (res 43 5) 0 (cellCount 43)) :=
  ⟨run 5 (by decide) (both 5 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done6 : PLift (Interval 43 (res 43 6) 0 (cellCount 43)) :=
  ⟨run 6 (by decide) (both 6 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done7 : PLift (Interval 43 (res 43 7) 0 (cellCount 43)) :=
  ⟨run 7 (by decide) (both 7 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done8 : PLift (Interval 43 (res 43 8) 0 (cellCount 43)) :=
  ⟨run 8 (by decide) (both 8 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done9 : PLift (Interval 43 (res 43 9) 0 (cellCount 43)) :=
  ⟨run 9 (by decide) (both 9 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done10 : PLift (Interval 43 (res 43 10) 0 (cellCount 43)) :=
  ⟨run 10 (by decide) (both 10 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done11 : PLift (Interval 43 (res 43 11) 0 (cellCount 43)) :=
  ⟨run 11 (by decide) (both 11 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done12 : PLift (Interval 43 (res 43 12) 0 (cellCount 43)) :=
  ⟨run 12 (by decide) (both 12 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done13 : PLift (Interval 43 (res 43 13) 0 (cellCount 43)) :=
  ⟨run 13 (by decide) (both 13 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done14 : PLift (Interval 43 (res 43 14) 0 (cellCount 43)) :=
  ⟨run 14 (by decide) (both 14 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done15 : PLift (Interval 43 (res 43 15) 0 (cellCount 43)) :=
  ⟨run 15 (by decide) (both 15 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done16 : PLift (Interval 43 (res 43 16) 0 (cellCount 43)) :=
  ⟨run 16 (by decide) (both 16 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done17 : PLift (Interval 43 (res 43 17) 0 (cellCount 43)) :=
  ⟨run 17 (by decide) (both 17 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done18 : PLift (Interval 43 (res 43 18) 0 (cellCount 43)) :=
  ⟨run 18 (by decide) (both 18 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done19 : PLift (Interval 43 (res 43 19) 0 (cellCount 43)) :=
  ⟨run 19 (by decide) (both 19 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done20 : PLift (Interval 43 (res 43 20) 0 (cellCount 43)) :=
  ⟨run 20 (by decide) (both 20 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done21 : PLift (Interval 43 (res 43 21) 0 (cellCount 43)) :=
  ⟨run 21 (by decide) (both 21 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done22 : PLift (Interval 43 (res 43 22) 0 (cellCount 43)) :=
  ⟨run 22 (by decide) (both 22 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done23 : PLift (Interval 43 (res 43 23) 0 (cellCount 43)) :=
  ⟨run 23 (by decide) (both 23 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done24 : PLift (Interval 43 (res 43 24) 0 (cellCount 43)) :=
  ⟨run 24 (by decide) (both 24 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done25 : PLift (Interval 43 (res 43 25) 0 (cellCount 43)) :=
  ⟨run 25 (by decide) (both 25 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done26 : PLift (Interval 43 (res 43 26) 0 (cellCount 43)) :=
  ⟨run 26 (by decide) (both 26 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done27 : PLift (Interval 43 (res 43 27) 0 (cellCount 43)) :=
  ⟨run 27 (by decide) (both 27 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done28 : PLift (Interval 43 (res 43 28) 0 (cellCount 43)) :=
  ⟨run 28 (by decide) (both 28 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done29 : PLift (Interval 43 (res 43 29) 0 (cellCount 43)) :=
  ⟨run 29 (by decide) (both 29 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done30 : PLift (Interval 43 (res 43 30) 0 (cellCount 43)) :=
  ⟨run 30 (by decide) (both 30 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done31 : PLift (Interval 43 (res 43 31) 0 (cellCount 43)) :=
  ⟨run 31 (by decide) (both 31 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done32 : PLift (Interval 43 (res 43 32) 0 (cellCount 43)) :=
  ⟨run 32 (by decide) (both 32 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done33 : PLift (Interval 43 (res 43 33) 0 (cellCount 43)) :=
  ⟨run 33 (by decide) (both 33 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done34 : PLift (Interval 43 (res 43 34) 0 (cellCount 43)) :=
  ⟨run 34 (by decide) (both 34 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done35 : PLift (Interval 43 (res 43 35) 0 (cellCount 43)) :=
  ⟨run 35 (by decide) (both 35 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done36 : PLift (Interval 43 (res 43 36) 0 (cellCount 43)) :=
  ⟨run 36 (by decide) (both 36 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done37 : PLift (Interval 43 (res 43 37) 0 (cellCount 43)) :=
  ⟨run 37 (by decide) (both 37 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done38 : PLift (Interval 43 (res 43 38) 0 (cellCount 43)) :=
  ⟨run 38 (by decide) (both 38 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done39 : PLift (Interval 43 (res 43 39) 0 (cellCount 43)) :=
  ⟨run 39 (by decide) (both 39 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done40 : PLift (Interval 43 (res 43 40) 0 (cellCount 43)) :=
  ⟨run 40 (by decide) (both 40 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done41 : PLift (Interval 43 (res 43 41) 0 (cellCount 43)) :=
  ⟨run 41 (by decide) (both 41 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem complete : All 43 := by
  intro c hc
  change c < 42 at hc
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
  · exact done18.down
  · exact done19.down
  · exact done20.down
  · exact done21.down
  · exact done22.down
  · exact done23.down
  · exact done24.down
  · exact done25.down
  · exact done26.down
  · exact done27.down
  · exact done28.down
  · exact done29.down
  · exact done30.down
  · exact done31.down
  · exact done32.down
  · exact done33.down
  · exact done34.down
  · exact done35.down
  · exact done36.down
  · exact done37.down
  · exact done38.down
  · exact done39.down
  · exact done40.down
  · exact done41.down

end AP3361.Q43Terminal
end
