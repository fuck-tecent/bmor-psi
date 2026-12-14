import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q19Terminal
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeEnvelope
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q29Powers
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q37Scalar
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Knots3Part1

noncomputable section
namespace AP3361.Q29Terminal

open PrimeCyclic PrimeGeometry PrimeMomentCache PrimeTerminal
open PrimeMoments (Rows)
open PrimeLayers (width)

private def inputs (c : ℕ) (hc : c < size 29) : Family 29 (res 29 c) :=
  family
    (fromLayer Q29Powers.allowed hc (by decide)
      (Q29Scalar.small 1 (by decide) (by decide)) Q29Powers.layer1)
    (fromLayer Q29Powers.allowed hc (by decide)
      (Q29Scalar.small 2 (by decide) (by decide)) Q29Powers.layer2)
    (fromLayer Q29Powers.allowed hc (by decide)
      (Q29Scalar.small 3 (by decide) (by decide)) Q29Powers.layer3)
    (fromLayer Q29Powers.allowed hc (by decide)
      (Q29Scalar.small 4 (by decide) (by decide)) Q29Powers.layer4)
    (fromLayer Q29Powers.allowed hc (by decide)
      (Q29Scalar.small 5 (by decide) (by decide)) Q29Powers.layer5)
    (fromLayer Q29Powers.allowed hc (by decide)
      (Q29Scalar.small 6 (by decide) (by decide)) Q29Powers.layer6)
    (fromLayer Q29Powers.allowed hc (by decide)
      (Q29Scalar.small 7 (by decide) (by decide)) Q29Powers.layer7)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo0 : Threshold 29 0 78575 Knots29.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi0 : Threshold 29 0 78575 Knots29.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

private def rows0 (c : ℕ) (hc : c < size 29) :
    Rows 29 (res 29 c) (width 29) (64*0) 78575 :=
  let f := inputs c hc
  f.run (d := 17) (f.start (s := 64*0) (by decide)) (by decide) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem run (c : ℕ) (hc : c < size 29)
    (ok0 : cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true)
    : Interval 29 (res 29 c) 0 (covered 29) := by
  have p0 := certify_cached (b := 0) Q29Powers.allowed Knots29.valid (rows0 c hc)
    (by decide) (by decide) (by decide) lo0 hi0 ok0
  exact p0


private theorem both (c : ℕ) (hc : c < size 29)
    (hl : JoinedRows.lower (inputs c hc) 78575 17 lo0.val = true)
    (hu : JoinedRows.upper (inputs c hc) 78575 17 hi0.val = true) :
    cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true :=
  JoinedRows.both (inputs c hc) (by decide) (by decide) hl hu

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done0 : PLift (Interval 29 (res 29 0) 0 (covered 29)) :=
  ⟨run 0 (by decide) (both 0 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Interval 29 (res 29 1) 0 (covered 29)) :=
  ⟨run 1 (by decide) (both 1 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Interval 29 (res 29 2) 0 (covered 29)) :=
  ⟨run 2 (by decide) (both 2 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Interval 29 (res 29 3) 0 (covered 29)) :=
  ⟨run 3 (by decide) (both 3 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done4 : PLift (Interval 29 (res 29 4) 0 (covered 29)) :=
  ⟨run 4 (by decide) (both 4 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done5 : PLift (Interval 29 (res 29 5) 0 (covered 29)) :=
  ⟨run 5 (by decide) (both 5 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done6 : PLift (Interval 29 (res 29 6) 0 (covered 29)) :=
  ⟨run 6 (by decide) (both 6 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done7 : PLift (Interval 29 (res 29 7) 0 (covered 29)) :=
  ⟨run 7 (by decide) (both 7 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done8 : PLift (Interval 29 (res 29 8) 0 (covered 29)) :=
  ⟨run 8 (by decide) (both 8 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done9 : PLift (Interval 29 (res 29 9) 0 (covered 29)) :=
  ⟨run 9 (by decide) (both 9 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done10 : PLift (Interval 29 (res 29 10) 0 (covered 29)) :=
  ⟨run 10 (by decide) (both 10 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done11 : PLift (Interval 29 (res 29 11) 0 (covered 29)) :=
  ⟨run 11 (by decide) (both 11 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done12 : PLift (Interval 29 (res 29 12) 0 (covered 29)) :=
  ⟨run 12 (by decide) (both 12 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done13 : PLift (Interval 29 (res 29 13) 0 (covered 29)) :=
  ⟨run 13 (by decide) (both 13 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done14 : PLift (Interval 29 (res 29 14) 0 (covered 29)) :=
  ⟨run 14 (by decide) (both 14 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done15 : PLift (Interval 29 (res 29 15) 0 (covered 29)) :=
  ⟨run 15 (by decide) (both 15 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done16 : PLift (Interval 29 (res 29 16) 0 (covered 29)) :=
  ⟨run 16 (by decide) (both 16 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done17 : PLift (Interval 29 (res 29 17) 0 (covered 29)) :=
  ⟨run 17 (by decide) (both 17 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done18 : PLift (Interval 29 (res 29 18) 0 (covered 29)) :=
  ⟨run 18 (by decide) (both 18 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done19 : PLift (Interval 29 (res 29 19) 0 (covered 29)) :=
  ⟨run 19 (by decide) (both 19 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done20 : PLift (Interval 29 (res 29 20) 0 (covered 29)) :=
  ⟨run 20 (by decide) (both 20 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done21 : PLift (Interval 29 (res 29 21) 0 (covered 29)) :=
  ⟨run 21 (by decide) (both 21 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done22 : PLift (Interval 29 (res 29 22) 0 (covered 29)) :=
  ⟨run 22 (by decide) (both 22 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done23 : PLift (Interval 29 (res 29 23) 0 (covered 29)) :=
  ⟨run 23 (by decide) (both 23 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done24 : PLift (Interval 29 (res 29 24) 0 (covered 29)) :=
  ⟨run 24 (by decide) (both 24 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done25 : PLift (Interval 29 (res 29 25) 0 (covered 29)) :=
  ⟨run 25 (by decide) (both 25 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done26 : PLift (Interval 29 (res 29 26) 0 (covered 29)) :=
  ⟨run 26 (by decide) (both 26 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done27 : PLift (Interval 29 (res 29 27) 0 (covered 29)) :=
  ⟨run 27 (by decide) (both 27 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem complete : All 29 := by
  intro c hc
  change c < 28 at hc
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

end AP3361.Q29Terminal
end
