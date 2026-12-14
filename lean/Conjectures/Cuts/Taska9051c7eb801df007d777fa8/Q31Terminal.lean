import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q17Terminal
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeEnvelope
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q31Powers
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q37Scalar
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Knots3Part2

noncomputable section
namespace AP3361.Q31Terminal

open PrimeCyclic PrimeGeometry PrimeMomentCache PrimeTerminal
open PrimeMoments (Rows)
open PrimeLayers (width)

private def inputs (c : ℕ) (hc : c < size 31) : Family 31 (res 31 c) :=
  family
    (fromLayer Q31Powers.allowed hc (by decide)
      (Q31Scalar.small 1 (by decide) (by decide)) Q31Powers.layer1)
    (fromLayer Q31Powers.allowed hc (by decide)
      (Q31Scalar.small 2 (by decide) (by decide)) Q31Powers.layer2)
    (fromLayer Q31Powers.allowed hc (by decide)
      (Q31Scalar.small 3 (by decide) (by decide)) Q31Powers.layer3)
    (fromLayer Q31Powers.allowed hc (by decide)
      (Q31Scalar.small 4 (by decide) (by decide)) Q31Powers.layer4)
    (fromLayer Q31Powers.allowed hc (by decide)
      (Q31Scalar.small 5 (by decide) (by decide)) Q31Powers.layer5)
    (fromLayer Q31Powers.allowed hc (by decide)
      (Q31Scalar.small 6 (by decide) (by decide)) Q31Powers.layer6)
    (fromLayer Q31Powers.allowed hc (by decide)
      (Q31Scalar.small 7 (by decide) (by decide)) Q31Powers.layer7)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo0 : Threshold 31 0 78575 Knots31.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi0 : Threshold 31 0 78575 Knots31.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

private def rows0 (c : ℕ) (hc : c < size 31) :
    Rows 31 (res 31 c) (width 31) (64*0) 78575 :=
  let f := inputs c hc
  f.run (d := 17) (f.start (s := 64*0) (by decide)) (by decide) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem run (c : ℕ) (hc : c < size 31)
    (ok0 : cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true)
    : Interval 31 (res 31 c) 0 (covered 31) := by
  have p0 := certify_cached (b := 0) Q31Powers.allowed Knots31.valid (rows0 c hc)
    (by decide) (by decide) (by decide) lo0 hi0 ok0
  exact p0


private theorem both (c : ℕ) (hc : c < size 31)
    (hl : JoinedRows.lower (inputs c hc) 78575 17 lo0.val = true)
    (hu : JoinedRows.upper (inputs c hc) 78575 17 hi0.val = true) :
    cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true :=
  JoinedRows.both (inputs c hc) (by decide) (by decide) hl hu

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done0 : PLift (Interval 31 (res 31 0) 0 (covered 31)) :=
  ⟨run 0 (by decide) (both 0 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Interval 31 (res 31 1) 0 (covered 31)) :=
  ⟨run 1 (by decide) (both 1 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Interval 31 (res 31 2) 0 (covered 31)) :=
  ⟨run 2 (by decide) (both 2 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Interval 31 (res 31 3) 0 (covered 31)) :=
  ⟨run 3 (by decide) (both 3 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done4 : PLift (Interval 31 (res 31 4) 0 (covered 31)) :=
  ⟨run 4 (by decide) (both 4 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done5 : PLift (Interval 31 (res 31 5) 0 (covered 31)) :=
  ⟨run 5 (by decide) (both 5 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done6 : PLift (Interval 31 (res 31 6) 0 (covered 31)) :=
  ⟨run 6 (by decide) (both 6 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done7 : PLift (Interval 31 (res 31 7) 0 (covered 31)) :=
  ⟨run 7 (by decide) (both 7 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done8 : PLift (Interval 31 (res 31 8) 0 (covered 31)) :=
  ⟨run 8 (by decide) (both 8 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done9 : PLift (Interval 31 (res 31 9) 0 (covered 31)) :=
  ⟨run 9 (by decide) (both 9 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done10 : PLift (Interval 31 (res 31 10) 0 (covered 31)) :=
  ⟨run 10 (by decide) (both 10 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done11 : PLift (Interval 31 (res 31 11) 0 (covered 31)) :=
  ⟨run 11 (by decide) (both 11 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done12 : PLift (Interval 31 (res 31 12) 0 (covered 31)) :=
  ⟨run 12 (by decide) (both 12 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done13 : PLift (Interval 31 (res 31 13) 0 (covered 31)) :=
  ⟨run 13 (by decide) (both 13 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done14 : PLift (Interval 31 (res 31 14) 0 (covered 31)) :=
  ⟨run 14 (by decide) (both 14 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done15 : PLift (Interval 31 (res 31 15) 0 (covered 31)) :=
  ⟨run 15 (by decide) (both 15 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done16 : PLift (Interval 31 (res 31 16) 0 (covered 31)) :=
  ⟨run 16 (by decide) (both 16 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done17 : PLift (Interval 31 (res 31 17) 0 (covered 31)) :=
  ⟨run 17 (by decide) (both 17 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done18 : PLift (Interval 31 (res 31 18) 0 (covered 31)) :=
  ⟨run 18 (by decide) (both 18 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done19 : PLift (Interval 31 (res 31 19) 0 (covered 31)) :=
  ⟨run 19 (by decide) (both 19 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done20 : PLift (Interval 31 (res 31 20) 0 (covered 31)) :=
  ⟨run 20 (by decide) (both 20 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done21 : PLift (Interval 31 (res 31 21) 0 (covered 31)) :=
  ⟨run 21 (by decide) (both 21 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done22 : PLift (Interval 31 (res 31 22) 0 (covered 31)) :=
  ⟨run 22 (by decide) (both 22 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done23 : PLift (Interval 31 (res 31 23) 0 (covered 31)) :=
  ⟨run 23 (by decide) (both 23 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done24 : PLift (Interval 31 (res 31 24) 0 (covered 31)) :=
  ⟨run 24 (by decide) (both 24 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done25 : PLift (Interval 31 (res 31 25) 0 (covered 31)) :=
  ⟨run 25 (by decide) (both 25 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done26 : PLift (Interval 31 (res 31 26) 0 (covered 31)) :=
  ⟨run 26 (by decide) (both 26 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done27 : PLift (Interval 31 (res 31 27) 0 (covered 31)) :=
  ⟨run 27 (by decide) (both 27 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done28 : PLift (Interval 31 (res 31 28) 0 (covered 31)) :=
  ⟨run 28 (by decide) (both 28 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done29 : PLift (Interval 31 (res 31 29) 0 (covered 31)) :=
  ⟨run 29 (by decide) (both 29 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem complete : All 31 := by
  intro c hc
  change c < 30 at hc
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

end AP3361.Q31Terminal
end
