import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q29Terminal
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeEnvelope
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q7Powers
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11Scalar
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Knots7

noncomputable section
namespace AP3361.Q7Terminal

open PrimeCyclic PrimeGeometry PrimeMomentCache PrimeTerminal
open PrimeMoments (Rows)
open PrimeLayers (width)

private def inputs (c : ℕ) (hc : c < size 7) : Family 7 (res 7 c) :=
  family
    (fromLayer Q7Powers.allowed hc (by decide)
      (Q7Scalar.small 1 (by decide) (by decide)) Q7Powers.layer1)
    (fromLayer Q7Powers.allowed hc (by decide)
      (Q7Scalar.small 2 (by decide) (by decide)) Q7Powers.layer2)
    (fromLayer Q7Powers.allowed hc (by decide)
      (Q7Scalar.small 3 (by decide) (by decide)) Q7Powers.layer3)
    (fromLayer Q7Powers.allowed hc (by decide)
      (Q7Scalar.small 4 (by decide) (by decide)) Q7Powers.layer4)
    (fromLayer Q7Powers.allowed hc (by decide)
      (Q7Scalar.small 5 (by decide) (by decide)) Q7Powers.layer5)
    (fromLayer Q7Powers.allowed hc (by decide)
      (Q7Scalar.small 6 (by decide) (by decide)) Q7Powers.layer6)
    (fromLayer Q7Powers.allowed hc (by decide)
      (Q7Scalar.small 7 (by decide) (by decide)) Q7Powers.layer7)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lo0 : Threshold 7 0 307264 Knots7.K false := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def hi0 : Threshold 7 0 307264 Knots7.K true := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

private def rows0 (c : ℕ) (hc : c < size 7) :
    Rows 7 (res 7 c) (width 7) (64*0) 307264 :=
  let f := inputs c hc
  f.run (d := 19) (f.start (s := 64*0) (by decide)) (by decide) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem run (c : ℕ) (hc : c < size 7)
    (ok0 : cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true)
    : Interval 7 (res 7 c) 0 (covered 7) := by
  have p0 := certify_cached (b := 0) Q7Powers.allowed Knots7.valid (rows0 c hc)
    (by decide) (by decide) (by decide) lo0 hi0 ok0
  exact p0


private theorem both (c : ℕ) (hc : c < size 7)
    (hl : JoinedRows.lower (inputs c hc) 307264 19 lo0.val = true)
    (hu : JoinedRows.upper (inputs c hc) 307264 19 hi0.val = true) :
    cachedTest (b := 0) lo0.val hi0.val (rows0 c hc) = true :=
  JoinedRows.both (inputs c hc) (by decide) (by decide) hl hu

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done0 : PLift (Interval 7 (res 7 0) 0 (covered 7)) :=
  ⟨run 0 (by decide) (both 0 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Interval 7 (res 7 1) 0 (covered 7)) :=
  ⟨run 1 (by decide) (both 1 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Interval 7 (res 7 2) 0 (covered 7)) :=
  ⟨run 2 (by decide) (both 2 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Interval 7 (res 7 3) 0 (covered 7)) :=
  ⟨run 3 (by decide) (both 3 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done4 : PLift (Interval 7 (res 7 4) 0 (covered 7)) :=
  ⟨run 4 (by decide) (both 4 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def done5 : PLift (Interval 7 (res 7 5) 0 (covered 7)) :=
  ⟨run 5 (by decide) (both 5 (by decide) (by decide +kernel) (by decide +kernel))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem complete : All 7 := by
  intro c hc
  change c < 6 at hc
  interval_cases c
  · exact done0.down
  · exact done1.down
  · exact done2.down
  · exact done3.down
  · exact done4.down
  · exact done5.down

end AP3361.Q7Terminal
end
