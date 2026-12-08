import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcB

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord9 : {v : ℕ // v=Nat.mul (point2 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord10 : {v : ℕ // v=Nat.mul (point2 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N9 : FastConvolution.Table point2 9 2 :=
  FastConvolution.push (f:=point2) 9 Sample2NWord9
    (FastConvolution.push (f:=point2) 10 Sample2NWord10
    (FastConvolution.empty point2 11))

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord6 : {v : ℕ // v=Nat.mul (point2 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord7 : {v : ℕ // v=Nat.mul (point2 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord8 : {v : ℕ // v=Nat.mul (point2 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N6 : FastConvolution.Table point2 6 3 :=
  FastConvolution.push (f:=point2) 6 Sample2NWord6
    (FastConvolution.push (f:=point2) 7 Sample2NWord7
    (FastConvolution.push (f:=point2) 8 Sample2NWord8
    (FastConvolution.empty point2 9)))

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord3 : {v : ℕ // v=Nat.mul (point2 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord4 : {v : ℕ // v=Nat.mul (point2 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord5 : {v : ℕ // v=Nat.mul (point2 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N3 : FastConvolution.Table point2 3 3 :=
  FastConvolution.push (f:=point2) 3 Sample2NWord3
    (FastConvolution.push (f:=point2) 4 Sample2NWord4
    (FastConvolution.push (f:=point2) 5 Sample2NWord5
    (FastConvolution.empty point2 6)))

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable2 : FastConvolution.Table point2 0 11 := (FastConvolution.join Sample2N0 (FastConvolution.join Sample2N3 (FastConvolution.join Sample2N6 Sample2N9 (by rfl)) (by rfl)) (by rfl))
noncomputable abbrev samples2 := ClassProduct.read sampleTable2.vals
noncomputable abbrev output2 (r : ℕ) := FactorCyclo.output (q:=27) (d:=9) (by decide) (by decide) 2 r samples2

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord3 : {v : ℕ // v=Nat.mul (output2 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord4 : {v : ℕ // v=Nat.mul (output2 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord5 : {v : ℕ // v=Nat.mul (output2 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2N3 : FastConvolution.Table output2 3 3 :=
  FastConvolution.push (f:=output2) 3 Output2NWord3
    (FastConvolution.push (f:=output2) 4 Output2NWord4
    (FastConvolution.push (f:=output2) 5 Output2NWord5
    (FastConvolution.empty output2 6)))

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord0 : {v : ℕ // v=Nat.mul (output2 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord1 : {v : ℕ // v=Nat.mul (output2 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord2 : {v : ℕ // v=Nat.mul (output2 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2N0 : FastConvolution.Table output2 0 3 :=
  FastConvolution.push (f:=output2) 0 Output2NWord0
    (FastConvolution.push (f:=output2) 1 Output2NWord1
    (FastConvolution.push (f:=output2) 2 Output2NWord2
    (FastConvolution.empty output2 3)))

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable2 : FastConvolution.Table output2 0 6 := (FastConvolution.join Output2N0 Output2N3 (by rfl))
noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromSamples (q:=27) (d:=9) (by decide) (by decide) layer1 layer1 true (fun _=>rfl) samples2
    (fun t ht=>by
      have hi : t < 11 := ht
      simpa only [Nat.zero_add] using sampleTable2.valid t hi)
    (fun r=>ClassProduct.read outputTable2.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using outputTable2.valid r.val hi)

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=27) (d:=9) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord0 : {v : ℕ // v=Nat.mul (point3 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord1 : {v : ℕ // v=Nat.mul (point3 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord2 : {v : ℕ // v=Nat.mul (point3 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord3 : {v : ℕ // v=Nat.mul (point3 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3N0 : FastConvolution.Table point3 0 4 :=
  FastConvolution.push (f:=point3) 0 Sample3NWord0
    (FastConvolution.push (f:=point3) 1 Sample3NWord1
    (FastConvolution.push (f:=point3) 2 Sample3NWord2
    (FastConvolution.push (f:=point3) 3 Sample3NWord3
    (FastConvolution.empty point3 4))))

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord4 : {v : ℕ // v=Nat.mul (point3 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord5 : {v : ℕ // v=Nat.mul (point3 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord6 : {v : ℕ // v=Nat.mul (point3 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord7 : {v : ℕ // v=Nat.mul (point3 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3N4 : FastConvolution.Table point3 4 4 :=
  FastConvolution.push (f:=point3) 4 Sample3NWord4
    (FastConvolution.push (f:=point3) 5 Sample3NWord5
    (FastConvolution.push (f:=point3) 6 Sample3NWord6
    (FastConvolution.push (f:=point3) 7 Sample3NWord7
    (FastConvolution.empty point3 8))))

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord8 : {v : ℕ // v=Nat.mul (point3 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord9 : {v : ℕ // v=Nat.mul (point3 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord10 : {v : ℕ // v=Nat.mul (point3 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3N8 : FastConvolution.Table point3 8 3 :=
  FastConvolution.push (f:=point3) 8 Sample3NWord8
    (FastConvolution.push (f:=point3) 9 Sample3NWord9
    (FastConvolution.push (f:=point3) 10 Sample3NWord10
    (FastConvolution.empty point3 11)))

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable3 : FastConvolution.Table point3 0 11 := (FastConvolution.join Sample3N0 (FastConvolution.join Sample3N4 Sample3N8 (by rfl)) (by rfl))
noncomputable abbrev samples3 := ClassProduct.read sampleTable3.vals
noncomputable abbrev output3 (r : ℕ) := FactorCyclo.output (q:=27) (d:=9) (by decide) (by decide) 3 r samples3

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord0 : {v : ℕ // v=Nat.mul (output3 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord1 : {v : ℕ // v=Nat.mul (output3 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord2 : {v : ℕ // v=Nat.mul (output3 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord3 : {v : ℕ // v=Nat.mul (output3 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3N0 : FastConvolution.Table output3 0 4 :=
  FastConvolution.push (f:=output3) 0 Output3NWord0
    (FastConvolution.push (f:=output3) 1 Output3NWord1
    (FastConvolution.push (f:=output3) 2 Output3NWord2
    (FastConvolution.push (f:=output3) 3 Output3NWord3
    (FastConvolution.empty output3 4))))

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=27) (d:=9) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord10 : {v : ℕ // v=Nat.mul (point4 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4N10 : FastConvolution.Table point4 10 1 :=
  FastConvolution.push (f:=point4) 10 Sample4NWord10
    (FastConvolution.empty point4 11)

end PrimePowerAP.Q27FactorD9
