import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcE
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcG

namespace PrimePowerAP.Q25FactorD20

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

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord12 : {v : ℕ // v=Nat.mul (point3 12) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord13 : {v : ℕ // v=Nat.mul (point3 13) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord14 : {v : ℕ // v=Nat.mul (point3 14) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3N12 : FastConvolution.Table point3 12 3 :=
  FastConvolution.push (f:=point3) 12 Sample3NWord12
    (FastConvolution.push (f:=point3) 13 Sample3NWord13
    (FastConvolution.push (f:=point3) 14 Sample3NWord14
    (FastConvolution.empty point3 15)))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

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
noncomputable def Sample3NWord11 : {v : ℕ // v=Nat.mul (point3 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3N8 : FastConvolution.Table point3 8 4 :=
  FastConvolution.push (f:=point3) 8 Sample3NWord8
    (FastConvolution.push (f:=point3) 9 Sample3NWord9
    (FastConvolution.push (f:=point3) 10 Sample3NWord10
    (FastConvolution.push (f:=point3) 11 Sample3NWord11
    (FastConvolution.empty point3 12))))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable3 : FastConvolution.Table point3 0 15 := (FastConvolution.join Sample3N0 (FastConvolution.join Sample3N4 (FastConvolution.join Sample3N8 Sample3N12 (by rfl)) (by rfl)) (by rfl))
noncomputable abbrev samples3 := ClassProduct.read sampleTable3.vals
noncomputable abbrev output3 (r : ℕ) := FactorCyclo.output (q:=25) (d:=20) (by decide) (by decide) 3 r samples3

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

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

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord4 : {v : ℕ // v=Nat.mul (output3 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord5 : {v : ℕ // v=Nat.mul (output3 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord6 : {v : ℕ // v=Nat.mul (output3 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord7 : {v : ℕ // v=Nat.mul (output3 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3N4 : FastConvolution.Table output3 4 4 :=
  FastConvolution.push (f:=output3) 4 Output3NWord4
    (FastConvolution.push (f:=output3) 5 Output3NWord5
    (FastConvolution.push (f:=output3) 6 Output3NWord6
    (FastConvolution.push (f:=output3) 7 Output3NWord7
    (FastConvolution.empty output3 8))))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable3 : FastConvolution.Table output3 0 8 := (FastConvolution.join Output3N0 Output3N4 (by rfl))
noncomputable def layer3 : FactorCyclo.Layer chart 3 :=
  FactorCyclo.fromSamples (q:=25) (d:=20) (by decide) (by decide) layer2 layer1 false (by simp) samples3
    (fun t ht=>by
      have hi : t < 15 := ht
      simpa only [Nat.zero_add] using sampleTable3.valid t hi)
    (fun r=>ClassProduct.read outputTable3.vals r.val)
    (fun r=>by
      have hi : r.val < 8 := r.isLt
      simpa only [Nat.zero_add] using outputTable3.valid r.val hi)

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point6 := FactorCyclo.point (q:=25) (d:=20) (by decide) (by decide) layer3 layer3 true

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point5 := FactorCyclo.point (q:=25) (d:=20) (by decide) (by decide) layer3 layer2 false

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord7 : {v : ℕ // v=Nat.mul (point5 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord8 : {v : ℕ // v=Nat.mul (point5 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord9 : {v : ℕ // v=Nat.mul (point5 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord10 : {v : ℕ // v=Nat.mul (point5 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord11 : {v : ℕ // v=Nat.mul (point5 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord12 : {v : ℕ // v=Nat.mul (point5 12) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord13 : {v : ℕ // v=Nat.mul (point5 13) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5N7 : FastConvolution.Table point5 7 7 :=
  FastConvolution.push (f:=point5) 7 Sample5NWord7
    (FastConvolution.push (f:=point5) 8 Sample5NWord8
    (FastConvolution.push (f:=point5) 9 Sample5NWord9
    (FastConvolution.push (f:=point5) 10 Sample5NWord10
    (FastConvolution.push (f:=point5) 11 Sample5NWord11
    (FastConvolution.push (f:=point5) 12 Sample5NWord12
    (FastConvolution.push (f:=point5) 13 Sample5NWord13
    (FastConvolution.empty point5 14)))))))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord14 : {v : ℕ // v=Nat.mul (point5 14) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5N14 : FastConvolution.Table point5 14 1 :=
  FastConvolution.push (f:=point5) 14 Sample5NWord14
    (FastConvolution.empty point5 15)

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord0 : {v : ℕ // v=Nat.mul (point5 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord1 : {v : ℕ // v=Nat.mul (point5 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord2 : {v : ℕ // v=Nat.mul (point5 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord3 : {v : ℕ // v=Nat.mul (point5 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord4 : {v : ℕ // v=Nat.mul (point5 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord5 : {v : ℕ // v=Nat.mul (point5 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord6 : {v : ℕ // v=Nat.mul (point5 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5N0 : FastConvolution.Table point5 0 7 :=
  FastConvolution.push (f:=point5) 0 Sample5NWord0
    (FastConvolution.push (f:=point5) 1 Sample5NWord1
    (FastConvolution.push (f:=point5) 2 Sample5NWord2
    (FastConvolution.push (f:=point5) 3 Sample5NWord3
    (FastConvolution.push (f:=point5) 4 Sample5NWord4
    (FastConvolution.push (f:=point5) 5 Sample5NWord5
    (FastConvolution.push (f:=point5) 6 Sample5NWord6
    (FastConvolution.empty point5 7)))))))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable5 : FastConvolution.Table point5 0 15 := (FastConvolution.join Sample5N0 (FastConvolution.join Sample5N7 Sample5N14 (by rfl)) (by rfl))
noncomputable abbrev samples5 := ClassProduct.read sampleTable5.vals
noncomputable abbrev output5 (r : ℕ) := FactorCyclo.output (q:=25) (d:=20) (by decide) (by decide) 5 r samples5

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord0 : {v : ℕ // v=Nat.mul (output5 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord1 : {v : ℕ // v=Nat.mul (output5 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord2 : {v : ℕ // v=Nat.mul (output5 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord3 : {v : ℕ // v=Nat.mul (output5 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord4 : {v : ℕ // v=Nat.mul (output5 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord5 : {v : ℕ // v=Nat.mul (output5 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord6 : {v : ℕ // v=Nat.mul (output5 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5N0 : FastConvolution.Table output5 0 7 :=
  FastConvolution.push (f:=output5) 0 Output5NWord0
    (FastConvolution.push (f:=output5) 1 Output5NWord1
    (FastConvolution.push (f:=output5) 2 Output5NWord2
    (FastConvolution.push (f:=output5) 3 Output5NWord3
    (FastConvolution.push (f:=output5) 4 Output5NWord4
    (FastConvolution.push (f:=output5) 5 Output5NWord5
    (FastConvolution.push (f:=output5) 6 Output5NWord6
    (FastConvolution.empty output5 7)))))))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point7 := FactorCyclo.point (q:=25) (d:=20) (by decide) (by decide) layer4 layer3 false

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord7 : {v : ℕ // v=Nat.mul (output5 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5N7 : FastConvolution.Table output5 7 1 :=
  FastConvolution.push (f:=output5) 7 Output5NWord7
    (FastConvolution.empty output5 8)

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable5 : FastConvolution.Table output5 0 8 := (FastConvolution.join Output5N0 Output5N7 (by rfl))
noncomputable def layer5 : FactorCyclo.Layer chart 5 :=
  FactorCyclo.fromSamples (q:=25) (d:=20) (by decide) (by decide) layer3 layer2 false (by simp) samples5
    (fun t ht=>by
      have hi : t < 15 := ht
      simpa only [Nat.zero_add] using sampleTable5.valid t hi)
    (fun r=>ClassProduct.read outputTable5.vals r.val)
    (fun r=>by
      have hi : r.val < 8 := r.isLt
      simpa only [Nat.zero_add] using outputTable5.valid r.val hi)

end PrimePowerAP.Q25FactorD20
