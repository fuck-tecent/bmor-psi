import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcD
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcE
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcF

namespace PrimePowerAP.Q25FactorD5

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

end PrimePowerAP.Q25FactorD5

namespace PrimePowerAP.Q25FactorD5

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable5 : FastConvolution.Table point5 0 7 := Sample5N0
noncomputable abbrev samples5 := ClassProduct.read sampleTable5.vals
noncomputable abbrev output5 (r : ℕ) := FactorCyclo.output (q:=25) (d:=5) (by decide) (by decide) 5 r samples5

end PrimePowerAP.Q25FactorD5

namespace PrimePowerAP.Q25FactorD5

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
noncomputable def Output5N0 : FastConvolution.Table output5 0 4 :=
  FastConvolution.push (f:=output5) 0 Output5NWord0
    (FastConvolution.push (f:=output5) 1 Output5NWord1
    (FastConvolution.push (f:=output5) 2 Output5NWord2
    (FastConvolution.push (f:=output5) 3 Output5NWord3
    (FastConvolution.empty output5 4))))

end PrimePowerAP.Q25FactorD5

namespace PrimePowerAP.Q25FactorD5

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable5 : FastConvolution.Table output5 0 4 := Output5N0
noncomputable def layer5 : FactorCyclo.Layer chart 5 :=
  FactorCyclo.fromSamples (q:=25) (d:=5) (by decide) (by decide) layer3 layer2 false (by simp) samples5
    (fun t ht=>by
      have hi : t < 7 := ht
      simpa only [Nat.zero_add] using sampleTable5.valid t hi)
    (fun r=>ClassProduct.read outputTable5.vals r.val)
    (fun r=>by
      have hi : r.val < 4 := r.isLt
      simpa only [Nat.zero_add] using outputTable5.valid r.val hi)

end PrimePowerAP.Q25FactorD5

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord0 : {v : ℕ // v=Nat.mul (point7 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord1 : {v : ℕ // v=Nat.mul (point7 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord2 : {v : ℕ // v=Nat.mul (point7 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7N0 : FastConvolution.Table point7 0 3 :=
  FastConvolution.push (f:=point7) 0 Sample7NWord0
    (FastConvolution.push (f:=point7) 1 Sample7NWord1
    (FastConvolution.push (f:=point7) 2 Sample7NWord2
    (FastConvolution.empty point7 3)))

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable7 : FastConvolution.Table point7 0 3 := Sample7N0
noncomputable abbrev samples7 := ClassProduct.read sampleTable7.vals
noncomputable abbrev output7 (r : ℕ) := FactorCyclo.output (q:=25) (d:=4) (by decide) (by decide) 7 r samples7

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7NWord0 : {v : ℕ // v=Nat.mul (output7 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7NWord1 : {v : ℕ // v=Nat.mul (output7 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7N0 : FastConvolution.Table output7 0 2 :=
  FastConvolution.push (f:=output7) 0 Output7NWord0
    (FastConvolution.push (f:=output7) 1 Output7NWord1
    (FastConvolution.empty output7 2))

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable7 : FastConvolution.Table output7 0 2 := Output7N0
noncomputable def layer7 : FactorCyclo.Layer chart 7 :=
  FactorCyclo.fromSamples (q:=25) (d:=4) (by decide) (by decide) layer4 layer3 false (by simp) samples7
    (fun t ht=>by
      have hi : t < 3 := ht
      simpa only [Nat.zero_add] using sampleTable7.valid t hi)
    (fun r=>ClassProduct.read outputTable7.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using outputTable7.valid r.val hi)

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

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
noncomputable def Sample5N0 : FastConvolution.Table point5 0 3 :=
  FastConvolution.push (f:=point5) 0 Sample5NWord0
    (FastConvolution.push (f:=point5) 1 Sample5NWord1
    (FastConvolution.push (f:=point5) 2 Sample5NWord2
    (FastConvolution.empty point5 3)))

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable5 : FastConvolution.Table point5 0 3 := Sample5N0
noncomputable abbrev samples5 := ClassProduct.read sampleTable5.vals
noncomputable abbrev output5 (r : ℕ) := FactorCyclo.output (q:=25) (d:=4) (by decide) (by decide) 5 r samples5

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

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
noncomputable def Output5N0 : FastConvolution.Table output5 0 2 :=
  FastConvolution.push (f:=output5) 0 Output5NWord0
    (FastConvolution.push (f:=output5) 1 Output5NWord1
    (FastConvolution.empty output5 2))

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable5 : FastConvolution.Table output5 0 2 := Output5N0
noncomputable def layer5 : FactorCyclo.Layer chart 5 :=
  FactorCyclo.fromSamples (q:=25) (d:=4) (by decide) (by decide) layer3 layer2 false (by simp) samples5
    (fun t ht=>by
      have hi : t < 3 := ht
      simpa only [Nat.zero_add] using sampleTable5.valid t hi)
    (fun r=>ClassProduct.read outputTable5.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using outputTable5.valid r.val hi)

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord0 : {v : ℕ // v=Nat.mul (point4 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord1 : {v : ℕ // v=Nat.mul (point4 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord2 : {v : ℕ // v=Nat.mul (point4 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord3 : {v : ℕ // v=Nat.mul (point4 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord4 : {v : ℕ // v=Nat.mul (point4 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4N0 : FastConvolution.Table point4 0 5 :=
  FastConvolution.push (f:=point4) 0 Sample4NWord0
    (FastConvolution.push (f:=point4) 1 Sample4NWord1
    (FastConvolution.push (f:=point4) 2 Sample4NWord2
    (FastConvolution.push (f:=point4) 3 Sample4NWord3
    (FastConvolution.push (f:=point4) 4 Sample4NWord4
    (FastConvolution.empty point4 5)))))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord5 : {v : ℕ // v=Nat.mul (point4 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord6 : {v : ℕ // v=Nat.mul (point4 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord7 : {v : ℕ // v=Nat.mul (point4 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord8 : {v : ℕ // v=Nat.mul (point4 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord9 : {v : ℕ // v=Nat.mul (point4 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4N5 : FastConvolution.Table point4 5 5 :=
  FastConvolution.push (f:=point4) 5 Sample4NWord5
    (FastConvolution.push (f:=point4) 6 Sample4NWord6
    (FastConvolution.push (f:=point4) 7 Sample4NWord7
    (FastConvolution.push (f:=point4) 8 Sample4NWord8
    (FastConvolution.push (f:=point4) 9 Sample4NWord9
    (FastConvolution.empty point4 10)))))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord10 : {v : ℕ // v=Nat.mul (point4 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord11 : {v : ℕ // v=Nat.mul (point4 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord12 : {v : ℕ // v=Nat.mul (point4 12) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord13 : {v : ℕ // v=Nat.mul (point4 13) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord14 : {v : ℕ // v=Nat.mul (point4 14) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4N10 : FastConvolution.Table point4 10 5 :=
  FastConvolution.push (f:=point4) 10 Sample4NWord10
    (FastConvolution.push (f:=point4) 11 Sample4NWord11
    (FastConvolution.push (f:=point4) 12 Sample4NWord12
    (FastConvolution.push (f:=point4) 13 Sample4NWord13
    (FastConvolution.push (f:=point4) 14 Sample4NWord14
    (FastConvolution.empty point4 15)))))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable4 : FastConvolution.Table point4 0 15 := (FastConvolution.join Sample4N0 (FastConvolution.join Sample4N5 Sample4N10 (by rfl)) (by rfl))
noncomputable abbrev samples4 := ClassProduct.read sampleTable4.vals
noncomputable abbrev output4 (r : ℕ) := FactorCyclo.output (q:=25) (d:=20) (by decide) (by decide) 4 r samples4

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4NWord0 : {v : ℕ // v=Nat.mul (output4 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4NWord1 : {v : ℕ // v=Nat.mul (output4 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4NWord2 : {v : ℕ // v=Nat.mul (output4 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4NWord3 : {v : ℕ // v=Nat.mul (output4 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4NWord4 : {v : ℕ // v=Nat.mul (output4 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4N0 : FastConvolution.Table output4 0 5 :=
  FastConvolution.push (f:=output4) 0 Output4NWord0
    (FastConvolution.push (f:=output4) 1 Output4NWord1
    (FastConvolution.push (f:=output4) 2 Output4NWord2
    (FastConvolution.push (f:=output4) 3 Output4NWord3
    (FastConvolution.push (f:=output4) 4 Output4NWord4
    (FastConvolution.empty output4 5)))))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4NWord5 : {v : ℕ // v=Nat.mul (output4 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4NWord6 : {v : ℕ // v=Nat.mul (output4 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4NWord7 : {v : ℕ // v=Nat.mul (output4 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4N5 : FastConvolution.Table output4 5 3 :=
  FastConvolution.push (f:=output4) 5 Output4NWord5
    (FastConvolution.push (f:=output4) 6 Output4NWord6
    (FastConvolution.push (f:=output4) 7 Output4NWord7
    (FastConvolution.empty output4 8)))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable4 : FastConvolution.Table output4 0 8 := (FastConvolution.join Output4N0 Output4N5 (by rfl))
noncomputable def layer4 : FactorCyclo.Layer chart 4 :=
  FactorCyclo.fromSamples (q:=25) (d:=20) (by decide) (by decide) layer2 layer2 true (fun _=>rfl) samples4
    (fun t ht=>by
      have hi : t < 15 := ht
      simpa only [Nat.zero_add] using sampleTable4.valid t hi)
    (fun r=>ClassProduct.read outputTable4.vals r.val)
    (fun r=>by
      have hi : r.val < 8 := r.isLt
      simpa only [Nat.zero_add] using outputTable4.valid r.val hi)

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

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

end PrimePowerAP.Q25FactorD20
