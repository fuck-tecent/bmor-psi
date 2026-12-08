import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcB
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcC

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord0 : {v : ℕ // v=Nat.mul (point2 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord1 : {v : ℕ // v=Nat.mul (point2 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord2 : {v : ℕ // v=Nat.mul (point2 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N0 : FastConvolution.Table point2 0 3 :=
  FastConvolution.push (f:=point2) 0 Sample2NWord0
    (FastConvolution.push (f:=point2) 1 Sample2NWord1
    (FastConvolution.push (f:=point2) 2 Sample2NWord2
    (FastConvolution.empty point2 3)))

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable2 : FastConvolution.Table point2 0 3 := Sample2N0
noncomputable abbrev samples2 := ClassProduct.read sampleTable2.vals
noncomputable abbrev output2 (r : ℕ) := FactorCyclo.output (q:=25) (d:=4) (by decide) (by decide) 2 r samples2

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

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
noncomputable def Output2N0 : FastConvolution.Table output2 0 2 :=
  FastConvolution.push (f:=output2) 0 Output2NWord0
    (FastConvolution.push (f:=output2) 1 Output2NWord1
    (FastConvolution.empty output2 2))

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable2 : FastConvolution.Table output2 0 2 := Output2N0
noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromSamples (q:=25) (d:=4) (by decide) (by decide) layer1 layer1 true (fun _=>rfl) samples2
    (fun t ht=>by
      have hi : t < 3 := ht
      simpa only [Nat.zero_add] using sampleTable2.valid t hi)
    (fun r=>ClassProduct.read outputTable2.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using outputTable2.valid r.val hi)

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=25) (d:=4) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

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
noncomputable def Sample3N0 : FastConvolution.Table point3 0 3 :=
  FastConvolution.push (f:=point3) 0 Sample3NWord0
    (FastConvolution.push (f:=point3) 1 Sample3NWord1
    (FastConvolution.push (f:=point3) 2 Sample3NWord2
    (FastConvolution.empty point3 3)))

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=25) (d:=4) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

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
noncomputable def Sample4N0 : FastConvolution.Table point4 0 3 :=
  FastConvolution.push (f:=point4) 0 Sample4NWord0
    (FastConvolution.push (f:=point4) 1 Sample4NWord1
    (FastConvolution.push (f:=point4) 2 Sample4NWord2
    (FastConvolution.empty point4 3)))

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable4 : FastConvolution.Table point4 0 3 := Sample4N0
noncomputable abbrev samples4 := ClassProduct.read sampleTable4.vals
noncomputable abbrev output4 (r : ℕ) := FactorCyclo.output (q:=25) (d:=4) (by decide) (by decide) 4 r samples4

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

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
noncomputable def Output4N0 : FastConvolution.Table output4 0 2 :=
  FastConvolution.push (f:=output4) 0 Output4NWord0
    (FastConvolution.push (f:=output4) 1 Output4NWord1
    (FastConvolution.empty output4 2))

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable3 : FastConvolution.Table point3 0 3 := Sample3N0
noncomputable abbrev samples3 := ClassProduct.read sampleTable3.vals
noncomputable abbrev output3 (r : ℕ) := FactorCyclo.output (q:=25) (d:=4) (by decide) (by decide) 3 r samples3

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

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
noncomputable def Output3N0 : FastConvolution.Table output3 0 2 :=
  FastConvolution.push (f:=output3) 0 Output3NWord0
    (FastConvolution.push (f:=output3) 1 Output3NWord1
    (FastConvolution.empty output3 2))

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable4 : FastConvolution.Table output4 0 2 := Output4N0
noncomputable def layer4 : FactorCyclo.Layer chart 4 :=
  FactorCyclo.fromSamples (q:=25) (d:=4) (by decide) (by decide) layer2 layer2 true (fun _=>rfl) samples4
    (fun t ht=>by
      have hi : t < 3 := ht
      simpa only [Nat.zero_add] using sampleTable4.valid t hi)
    (fun r=>ClassProduct.read outputTable4.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using outputTable4.valid r.val hi)

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord0 : {v : ℕ // v=Nat.mul (initWord 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord1 : {v : ℕ // v=Nat.mul (initWord 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord2 : {v : ℕ // v=Nat.mul (initWord 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Initial0 : FastConvolution.Table initWord 0 3 :=
  FastConvolution.push (f:=initWord) 0 InitialWord0
    (FastConvolution.push (f:=initWord) 1 InitialWord1
    (FastConvolution.push (f:=initWord) 2 InitialWord2
    (FastConvolution.empty initWord 3)))

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 4 := (FastConvolution.join Initial0 Initial3 (by rfl))
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q25Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 4 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=25) (d:=10) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord6 : {v : ℕ // v=Nat.mul (point2 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N6 : FastConvolution.Table point2 6 1 :=
  FastConvolution.push (f:=point2) 6 Sample2NWord6
    (FastConvolution.empty point2 7)

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord0 : {v : ℕ // v=Nat.mul (point2 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord1 : {v : ℕ // v=Nat.mul (point2 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord2 : {v : ℕ // v=Nat.mul (point2 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N0 : FastConvolution.Table point2 0 3 :=
  FastConvolution.push (f:=point2) 0 Sample2NWord0
    (FastConvolution.push (f:=point2) 1 Sample2NWord1
    (FastConvolution.push (f:=point2) 2 Sample2NWord2
    (FastConvolution.empty point2 3)))

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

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

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD20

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
noncomputable def Sample2NWord11 : {v : ℕ // v=Nat.mul (point2 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N9 : FastConvolution.Table point2 9 3 :=
  FastConvolution.push (f:=point2) 9 Sample2NWord9
    (FastConvolution.push (f:=point2) 10 Sample2NWord10
    (FastConvolution.push (f:=point2) 11 Sample2NWord11
    (FastConvolution.empty point2 12)))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable2 : FastConvolution.Table point2 0 15 := (FastConvolution.join Sample2N0 (FastConvolution.join Sample2N3 (FastConvolution.join Sample2N6 (FastConvolution.join Sample2N9 Sample2N12 (by rfl)) (by rfl)) (by rfl)) (by rfl))
noncomputable abbrev samples2 := ClassProduct.read sampleTable2.vals
noncomputable abbrev output2 (r : ℕ) := FactorCyclo.output (q:=25) (d:=20) (by decide) (by decide) 2 r samples2

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable2 : FastConvolution.Table point2 0 7 := (FastConvolution.join Sample2N0 (FastConvolution.join Sample2N3 Sample2N6 (by rfl)) (by rfl))
noncomputable abbrev samples2 := ClassProduct.read sampleTable2.vals
noncomputable abbrev output2 (r : ℕ) := FactorCyclo.output (q:=25) (d:=10) (by decide) (by decide) 2 r samples2

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord3 : {v : ℕ // v=Nat.mul (output2 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2N3 : FastConvolution.Table output2 3 1 :=
  FastConvolution.push (f:=output2) 3 Output2NWord3
    (FastConvolution.empty output2 4)

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable3 : FastConvolution.Table output3 0 2 := Output3N0
noncomputable def layer3 : FactorCyclo.Layer chart 3 :=
  FactorCyclo.fromSamples (q:=25) (d:=4) (by decide) (by decide) layer2 layer1 false (by simp) samples3
    (fun t ht=>by
      have hi : t < 3 := ht
      simpa only [Nat.zero_add] using sampleTable3.valid t hi)
    (fun r=>ClassProduct.read outputTable3.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using outputTable3.valid r.val hi)

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point5 := FactorCyclo.point (q:=25) (d:=4) (by decide) (by decide) layer3 layer2 false

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point6 := FactorCyclo.point (q:=25) (d:=4) (by decide) (by decide) layer3 layer3 true

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point7 := FactorCyclo.point (q:=25) (d:=4) (by decide) (by decide) layer4 layer3 false

end PrimePowerAP.Q25FactorD4
