import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcC
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcD

namespace PrimePowerAP.Q25FactorD20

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

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord6 : {v : ℕ // v=Nat.mul (output2 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord7 : {v : ℕ // v=Nat.mul (output2 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2N6 : FastConvolution.Table output2 6 2 :=
  FastConvolution.push (f:=output2) 6 Output2NWord6
    (FastConvolution.push (f:=output2) 7 Output2NWord7
    (FastConvolution.empty output2 8))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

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

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD10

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

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable2 : FastConvolution.Table output2 0 4 := (FastConvolution.join Output2N0 Output2N3 (by rfl))
noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromSamples (q:=25) (d:=10) (by decide) (by decide) layer1 layer1 true (fun _=>rfl) samples2
    (fun t ht=>by
      have hi : t < 7 := ht
      simpa only [Nat.zero_add] using sampleTable2.valid t hi)
    (fun r=>ClassProduct.read outputTable2.vals r.val)
    (fun r=>by
      have hi : r.val < 4 := r.isLt
      simpa only [Nat.zero_add] using outputTable2.valid r.val hi)

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=25) (d:=10) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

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

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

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
noncomputable def Sample3N4 : FastConvolution.Table point3 4 3 :=
  FastConvolution.push (f:=point3) 4 Sample3NWord4
    (FastConvolution.push (f:=point3) 5 Sample3NWord5
    (FastConvolution.push (f:=point3) 6 Sample3NWord6
    (FastConvolution.empty point3 7)))

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=25) (d:=10) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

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
noncomputable def Sample4N5 : FastConvolution.Table point4 5 2 :=
  FastConvolution.push (f:=point4) 5 Sample4NWord5
    (FastConvolution.push (f:=point4) 6 Sample4NWord6
    (FastConvolution.empty point4 7))

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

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

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable3 : FastConvolution.Table point3 0 7 := (FastConvolution.join Sample3N0 Sample3N4 (by rfl))
noncomputable abbrev samples3 := ClassProduct.read sampleTable3.vals
noncomputable abbrev output3 (r : ℕ) := FactorCyclo.output (q:=25) (d:=10) (by decide) (by decide) 3 r samples3

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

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

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable3 : FastConvolution.Table output3 0 4 := Output3N0
noncomputable def layer3 : FactorCyclo.Layer chart 3 :=
  FactorCyclo.fromSamples (q:=25) (d:=10) (by decide) (by decide) layer2 layer1 false (by simp) samples3
    (fun t ht=>by
      have hi : t < 7 := ht
      simpa only [Nat.zero_add] using sampleTable3.valid t hi)
    (fun r=>ClassProduct.read outputTable3.vals r.val)
    (fun r=>by
      have hi : r.val < 4 := r.isLt
      simpa only [Nat.zero_add] using outputTable3.valid r.val hi)

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point5 := FactorCyclo.point (q:=25) (d:=10) (by decide) (by decide) layer3 layer2 false

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point6 := FactorCyclo.point (q:=25) (d:=10) (by decide) (by decide) layer3 layer3 true

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord0 : {v : ℕ // v=Nat.mul (point6 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord1 : {v : ℕ // v=Nat.mul (point6 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord2 : {v : ℕ // v=Nat.mul (point6 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord3 : {v : ℕ // v=Nat.mul (point6 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord4 : {v : ℕ // v=Nat.mul (point6 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord5 : {v : ℕ // v=Nat.mul (point6 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord6 : {v : ℕ // v=Nat.mul (point6 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6N0 : FastConvolution.Table point6 0 7 :=
  FastConvolution.push (f:=point6) 0 Sample6NWord0
    (FastConvolution.push (f:=point6) 1 Sample6NWord1
    (FastConvolution.push (f:=point6) 2 Sample6NWord2
    (FastConvolution.push (f:=point6) 3 Sample6NWord3
    (FastConvolution.push (f:=point6) 4 Sample6NWord4
    (FastConvolution.push (f:=point6) 5 Sample6NWord5
    (FastConvolution.push (f:=point6) 6 Sample6NWord6
    (FastConvolution.empty point6 7)))))))

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable6 : FastConvolution.Table point6 0 7 := Sample6N0
noncomputable abbrev samples6 := ClassProduct.read sampleTable6.vals
noncomputable abbrev output6 (r : ℕ) := FactorCyclo.output (q:=25) (d:=10) (by decide) (by decide) 6 r samples6

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable4 : FastConvolution.Table point4 0 7 := (FastConvolution.join Sample4N0 Sample4N5 (by rfl))
noncomputable abbrev samples4 := ClassProduct.read sampleTable4.vals
noncomputable abbrev output4 (r : ℕ) := FactorCyclo.output (q:=25) (d:=10) (by decide) (by decide) 4 r samples4

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable2 : FastConvolution.Table output2 0 8 := (FastConvolution.join Output2N0 (FastConvolution.join Output2N3 Output2N6 (by rfl)) (by rfl))
noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromSamples (q:=25) (d:=20) (by decide) (by decide) layer1 layer1 true (fun _=>rfl) samples2
    (fun t ht=>by
      have hi : t < 15 := ht
      simpa only [Nat.zero_add] using sampleTable2.valid t hi)
    (fun r=>ClassProduct.read outputTable2.vals r.val)
    (fun r=>by
      have hi : r.val < 8 := r.isLt
      simpa only [Nat.zero_add] using outputTable2.valid r.val hi)

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=25) (d:=20) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=25) (d:=20) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q25FactorD20
