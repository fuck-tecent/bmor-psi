import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcC
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcD

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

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
noncomputable def Sample2N7 : FastConvolution.Table point2 7 4 :=
  FastConvolution.push (f:=point2) 7 Sample2NWord7
    (FastConvolution.push (f:=point2) 8 Sample2NWord8
    (FastConvolution.push (f:=point2) 9 Sample2NWord9
    (FastConvolution.push (f:=point2) 10 Sample2NWord10
    (FastConvolution.empty point2 11))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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
noncomputable def Sample2NWord6 : {v : ℕ // v=Nat.mul (point2 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N0 : FastConvolution.Table point2 0 7 :=
  FastConvolution.push (f:=point2) 0 Sample2NWord0
    (FastConvolution.push (f:=point2) 1 Sample2NWord1
    (FastConvolution.push (f:=point2) 2 Sample2NWord2
    (FastConvolution.push (f:=point2) 3 Sample2NWord3
    (FastConvolution.push (f:=point2) 4 Sample2NWord4
    (FastConvolution.push (f:=point2) 5 Sample2NWord5
    (FastConvolution.push (f:=point2) 6 Sample2NWord6
    (FastConvolution.empty point2 7)))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable2 : FastConvolution.Table point2 0 11 := (FastConvolution.join Sample2N0 Sample2N7 (by rfl))
noncomputable abbrev samples2 := ClassProduct.read sampleTable2.vals
noncomputable abbrev output2 (r : ℕ) := FactorCyclo.output (q:=49) (d:=14) (by decide) (by decide) 2 r samples2

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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
noncomputable def Output2N0 : FastConvolution.Table output2 0 6 :=
  FastConvolution.push (f:=output2) 0 Output2NWord0
    (FastConvolution.push (f:=output2) 1 Output2NWord1
    (FastConvolution.push (f:=output2) 2 Output2NWord2
    (FastConvolution.push (f:=output2) 3 Output2NWord3
    (FastConvolution.push (f:=output2) 4 Output2NWord4
    (FastConvolution.push (f:=output2) 5 Output2NWord5
    (FastConvolution.empty output2 6))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable2 : FastConvolution.Table output2 0 6 := Output2N0
noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromSamples (q:=49) (d:=14) (by decide) (by decide) layer1 layer1 true (fun _=>rfl) samples2
    (fun t ht=>by
      have hi : t < 11 := ht
      simpa only [Nat.zero_add] using sampleTable2.valid t hi)
    (fun r=>ClassProduct.read outputTable2.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using outputTable2.valid r.val hi)

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=49) (d:=14) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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
noncomputable def Sample4N0 : FastConvolution.Table point4 0 10 :=
  FastConvolution.push (f:=point4) 0 Sample4NWord0
    (FastConvolution.push (f:=point4) 1 Sample4NWord1
    (FastConvolution.push (f:=point4) 2 Sample4NWord2
    (FastConvolution.push (f:=point4) 3 Sample4NWord3
    (FastConvolution.push (f:=point4) 4 Sample4NWord4
    (FastConvolution.push (f:=point4) 5 Sample4NWord5
    (FastConvolution.push (f:=point4) 6 Sample4NWord6
    (FastConvolution.push (f:=point4) 7 Sample4NWord7
    (FastConvolution.push (f:=point4) 8 Sample4NWord8
    (FastConvolution.push (f:=point4) 9 Sample4NWord9
    (FastConvolution.empty point4 10))))))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable4 : FastConvolution.Table point4 0 11 := (FastConvolution.join Sample4N0 Sample4N10 (by rfl))
noncomputable abbrev samples4 := ClassProduct.read sampleTable4.vals
noncomputable abbrev output4 (r : ℕ) := FactorCyclo.output (q:=49) (d:=14) (by decide) (by decide) 4 r samples4

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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
noncomputable def Output4NWord5 : {v : ℕ // v=Nat.mul (output4 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4N0 : FastConvolution.Table output4 0 6 :=
  FastConvolution.push (f:=output4) 0 Output4NWord0
    (FastConvolution.push (f:=output4) 1 Output4NWord1
    (FastConvolution.push (f:=output4) 2 Output4NWord2
    (FastConvolution.push (f:=output4) 3 Output4NWord3
    (FastConvolution.push (f:=output4) 4 Output4NWord4
    (FastConvolution.push (f:=output4) 5 Output4NWord5
    (FastConvolution.empty output4 6))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable4 : FastConvolution.Table output4 0 6 := Output4N0
noncomputable def layer4 : FactorCyclo.Layer chart 4 :=
  FactorCyclo.fromSamples (q:=49) (d:=14) (by decide) (by decide) layer2 layer2 true (fun _=>rfl) samples4
    (fun t ht=>by
      have hi : t < 11 := ht
      simpa only [Nat.zero_add] using sampleTable4.valid t hi)
    (fun r=>ClassProduct.read outputTable4.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using outputTable4.valid r.val hi)

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=49) (d:=14) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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
noncomputable def Sample3N0 : FastConvolution.Table point3 0 8 :=
  FastConvolution.push (f:=point3) 0 Sample3NWord0
    (FastConvolution.push (f:=point3) 1 Sample3NWord1
    (FastConvolution.push (f:=point3) 2 Sample3NWord2
    (FastConvolution.push (f:=point3) 3 Sample3NWord3
    (FastConvolution.push (f:=point3) 4 Sample3NWord4
    (FastConvolution.push (f:=point3) 5 Sample3NWord5
    (FastConvolution.push (f:=point3) 6 Sample3NWord6
    (FastConvolution.push (f:=point3) 7 Sample3NWord7
    (FastConvolution.empty point3 8))))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable3 : FastConvolution.Table point3 0 11 := (FastConvolution.join Sample3N0 Sample3N8 (by rfl))
noncomputable abbrev samples3 := ClassProduct.read sampleTable3.vals
noncomputable abbrev output3 (r : ℕ) := FactorCyclo.output (q:=49) (d:=14) (by decide) (by decide) 3 r samples3

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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
noncomputable def Output3N0 : FastConvolution.Table output3 0 6 :=
  FastConvolution.push (f:=output3) 0 Output3NWord0
    (FastConvolution.push (f:=output3) 1 Output3NWord1
    (FastConvolution.push (f:=output3) 2 Output3NWord2
    (FastConvolution.push (f:=output3) 3 Output3NWord3
    (FastConvolution.push (f:=output3) 4 Output3NWord4
    (FastConvolution.push (f:=output3) 5 Output3NWord5
    (FastConvolution.empty output3 6))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable3 : FastConvolution.Table output3 0 6 := Output3N0
noncomputable def layer3 : FactorCyclo.Layer chart 3 :=
  FactorCyclo.fromSamples (q:=49) (d:=14) (by decide) (by decide) layer2 layer1 false (by simp) samples3
    (fun t ht=>by
      have hi : t < 11 := ht
      simpa only [Nat.zero_add] using sampleTable3.valid t hi)
    (fun r=>ClassProduct.read outputTable3.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using outputTable3.valid r.val hi)

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point7 := FactorCyclo.point (q:=49) (d:=14) (by decide) (by decide) layer4 layer3 false

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point5 := FactorCyclo.point (q:=49) (d:=14) (by decide) (by decide) layer3 layer2 false

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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
noncomputable def Sample5N0 : FastConvolution.Table point5 0 11 :=
  FastConvolution.push (f:=point5) 0 Sample5NWord0
    (FastConvolution.push (f:=point5) 1 Sample5NWord1
    (FastConvolution.push (f:=point5) 2 Sample5NWord2
    (FastConvolution.push (f:=point5) 3 Sample5NWord3
    (FastConvolution.push (f:=point5) 4 Sample5NWord4
    (FastConvolution.push (f:=point5) 5 Sample5NWord5
    (FastConvolution.push (f:=point5) 6 Sample5NWord6
    (FastConvolution.push (f:=point5) 7 Sample5NWord7
    (FastConvolution.push (f:=point5) 8 Sample5NWord8
    (FastConvolution.push (f:=point5) 9 Sample5NWord9
    (FastConvolution.push (f:=point5) 10 Sample5NWord10
    (FastConvolution.empty point5 11)))))))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point6 := FactorCyclo.point (q:=49) (d:=14) (by decide) (by decide) layer3 layer3 true

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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
noncomputable def Sample6NWord7 : {v : ℕ // v=Nat.mul (point6 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord8 : {v : ℕ // v=Nat.mul (point6 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord9 : {v : ℕ // v=Nat.mul (point6 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord10 : {v : ℕ // v=Nat.mul (point6 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6N0 : FastConvolution.Table point6 0 11 :=
  FastConvolution.push (f:=point6) 0 Sample6NWord0
    (FastConvolution.push (f:=point6) 1 Sample6NWord1
    (FastConvolution.push (f:=point6) 2 Sample6NWord2
    (FastConvolution.push (f:=point6) 3 Sample6NWord3
    (FastConvolution.push (f:=point6) 4 Sample6NWord4
    (FastConvolution.push (f:=point6) 5 Sample6NWord5
    (FastConvolution.push (f:=point6) 6 Sample6NWord6
    (FastConvolution.push (f:=point6) 7 Sample6NWord7
    (FastConvolution.push (f:=point6) 8 Sample6NWord8
    (FastConvolution.push (f:=point6) 9 Sample6NWord9
    (FastConvolution.push (f:=point6) 10 Sample6NWord10
    (FastConvolution.empty point6 11)))))))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable5 : FastConvolution.Table point5 0 11 := Sample5N0
noncomputable abbrev samples5 := ClassProduct.read sampleTable5.vals
noncomputable abbrev output5 (r : ℕ) := FactorCyclo.output (q:=49) (d:=14) (by decide) (by decide) 5 r samples5

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable6 : FastConvolution.Table point6 0 11 := Sample6N0
noncomputable abbrev samples6 := ClassProduct.read sampleTable6.vals
noncomputable abbrev output6 (r : ℕ) := FactorCyclo.output (q:=49) (d:=14) (by decide) (by decide) 6 r samples6

end PrimePowerAP.Q49FactorD14
