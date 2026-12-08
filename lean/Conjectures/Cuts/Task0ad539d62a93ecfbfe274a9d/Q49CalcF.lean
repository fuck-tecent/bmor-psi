import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcD
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcE

namespace PrimePowerAP.Q49FactorD14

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
noncomputable def Output5N0 : FastConvolution.Table output5 0 6 :=
  FastConvolution.push (f:=output5) 0 Output5NWord0
    (FastConvolution.push (f:=output5) 1 Output5NWord1
    (FastConvolution.push (f:=output5) 2 Output5NWord2
    (FastConvolution.push (f:=output5) 3 Output5NWord3
    (FastConvolution.push (f:=output5) 4 Output5NWord4
    (FastConvolution.push (f:=output5) 5 Output5NWord5
    (FastConvolution.empty output5 6))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable5 : FastConvolution.Table output5 0 6 := Output5N0
noncomputable def layer5 : FactorCyclo.Layer chart 5 :=
  FactorCyclo.fromSamples (q:=49) (d:=14) (by decide) (by decide) layer3 layer2 false (by simp) samples5
    (fun t ht=>by
      have hi : t < 11 := ht
      simpa only [Nat.zero_add] using sampleTable5.valid t hi)
    (fun r=>ClassProduct.read outputTable5.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using outputTable5.valid r.val hi)

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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
noncomputable def Sample7NWord3 : {v : ℕ // v=Nat.mul (point7 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord4 : {v : ℕ // v=Nat.mul (point7 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord5 : {v : ℕ // v=Nat.mul (point7 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord6 : {v : ℕ // v=Nat.mul (point7 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord7 : {v : ℕ // v=Nat.mul (point7 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord8 : {v : ℕ // v=Nat.mul (point7 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord9 : {v : ℕ // v=Nat.mul (point7 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord10 : {v : ℕ // v=Nat.mul (point7 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7N0 : FastConvolution.Table point7 0 11 :=
  FastConvolution.push (f:=point7) 0 Sample7NWord0
    (FastConvolution.push (f:=point7) 1 Sample7NWord1
    (FastConvolution.push (f:=point7) 2 Sample7NWord2
    (FastConvolution.push (f:=point7) 3 Sample7NWord3
    (FastConvolution.push (f:=point7) 4 Sample7NWord4
    (FastConvolution.push (f:=point7) 5 Sample7NWord5
    (FastConvolution.push (f:=point7) 6 Sample7NWord6
    (FastConvolution.push (f:=point7) 7 Sample7NWord7
    (FastConvolution.push (f:=point7) 8 Sample7NWord8
    (FastConvolution.push (f:=point7) 9 Sample7NWord9
    (FastConvolution.push (f:=point7) 10 Sample7NWord10
    (FastConvolution.empty point7 11)))))))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6NWord0 : {v : ℕ // v=Nat.mul (output6 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6NWord1 : {v : ℕ // v=Nat.mul (output6 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6NWord2 : {v : ℕ // v=Nat.mul (output6 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6NWord3 : {v : ℕ // v=Nat.mul (output6 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6NWord4 : {v : ℕ // v=Nat.mul (output6 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6NWord5 : {v : ℕ // v=Nat.mul (output6 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6N0 : FastConvolution.Table output6 0 6 :=
  FastConvolution.push (f:=output6) 0 Output6NWord0
    (FastConvolution.push (f:=output6) 1 Output6NWord1
    (FastConvolution.push (f:=output6) 2 Output6NWord2
    (FastConvolution.push (f:=output6) 3 Output6NWord3
    (FastConvolution.push (f:=output6) 4 Output6NWord4
    (FastConvolution.push (f:=output6) 5 Output6NWord5
    (FastConvolution.empty output6 6))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable6 : FastConvolution.Table output6 0 6 := Output6N0
noncomputable def layer6 : FactorCyclo.Layer chart 6 :=
  FactorCyclo.fromSamples (q:=49) (d:=14) (by decide) (by decide) layer3 layer3 true (fun _=>rfl) samples6
    (fun t ht=>by
      have hi : t < 11 := ht
      simpa only [Nat.zero_add] using sampleTable6.valid t hi)
    (fun r=>ClassProduct.read outputTable6.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using outputTable6.valid r.val hi)

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable7 : FastConvolution.Table point7 0 11 := Sample7N0
noncomputable abbrev samples7 := ClassProduct.read sampleTable7.vals
noncomputable abbrev output7 (r : ℕ) := FactorCyclo.output (q:=49) (d:=14) (by decide) (by decide) 7 r samples7

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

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
noncomputable def Output7NWord2 : {v : ℕ // v=Nat.mul (output7 2) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7NWord3 : {v : ℕ // v=Nat.mul (output7 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7NWord4 : {v : ℕ // v=Nat.mul (output7 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7NWord5 : {v : ℕ // v=Nat.mul (output7 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7N0 : FastConvolution.Table output7 0 6 :=
  FastConvolution.push (f:=output7) 0 Output7NWord0
    (FastConvolution.push (f:=output7) 1 Output7NWord1
    (FastConvolution.push (f:=output7) 2 Output7NWord2
    (FastConvolution.push (f:=output7) 3 Output7NWord3
    (FastConvolution.push (f:=output7) 4 Output7NWord4
    (FastConvolution.push (f:=output7) 5 Output7NWord5
    (FastConvolution.empty output7 6))))))

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable7 : FastConvolution.Table output7 0 6 := Output7N0
noncomputable def layer7 : FactorCyclo.Layer chart 7 :=
  FactorCyclo.fromSamples (q:=49) (d:=14) (by decide) (by decide) layer4 layer3 false (by simp) samples7
    (fun t ht=>by
      have hi : t < 11 := ht
      simpa only [Nat.zero_add] using sampleTable7.valid t hi)
    (fun r=>ClassProduct.read outputTable7.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using outputTable7.valid r.val hi)

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD42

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
noncomputable def Sample2NWord11 : {v : ℕ // v=Nat.mul (point2 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord12 : {v : ℕ // v=Nat.mul (point2 12) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord13 : {v : ℕ // v=Nat.mul (point2 13) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N7 : FastConvolution.Table point2 7 7 :=
  FastConvolution.push (f:=point2) 7 Sample2NWord7
    (FastConvolution.push (f:=point2) 8 Sample2NWord8
    (FastConvolution.push (f:=point2) 9 Sample2NWord9
    (FastConvolution.push (f:=point2) 10 Sample2NWord10
    (FastConvolution.push (f:=point2) 11 Sample2NWord11
    (FastConvolution.push (f:=point2) 12 Sample2NWord12
    (FastConvolution.push (f:=point2) 13 Sample2NWord13
    (FastConvolution.empty point2 14)))))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord14 : {v : ℕ // v=Nat.mul (point2 14) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord15 : {v : ℕ // v=Nat.mul (point2 15) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord16 : {v : ℕ // v=Nat.mul (point2 16) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord17 : {v : ℕ // v=Nat.mul (point2 17) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord18 : {v : ℕ // v=Nat.mul (point2 18) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord19 : {v : ℕ // v=Nat.mul (point2 19) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord20 : {v : ℕ // v=Nat.mul (point2 20) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N14 : FastConvolution.Table point2 14 7 :=
  FastConvolution.push (f:=point2) 14 Sample2NWord14
    (FastConvolution.push (f:=point2) 15 Sample2NWord15
    (FastConvolution.push (f:=point2) 16 Sample2NWord16
    (FastConvolution.push (f:=point2) 17 Sample2NWord17
    (FastConvolution.push (f:=point2) 18 Sample2NWord18
    (FastConvolution.push (f:=point2) 19 Sample2NWord19
    (FastConvolution.push (f:=point2) 20 Sample2NWord20
    (FastConvolution.empty point2 21)))))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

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

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable2 : FastConvolution.Table point2 0 23 := (FastConvolution.join Sample2N0 (FastConvolution.join Sample2N7 (FastConvolution.join Sample2N14 Sample2N21 (by rfl)) (by rfl)) (by rfl))
noncomputable abbrev samples2 := ClassProduct.read sampleTable2.vals
noncomputable abbrev output2 (r : ℕ) := FactorCyclo.output (q:=49) (d:=42) (by decide) (by decide) 2 r samples2

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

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
noncomputable def Output2NWord6 : {v : ℕ // v=Nat.mul (output2 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2N0 : FastConvolution.Table output2 0 7 :=
  FastConvolution.push (f:=output2) 0 Output2NWord0
    (FastConvolution.push (f:=output2) 1 Output2NWord1
    (FastConvolution.push (f:=output2) 2 Output2NWord2
    (FastConvolution.push (f:=output2) 3 Output2NWord3
    (FastConvolution.push (f:=output2) 4 Output2NWord4
    (FastConvolution.push (f:=output2) 5 Output2NWord5
    (FastConvolution.push (f:=output2) 6 Output2NWord6
    (FastConvolution.empty output2 7)))))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord7 : {v : ℕ // v=Nat.mul (output2 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord8 : {v : ℕ // v=Nat.mul (output2 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord9 : {v : ℕ // v=Nat.mul (output2 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord10 : {v : ℕ // v=Nat.mul (output2 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2NWord11 : {v : ℕ // v=Nat.mul (output2 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output2N7 : FastConvolution.Table output2 7 5 :=
  FastConvolution.push (f:=output2) 7 Output2NWord7
    (FastConvolution.push (f:=output2) 8 Output2NWord8
    (FastConvolution.push (f:=output2) 9 Output2NWord9
    (FastConvolution.push (f:=output2) 10 Output2NWord10
    (FastConvolution.push (f:=output2) 11 Output2NWord11
    (FastConvolution.empty output2 12)))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable2 : FastConvolution.Table output2 0 12 := (FastConvolution.join Output2N0 Output2N7 (by rfl))
noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromSamples (q:=49) (d:=42) (by decide) (by decide) layer1 layer1 true (fun _=>rfl) samples2
    (fun t ht=>by
      have hi : t < 23 := ht
      simpa only [Nat.zero_add] using sampleTable2.valid t hi)
    (fun r=>ClassProduct.read outputTable2.vals r.val)
    (fun r=>by
      have hi : r.val < 12 := r.isLt
      simpa only [Nat.zero_add] using outputTable2.valid r.val hi)

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=49) (d:=42) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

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
noncomputable def Sample4NWord15 : {v : ℕ // v=Nat.mul (point4 15) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord16 : {v : ℕ // v=Nat.mul (point4 16) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord17 : {v : ℕ // v=Nat.mul (point4 17) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord18 : {v : ℕ // v=Nat.mul (point4 18) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord19 : {v : ℕ // v=Nat.mul (point4 19) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4N10 : FastConvolution.Table point4 10 10 :=
  FastConvolution.push (f:=point4) 10 Sample4NWord10
    (FastConvolution.push (f:=point4) 11 Sample4NWord11
    (FastConvolution.push (f:=point4) 12 Sample4NWord12
    (FastConvolution.push (f:=point4) 13 Sample4NWord13
    (FastConvolution.push (f:=point4) 14 Sample4NWord14
    (FastConvolution.push (f:=point4) 15 Sample4NWord15
    (FastConvolution.push (f:=point4) 16 Sample4NWord16
    (FastConvolution.push (f:=point4) 17 Sample4NWord17
    (FastConvolution.push (f:=point4) 18 Sample4NWord18
    (FastConvolution.push (f:=point4) 19 Sample4NWord19
    (FastConvolution.empty point4 20))))))))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord20 : {v : ℕ // v=Nat.mul (point4 20) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord21 : {v : ℕ // v=Nat.mul (point4 21) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord22 : {v : ℕ // v=Nat.mul (point4 22) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4N20 : FastConvolution.Table point4 20 3 :=
  FastConvolution.push (f:=point4) 20 Sample4NWord20
    (FastConvolution.push (f:=point4) 21 Sample4NWord21
    (FastConvolution.push (f:=point4) 22 Sample4NWord22
    (FastConvolution.empty point4 23)))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=49) (d:=42) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD6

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

end PrimePowerAP.Q49FactorD6

namespace PrimePowerAP.Q49FactorD6

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable2 : FastConvolution.Table point2 0 3 := Sample2N0
noncomputable abbrev samples2 := ClassProduct.read sampleTable2.vals
noncomputable abbrev output2 (r : ℕ) := FactorCyclo.output (q:=49) (d:=6) (by decide) (by decide) 2 r samples2

end PrimePowerAP.Q49FactorD6
