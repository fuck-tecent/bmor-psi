import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcC
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcD
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcE
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcF
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcH

namespace PrimePowerAP.Q49FactorD21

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
noncomputable def InitialWord3 : {v : ℕ // v=Nat.mul (initWord 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord4 : {v : ℕ // v=Nat.mul (initWord 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord5 : {v : ℕ // v=Nat.mul (initWord 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Initial0 : FastConvolution.Table initWord 0 6 :=
  FastConvolution.push (f:=initWord) 0 InitialWord0
    (FastConvolution.push (f:=initWord) 1 InitialWord1
    (FastConvolution.push (f:=initWord) 2 InitialWord2
    (FastConvolution.push (f:=initWord) 3 InitialWord3
    (FastConvolution.push (f:=initWord) 4 InitialWord4
    (FastConvolution.push (f:=initWord) 5 InitialWord5
    (FastConvolution.empty initWord 6))))))

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 12 := (FastConvolution.join Initial0 Initial6 (by rfl))
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q49Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 12 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=49) (d:=21) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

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

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord21 : {v : ℕ // v=Nat.mul (point2 21) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord22 : {v : ℕ // v=Nat.mul (point2 22) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N21 : FastConvolution.Table point2 21 2 :=
  FastConvolution.push (f:=point2) 21 Sample2NWord21
    (FastConvolution.push (f:=point2) 22 Sample2NWord22
    (FastConvolution.empty point2 23))

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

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

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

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

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable2 : FastConvolution.Table point2 0 23 := (FastConvolution.join Sample2N0 (FastConvolution.join Sample2N7 (FastConvolution.join Sample2N14 Sample2N21 (by rfl)) (by rfl)) (by rfl))
noncomputable abbrev samples2 := ClassProduct.read sampleTable2.vals
noncomputable abbrev output2 (r : ℕ) := FactorCyclo.output (q:=49) (d:=21) (by decide) (by decide) 2 r samples2

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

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

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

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

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable2 : FastConvolution.Table output2 0 12 := (FastConvolution.join Output2N0 Output2N7 (by rfl))
noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromSamples (q:=49) (d:=21) (by decide) (by decide) layer1 layer1 true (fun _=>rfl) samples2
    (fun t ht=>by
      have hi : t < 23 := ht
      simpa only [Nat.zero_add] using sampleTable2.valid t hi)
    (fun r=>ClassProduct.read outputTable2.vals r.val)
    (fun r=>by
      have hi : r.val < 12 := r.isLt
      simpa only [Nat.zero_add] using outputTable2.valid r.val hi)

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=49) (d:=21) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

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

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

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

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic FactorCyclo ComponentCyclo

private theorem divisorCases2 : ∀ d ∈ (42:ℕ).divisors, d=1 ∨ d=2 ∨ d=3 ∨ d=6 ∨ d=7 ∨ d=14 ∨ d=21 ∨ d=42 := by decide +kernel
noncomputable def layers2 (d : ℕ) (hd : d ∣ Cyclic.size 49) :
    FactorCyclo.Layer (ComponentCyclo.table 49 d (by decide) hd) 2 := by
  by_cases e1 : d=1
  · subst d
    exact Q49FactorD1.layer2
  by_cases e2 : d=2
  · subst d
    exact Q49FactorD2.layer2
  by_cases e3 : d=3
  · subst d
    exact Q49FactorD3.layer2
  by_cases e6 : d=6
  · subst d
    exact Q49FactorD6.layer2
  by_cases e7 : d=7
  · subst d
    exact Q49FactorD7.layer2
  by_cases e14 : d=14
  · subst d
    exact Q49FactorD14.layer2
  by_cases e21 : d=21
  · subst d
    exact Q49FactorD21.layer2
  by_cases e42 : d=42
  · subst d
    exact Q49FactorD42.layer2
  have h := divisorCases2 d (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
  exact False.elim (by omega)
noncomputable abbrev coordinates2 := FactorCyclo.combinedData (by decide : HistBank.Good 49) layers2
noncomputable def exact2 : ClassProduct.Rows 49 2 :=
  TraceIdentities.rows (by decide) coordinates2 (FactorCyclo.asValid (by decide) layers2)
noncomputable abbrev recovered2 := (exact2).data

noncomputable def c2 : ClassProduct.Rows 49 2 := exact2

end PrimePowerAP.Q49Family

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=49) (d:=21) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q49FactorD21
