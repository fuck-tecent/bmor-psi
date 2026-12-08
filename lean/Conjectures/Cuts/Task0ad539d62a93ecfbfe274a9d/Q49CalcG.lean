import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcF

namespace PrimePowerAP.Q49FactorD42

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

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable4 : FastConvolution.Table point4 0 23 := (FastConvolution.join Sample4N0 (FastConvolution.join Sample4N10 Sample4N20 (by rfl)) (by rfl))
noncomputable abbrev samples4 := ClassProduct.read sampleTable4.vals
noncomputable abbrev output4 (r : ℕ) := FactorCyclo.output (q:=49) (d:=42) (by decide) (by decide) 4 r samples4

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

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
noncomputable def Output4NWord8 : {v : ℕ // v=Nat.mul (output4 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4NWord9 : {v : ℕ // v=Nat.mul (output4 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4N0 : FastConvolution.Table output4 0 10 :=
  FastConvolution.push (f:=output4) 0 Output4NWord0
    (FastConvolution.push (f:=output4) 1 Output4NWord1
    (FastConvolution.push (f:=output4) 2 Output4NWord2
    (FastConvolution.push (f:=output4) 3 Output4NWord3
    (FastConvolution.push (f:=output4) 4 Output4NWord4
    (FastConvolution.push (f:=output4) 5 Output4NWord5
    (FastConvolution.push (f:=output4) 6 Output4NWord6
    (FastConvolution.push (f:=output4) 7 Output4NWord7
    (FastConvolution.push (f:=output4) 8 Output4NWord8
    (FastConvolution.push (f:=output4) 9 Output4NWord9
    (FastConvolution.empty output4 10))))))))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4NWord10 : {v : ℕ // v=Nat.mul (output4 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4NWord11 : {v : ℕ // v=Nat.mul (output4 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output4N10 : FastConvolution.Table output4 10 2 :=
  FastConvolution.push (f:=output4) 10 Output4NWord10
    (FastConvolution.push (f:=output4) 11 Output4NWord11
    (FastConvolution.empty output4 12))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable4 : FastConvolution.Table output4 0 12 := (FastConvolution.join Output4N0 Output4N10 (by rfl))
noncomputable def layer4 : FactorCyclo.Layer chart 4 :=
  FactorCyclo.fromSamples (q:=49) (d:=42) (by decide) (by decide) layer2 layer2 true (fun _=>rfl) samples4
    (fun t ht=>by
      have hi : t < 23 := ht
      simpa only [Nat.zero_add] using sampleTable4.valid t hi)
    (fun r=>ClassProduct.read outputTable4.vals r.val)
    (fun r=>by
      have hi : r.val < 12 := r.isLt
      simpa only [Nat.zero_add] using outputTable4.valid r.val hi)

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord16 : {v : ℕ // v=Nat.mul (point3 16) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord17 : {v : ℕ // v=Nat.mul (point3 17) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord18 : {v : ℕ // v=Nat.mul (point3 18) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord19 : {v : ℕ // v=Nat.mul (point3 19) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord20 : {v : ℕ // v=Nat.mul (point3 20) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord21 : {v : ℕ // v=Nat.mul (point3 21) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord22 : {v : ℕ // v=Nat.mul (point3 22) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3N16 : FastConvolution.Table point3 16 7 :=
  FastConvolution.push (f:=point3) 16 Sample3NWord16
    (FastConvolution.push (f:=point3) 17 Sample3NWord17
    (FastConvolution.push (f:=point3) 18 Sample3NWord18
    (FastConvolution.push (f:=point3) 19 Sample3NWord19
    (FastConvolution.push (f:=point3) 20 Sample3NWord20
    (FastConvolution.push (f:=point3) 21 Sample3NWord21
    (FastConvolution.push (f:=point3) 22 Sample3NWord22
    (FastConvolution.empty point3 23)))))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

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

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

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
noncomputable def Sample3NWord15 : {v : ℕ // v=Nat.mul (point3 15) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3N8 : FastConvolution.Table point3 8 8 :=
  FastConvolution.push (f:=point3) 8 Sample3NWord8
    (FastConvolution.push (f:=point3) 9 Sample3NWord9
    (FastConvolution.push (f:=point3) 10 Sample3NWord10
    (FastConvolution.push (f:=point3) 11 Sample3NWord11
    (FastConvolution.push (f:=point3) 12 Sample3NWord12
    (FastConvolution.push (f:=point3) 13 Sample3NWord13
    (FastConvolution.push (f:=point3) 14 Sample3NWord14
    (FastConvolution.push (f:=point3) 15 Sample3NWord15
    (FastConvolution.empty point3 16))))))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable3 : FastConvolution.Table point3 0 23 := (FastConvolution.join Sample3N0 (FastConvolution.join Sample3N8 Sample3N16 (by rfl)) (by rfl))
noncomputable abbrev samples3 := ClassProduct.read sampleTable3.vals
noncomputable abbrev output3 (r : ℕ) := FactorCyclo.output (q:=49) (d:=42) (by decide) (by decide) 3 r samples3

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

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
noncomputable def Output3N0 : FastConvolution.Table output3 0 8 :=
  FastConvolution.push (f:=output3) 0 Output3NWord0
    (FastConvolution.push (f:=output3) 1 Output3NWord1
    (FastConvolution.push (f:=output3) 2 Output3NWord2
    (FastConvolution.push (f:=output3) 3 Output3NWord3
    (FastConvolution.push (f:=output3) 4 Output3NWord4
    (FastConvolution.push (f:=output3) 5 Output3NWord5
    (FastConvolution.push (f:=output3) 6 Output3NWord6
    (FastConvolution.push (f:=output3) 7 Output3NWord7
    (FastConvolution.empty output3 8))))))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord8 : {v : ℕ // v=Nat.mul (output3 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord9 : {v : ℕ // v=Nat.mul (output3 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord10 : {v : ℕ // v=Nat.mul (output3 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3NWord11 : {v : ℕ // v=Nat.mul (output3 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output3N8 : FastConvolution.Table output3 8 4 :=
  FastConvolution.push (f:=output3) 8 Output3NWord8
    (FastConvolution.push (f:=output3) 9 Output3NWord9
    (FastConvolution.push (f:=output3) 10 Output3NWord10
    (FastConvolution.push (f:=output3) 11 Output3NWord11
    (FastConvolution.empty output3 12))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable3 : FastConvolution.Table output3 0 12 := (FastConvolution.join Output3N0 Output3N8 (by rfl))
noncomputable def layer3 : FactorCyclo.Layer chart 3 :=
  FactorCyclo.fromSamples (q:=49) (d:=42) (by decide) (by decide) layer2 layer1 false (by simp) samples3
    (fun t ht=>by
      have hi : t < 23 := ht
      simpa only [Nat.zero_add] using sampleTable3.valid t hi)
    (fun r=>ClassProduct.read outputTable3.vals r.val)
    (fun r=>by
      have hi : r.val < 12 := r.isLt
      simpa only [Nat.zero_add] using outputTable3.valid r.val hi)

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point6 := FactorCyclo.point (q:=49) (d:=42) (by decide) (by decide) layer3 layer3 true

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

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
noncomputable def Sample6NWord11 : {v : ℕ // v=Nat.mul (point6 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord12 : {v : ℕ // v=Nat.mul (point6 12) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord13 : {v : ℕ // v=Nat.mul (point6 13) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord14 : {v : ℕ // v=Nat.mul (point6 14) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord15 : {v : ℕ // v=Nat.mul (point6 15) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord16 : {v : ℕ // v=Nat.mul (point6 16) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord17 : {v : ℕ // v=Nat.mul (point6 17) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord18 : {v : ℕ // v=Nat.mul (point6 18) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord19 : {v : ℕ // v=Nat.mul (point6 19) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord20 : {v : ℕ // v=Nat.mul (point6 20) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6N0 : FastConvolution.Table point6 0 21 :=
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
    (FastConvolution.push (f:=point6) 11 Sample6NWord11
    (FastConvolution.push (f:=point6) 12 Sample6NWord12
    (FastConvolution.push (f:=point6) 13 Sample6NWord13
    (FastConvolution.push (f:=point6) 14 Sample6NWord14
    (FastConvolution.push (f:=point6) 15 Sample6NWord15
    (FastConvolution.push (f:=point6) 16 Sample6NWord16
    (FastConvolution.push (f:=point6) 17 Sample6NWord17
    (FastConvolution.push (f:=point6) 18 Sample6NWord18
    (FastConvolution.push (f:=point6) 19 Sample6NWord19
    (FastConvolution.push (f:=point6) 20 Sample6NWord20
    (FastConvolution.empty point6 21)))))))))))))))))))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord21 : {v : ℕ // v=Nat.mul (point6 21) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord22 : {v : ℕ // v=Nat.mul (point6 22) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6N21 : FastConvolution.Table point6 21 2 :=
  FastConvolution.push (f:=point6) 21 Sample6NWord21
    (FastConvolution.push (f:=point6) 22 Sample6NWord22
    (FastConvolution.empty point6 23))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point5 := FactorCyclo.point (q:=49) (d:=42) (by decide) (by decide) layer3 layer2 false

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point7 := FactorCyclo.point (q:=49) (d:=42) (by decide) (by decide) layer4 layer3 false

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable6 : FastConvolution.Table point6 0 23 := (FastConvolution.join Sample6N0 Sample6N21 (by rfl))
noncomputable abbrev samples6 := ClassProduct.read sampleTable6.vals
noncomputable abbrev output6 (r : ℕ) := FactorCyclo.output (q:=49) (d:=42) (by decide) (by decide) 6 r samples6

end PrimePowerAP.Q49FactorD42
