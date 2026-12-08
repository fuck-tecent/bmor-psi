import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeCertificate
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcB
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcC
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcD
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcF
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcH
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcI
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcJ

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord14 : {v : ℕ // v=Nat.mul (point5 14) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord15 : {v : ℕ // v=Nat.mul (point5 15) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord16 : {v : ℕ // v=Nat.mul (point5 16) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord17 : {v : ℕ // v=Nat.mul (point5 17) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord18 : {v : ℕ // v=Nat.mul (point5 18) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord19 : {v : ℕ // v=Nat.mul (point5 19) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord20 : {v : ℕ // v=Nat.mul (point5 20) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord21 : {v : ℕ // v=Nat.mul (point5 21) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord22 : {v : ℕ // v=Nat.mul (point5 22) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5N14 : FastConvolution.Table point5 14 9 :=
  FastConvolution.push (f:=point5) 14 Sample5NWord14
    (FastConvolution.push (f:=point5) 15 Sample5NWord15
    (FastConvolution.push (f:=point5) 16 Sample5NWord16
    (FastConvolution.push (f:=point5) 17 Sample5NWord17
    (FastConvolution.push (f:=point5) 18 Sample5NWord18
    (FastConvolution.push (f:=point5) 19 Sample5NWord19
    (FastConvolution.push (f:=point5) 20 Sample5NWord20
    (FastConvolution.push (f:=point5) 21 Sample5NWord21
    (FastConvolution.push (f:=point5) 22 Sample5NWord22
    (FastConvolution.empty point5 23)))))))))

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable5 : FastConvolution.Table point5 0 23 := (FastConvolution.join Sample5N0 Sample5N14 (by rfl))
noncomputable abbrev samples5 := ClassProduct.read sampleTable5.vals
noncomputable abbrev output5 (r : ℕ) := FactorCyclo.output (q:=49) (d:=21) (by decide) (by decide) 5 r samples5

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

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
noncomputable def Output5NWord7 : {v : ℕ // v=Nat.mul (output5 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord8 : {v : ℕ // v=Nat.mul (output5 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord9 : {v : ℕ // v=Nat.mul (output5 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord10 : {v : ℕ // v=Nat.mul (output5 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5NWord11 : {v : ℕ // v=Nat.mul (output5 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output5N0 : FastConvolution.Table output5 0 12 :=
  FastConvolution.push (f:=output5) 0 Output5NWord0
    (FastConvolution.push (f:=output5) 1 Output5NWord1
    (FastConvolution.push (f:=output5) 2 Output5NWord2
    (FastConvolution.push (f:=output5) 3 Output5NWord3
    (FastConvolution.push (f:=output5) 4 Output5NWord4
    (FastConvolution.push (f:=output5) 5 Output5NWord5
    (FastConvolution.push (f:=output5) 6 Output5NWord6
    (FastConvolution.push (f:=output5) 7 Output5NWord7
    (FastConvolution.push (f:=output5) 8 Output5NWord8
    (FastConvolution.push (f:=output5) 9 Output5NWord9
    (FastConvolution.push (f:=output5) 10 Output5NWord10
    (FastConvolution.push (f:=output5) 11 Output5NWord11
    (FastConvolution.empty output5 12))))))))))))

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable5 : FastConvolution.Table output5 0 12 := Output5N0
noncomputable def layer5 : FactorCyclo.Layer chart 5 :=
  FactorCyclo.fromSamples (q:=49) (d:=21) (by decide) (by decide) layer3 layer2 false (by simp) samples5
    (fun t ht=>by
      have hi : t < 23 := ht
      simpa only [Nat.zero_add] using sampleTable5.valid t hi)
    (fun r=>ClassProduct.read outputTable5.vals r.val)
    (fun r=>by
      have hi : r.val < 12 := r.isLt
      simpa only [Nat.zero_add] using outputTable5.valid r.val hi)

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic FactorCyclo ComponentCyclo

private theorem divisorCases5 : ∀ d ∈ (42:ℕ).divisors, d=1 ∨ d=2 ∨ d=3 ∨ d=6 ∨ d=7 ∨ d=14 ∨ d=21 ∨ d=42 := by decide +kernel
noncomputable def layers5 (d : ℕ) (hd : d ∣ Cyclic.size 49) :
    FactorCyclo.Layer (ComponentCyclo.table 49 d (by decide) hd) 5 := by
  by_cases e1 : d=1
  · subst d
    exact Q49FactorD1.layer5
  by_cases e2 : d=2
  · subst d
    exact Q49FactorD2.layer5
  by_cases e3 : d=3
  · subst d
    exact Q49FactorD3.layer5
  by_cases e6 : d=6
  · subst d
    exact Q49FactorD6.layer5
  by_cases e7 : d=7
  · subst d
    exact Q49FactorD7.layer5
  by_cases e14 : d=14
  · subst d
    exact Q49FactorD14.layer5
  by_cases e21 : d=21
  · subst d
    exact Q49FactorD21.layer5
  by_cases e42 : d=42
  · subst d
    exact Q49FactorD42.layer5
  have h := divisorCases5 d (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
  exact False.elim (by omega)
noncomputable abbrev coordinates5 := FactorCyclo.combinedData (by decide : HistBank.Good 49) layers5
noncomputable def exact5 : ClassProduct.Rows 49 5 :=
  TraceIdentities.rows (by decide) coordinates5 (FactorCyclo.asValid (by decide) layers5)
noncomputable abbrev recovered5 := (exact5).data

noncomputable def c5 : ClassProduct.Rows 49 5 := exact5

end PrimePowerAP.Q49Family

namespace PrimePowerAP.Q49FactorD21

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

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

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
noncomputable def Sample7NWord11 : {v : ℕ // v=Nat.mul (point7 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord12 : {v : ℕ // v=Nat.mul (point7 12) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord13 : {v : ℕ // v=Nat.mul (point7 13) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord14 : {v : ℕ // v=Nat.mul (point7 14) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord15 : {v : ℕ // v=Nat.mul (point7 15) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord16 : {v : ℕ // v=Nat.mul (point7 16) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord17 : {v : ℕ // v=Nat.mul (point7 17) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord18 : {v : ℕ // v=Nat.mul (point7 18) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord19 : {v : ℕ // v=Nat.mul (point7 19) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord20 : {v : ℕ // v=Nat.mul (point7 20) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord21 : {v : ℕ // v=Nat.mul (point7 21) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord22 : {v : ℕ // v=Nat.mul (point7 22) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7N0 : FastConvolution.Table point7 0 23 :=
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
    (FastConvolution.push (f:=point7) 11 Sample7NWord11
    (FastConvolution.push (f:=point7) 12 Sample7NWord12
    (FastConvolution.push (f:=point7) 13 Sample7NWord13
    (FastConvolution.push (f:=point7) 14 Sample7NWord14
    (FastConvolution.push (f:=point7) 15 Sample7NWord15
    (FastConvolution.push (f:=point7) 16 Sample7NWord16
    (FastConvolution.push (f:=point7) 17 Sample7NWord17
    (FastConvolution.push (f:=point7) 18 Sample7NWord18
    (FastConvolution.push (f:=point7) 19 Sample7NWord19
    (FastConvolution.push (f:=point7) 20 Sample7NWord20
    (FastConvolution.push (f:=point7) 21 Sample7NWord21
    (FastConvolution.push (f:=point7) 22 Sample7NWord22
    (FastConvolution.empty point7 23)))))))))))))))))))))))

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable7 : FastConvolution.Table point7 0 23 := Sample7N0
noncomputable abbrev samples7 := ClassProduct.read sampleTable7.vals
noncomputable abbrev output7 (r : ℕ) := FactorCyclo.output (q:=49) (d:=21) (by decide) (by decide) 7 r samples7

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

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
noncomputable def Output7NWord6 : {v : ℕ // v=Nat.mul (output7 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7NWord7 : {v : ℕ // v=Nat.mul (output7 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7NWord8 : {v : ℕ // v=Nat.mul (output7 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7NWord9 : {v : ℕ // v=Nat.mul (output7 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7NWord10 : {v : ℕ // v=Nat.mul (output7 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7NWord11 : {v : ℕ // v=Nat.mul (output7 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output7N0 : FastConvolution.Table output7 0 12 :=
  FastConvolution.push (f:=output7) 0 Output7NWord0
    (FastConvolution.push (f:=output7) 1 Output7NWord1
    (FastConvolution.push (f:=output7) 2 Output7NWord2
    (FastConvolution.push (f:=output7) 3 Output7NWord3
    (FastConvolution.push (f:=output7) 4 Output7NWord4
    (FastConvolution.push (f:=output7) 5 Output7NWord5
    (FastConvolution.push (f:=output7) 6 Output7NWord6
    (FastConvolution.push (f:=output7) 7 Output7NWord7
    (FastConvolution.push (f:=output7) 8 Output7NWord8
    (FastConvolution.push (f:=output7) 9 Output7NWord9
    (FastConvolution.push (f:=output7) 10 Output7NWord10
    (FastConvolution.push (f:=output7) 11 Output7NWord11
    (FastConvolution.empty output7 12))))))))))))

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable7 : FastConvolution.Table output7 0 12 := Output7N0
noncomputable def layer7 : FactorCyclo.Layer chart 7 :=
  FactorCyclo.fromSamples (q:=49) (d:=21) (by decide) (by decide) layer4 layer3 false (by simp) samples7
    (fun t ht=>by
      have hi : t < 23 := ht
      simpa only [Nat.zero_add] using sampleTable7.valid t hi)
    (fun r=>ClassProduct.read outputTable7.vals r.val)
    (fun r=>by
      have hi : r.val < 12 := r.isLt
      simpa only [Nat.zero_add] using outputTable7.valid r.val hi)

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic FactorCyclo ComponentCyclo

private theorem divisorCases7 : ∀ d ∈ (42:ℕ).divisors, d=1 ∨ d=2 ∨ d=3 ∨ d=6 ∨ d=7 ∨ d=14 ∨ d=21 ∨ d=42 := by decide +kernel
noncomputable def layers7 (d : ℕ) (hd : d ∣ Cyclic.size 49) :
    FactorCyclo.Layer (ComponentCyclo.table 49 d (by decide) hd) 7 := by
  by_cases e1 : d=1
  · subst d
    exact Q49FactorD1.layer7
  by_cases e2 : d=2
  · subst d
    exact Q49FactorD2.layer7
  by_cases e3 : d=3
  · subst d
    exact Q49FactorD3.layer7
  by_cases e6 : d=6
  · subst d
    exact Q49FactorD6.layer7
  by_cases e7 : d=7
  · subst d
    exact Q49FactorD7.layer7
  by_cases e14 : d=14
  · subst d
    exact Q49FactorD14.layer7
  by_cases e21 : d=21
  · subst d
    exact Q49FactorD21.layer7
  by_cases e42 : d=42
  · subst d
    exact Q49FactorD42.layer7
  have h := divisorCases7 d (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
  exact False.elim (by omega)
noncomputable abbrev coordinates7 := FactorCyclo.combinedData (by decide : HistBank.Good 49) layers7
noncomputable def exact7 : ClassProduct.Rows 49 7 :=
  TraceIdentities.rows (by decide) coordinates7 (FactorCyclo.asValid (by decide) layers7)
noncomputable abbrev recovered7 := (exact7).data

noncomputable def c7 : ClassProduct.Rows 49 7 := exact7

end PrimePowerAP.Q49Family

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable6 : FastConvolution.Table point6 0 23 := (FastConvolution.join Sample6N0 Sample6N21 (by rfl))
noncomputable abbrev samples6 := ClassProduct.read sampleTable6.vals
noncomputable abbrev output6 (r : ℕ) := FactorCyclo.output (q:=49) (d:=21) (by decide) (by decide) 6 r samples6

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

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
noncomputable def Output6NWord6 : {v : ℕ // v=Nat.mul (output6 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6NWord7 : {v : ℕ // v=Nat.mul (output6 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6NWord8 : {v : ℕ // v=Nat.mul (output6 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6NWord9 : {v : ℕ // v=Nat.mul (output6 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6NWord10 : {v : ℕ // v=Nat.mul (output6 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6NWord11 : {v : ℕ // v=Nat.mul (output6 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Output6N0 : FastConvolution.Table output6 0 12 :=
  FastConvolution.push (f:=output6) 0 Output6NWord0
    (FastConvolution.push (f:=output6) 1 Output6NWord1
    (FastConvolution.push (f:=output6) 2 Output6NWord2
    (FastConvolution.push (f:=output6) 3 Output6NWord3
    (FastConvolution.push (f:=output6) 4 Output6NWord4
    (FastConvolution.push (f:=output6) 5 Output6NWord5
    (FastConvolution.push (f:=output6) 6 Output6NWord6
    (FastConvolution.push (f:=output6) 7 Output6NWord7
    (FastConvolution.push (f:=output6) 8 Output6NWord8
    (FastConvolution.push (f:=output6) 9 Output6NWord9
    (FastConvolution.push (f:=output6) 10 Output6NWord10
    (FastConvolution.push (f:=output6) 11 Output6NWord11
    (FastConvolution.empty output6 12))))))))))))

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49FactorD21

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable6 : FastConvolution.Table output6 0 12 := Output6N0
noncomputable def layer6 : FactorCyclo.Layer chart 6 :=
  FactorCyclo.fromSamples (q:=49) (d:=21) (by decide) (by decide) layer3 layer3 true (fun _=>rfl) samples6
    (fun t ht=>by
      have hi : t < 23 := ht
      simpa only [Nat.zero_add] using sampleTable6.valid t hi)
    (fun r=>ClassProduct.read outputTable6.vals r.val)
    (fun r=>by
      have hi : r.val < 12 := r.isLt
      simpa only [Nat.zero_add] using outputTable6.valid r.val hi)

end PrimePowerAP.Q49FactorD21

namespace PrimePowerAP.Q49Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic FactorCyclo ComponentCyclo

private theorem divisorCases6 : ∀ d ∈ (42:ℕ).divisors, d=1 ∨ d=2 ∨ d=3 ∨ d=6 ∨ d=7 ∨ d=14 ∨ d=21 ∨ d=42 := by decide +kernel
noncomputable def layers6 (d : ℕ) (hd : d ∣ Cyclic.size 49) :
    FactorCyclo.Layer (ComponentCyclo.table 49 d (by decide) hd) 6 := by
  by_cases e1 : d=1
  · subst d
    exact Q49FactorD1.layer6
  by_cases e2 : d=2
  · subst d
    exact Q49FactorD2.layer6
  by_cases e3 : d=3
  · subst d
    exact Q49FactorD3.layer6
  by_cases e6 : d=6
  · subst d
    exact Q49FactorD6.layer6
  by_cases e7 : d=7
  · subst d
    exact Q49FactorD7.layer6
  by_cases e14 : d=14
  · subst d
    exact Q49FactorD14.layer6
  by_cases e21 : d=21
  · subst d
    exact Q49FactorD21.layer6
  by_cases e42 : d=42
  · subst d
    exact Q49FactorD42.layer6
  have h := divisorCases6 d (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
  exact False.elim (by omega)
noncomputable abbrev coordinates6 := FactorCyclo.combinedData (by decide : HistBank.Good 49) layers6
noncomputable def exact6 : ClassProduct.Rows 49 6 :=
  TraceIdentities.rows (by decide) coordinates6 (FactorCyclo.asValid (by decide) layers6)
noncomputable abbrev recovered6 := (exact6).data

noncomputable def c6 : ClassProduct.Rows 49 6 := exact6

end PrimePowerAP.Q49Family

namespace PrimePowerAP.Q49Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic Q49Base

noncomputable def family : Family 49 where
  rows k := match k with
    | ⟨0,_⟩ => c1
    | ⟨1,_⟩ => c2
    | ⟨2,_⟩ => c3
    | ⟨3,_⟩ => c4
    | ⟨4,_⟩ => c5
    | ⟨5,_⟩ => c6
    | ⟨6,_⟩ => c7
    | ⟨j+7,h⟩ => False.elim (by omega)
  scalar k := match k with
    | ⟨0,_⟩ => s1
    | ⟨1,_⟩ => s2
    | ⟨2,_⟩ => s3
    | ⟨3,_⟩ => s4
    | ⟨4,_⟩ => s5
    | ⟨5,_⟩ => s6
    | ⟨6,_⟩ => s7
    | ⟨j+7,h⟩ => False.elim (by omega)

end PrimePowerAP.Q49Family

namespace PrimePowerAP.Q49Registers
open Registers

private def indexPage (t : ℕ) : ℕ :=
  bif Nat.blt t 37 then
    bif Nat.blt t 18 then
      bif Nat.blt t 9 then
        bif Nat.blt t 4 then
          bif Nat.blt t 2 then
            bif Nat.blt t 1 then
              CertificateNumbers.x184177fc66ae
            else
              CertificateNumbers.xad181fc085be
          else
            bif Nat.blt t 3 then
              CertificateNumbers.x0b0531b1ff53
            else
              CertificateNumbers.x1cbca5d2f98f
        else
          bif Nat.blt t 6 then
            bif Nat.blt t 5 then
              CertificateNumbers.x3770638e7e19
            else
              CertificateNumbers.x4f9648ca3ffa
          else
            bif Nat.blt t 7 then
              CertificateNumbers.xc9d0c0495381
            else
              bif Nat.blt t 8 then
                CertificateNumbers.xc9d1b5cb14f7
              else
                CertificateNumbers.x2a5ed860584d
      else
        bif Nat.blt t 13 then
          bif Nat.blt t 11 then
            bif Nat.blt t 10 then
              CertificateNumbers.x4b893d917313
            else
              CertificateNumbers.x506109debb94
          else
            bif Nat.blt t 12 then
              CertificateNumbers.x63854b054911
            else
              CertificateNumbers.x79c716c91f89
        else
          bif Nat.blt t 15 then
            bif Nat.blt t 14 then
              CertificateNumbers.x701438cf1cf2
            else
              CertificateNumbers.xb7f9b412180b
          else
            bif Nat.blt t 16 then
              CertificateNumbers.xaada71c94721
            else
              bif Nat.blt t 17 then
                CertificateNumbers.x23505120a86b
              else
                CertificateNumbers.x5479d7287f08
    else
      bif Nat.blt t 27 then
        bif Nat.blt t 22 then
          bif Nat.blt t 20 then
            bif Nat.blt t 19 then
              CertificateNumbers.xdbed7671ff19
            else
              CertificateNumbers.x9fbc79596252
          else
            bif Nat.blt t 21 then
              CertificateNumbers.xe5381274d032
            else
              CertificateNumbers.x9003ff8c3f47
        else
          bif Nat.blt t 24 then
            bif Nat.blt t 23 then
              CertificateNumbers.x73b244643877
            else
              CertificateNumbers.xec35b62c893a
          else
            bif Nat.blt t 25 then
              CertificateNumbers.xe9d9e50bc12b
            else
              bif Nat.blt t 26 then
                CertificateNumbers.xdacaedc362f5
              else
                CertificateNumbers.x119ad6f364d0
      else
        bif Nat.blt t 32 then
          bif Nat.blt t 29 then
            bif Nat.blt t 28 then
              CertificateNumbers.x371058fb8dfb
            else
              CertificateNumbers.x50fa75fe6d8f
          else
            bif Nat.blt t 30 then
              CertificateNumbers.x7a4c1da5be00
            else
              bif Nat.blt t 31 then
                CertificateNumbers.xa5cd81dfb8ad
              else
                CertificateNumbers.xdf17a744166c
        else
          bif Nat.blt t 34 then
            bif Nat.blt t 33 then
              CertificateNumbers.x679005d66187
            else
              CertificateNumbers.x367a76f6011a
          else
            bif Nat.blt t 35 then
              CertificateNumbers.xab94e18278b1
            else
              bif Nat.blt t 36 then
                CertificateNumbers.x9e882e203d5e
              else
                CertificateNumbers.x52e50d2de4e9
  else
    bif Nat.blt t 56 then
      bif Nat.blt t 46 then
        bif Nat.blt t 41 then
          bif Nat.blt t 39 then
            bif Nat.blt t 38 then
              CertificateNumbers.x56610c7bf018
            else
              CertificateNumbers.xb33ae27fbbd5
          else
            bif Nat.blt t 40 then
              CertificateNumbers.xb6c36bff5bde
            else
              CertificateNumbers.xe81bf7dd1ccd
        else
          bif Nat.blt t 43 then
            bif Nat.blt t 42 then
              CertificateNumbers.x42c880fcef38
            else
              CertificateNumbers.x8cc4a2063f5a
          else
            bif Nat.blt t 44 then
              CertificateNumbers.x9fd00cd32ac3
            else
              bif Nat.blt t 45 then
                CertificateNumbers.xf77f040f1f19
              else
                CertificateNumbers.x180696f88ae9
      else
        bif Nat.blt t 51 then
          bif Nat.blt t 48 then
            bif Nat.blt t 47 then
              CertificateNumbers.x2dd9a2dde874
            else
              CertificateNumbers.xeaa6bc97f3cb
          else
            bif Nat.blt t 49 then
              CertificateNumbers.x6e7458f4b23a
            else
              bif Nat.blt t 50 then
                CertificateNumbers.x26c59d0d0be0
              else
                CertificateNumbers.xef41fdda6511
        else
          bif Nat.blt t 53 then
            bif Nat.blt t 52 then
              CertificateNumbers.xd4dc7edc6025
            else
              CertificateNumbers.x93cd6721dc09
          else
            bif Nat.blt t 54 then
              CertificateNumbers.xa1b219dc5715
            else
              bif Nat.blt t 55 then
                CertificateNumbers.xa3c754f21e24
              else
                CertificateNumbers.x1b7e001a9fb7
    else
      bif Nat.blt t 65 then
        bif Nat.blt t 60 then
          bif Nat.blt t 58 then
            bif Nat.blt t 57 then
              CertificateNumbers.x66c9d37eff35
            else
              CertificateNumbers.xe448811a3df7
          else
            bif Nat.blt t 59 then
              CertificateNumbers.x2cb21a575c6f
            else
              CertificateNumbers.x8965815aa61e
        else
          bif Nat.blt t 62 then
            bif Nat.blt t 61 then
              CertificateNumbers.x19951f40b33f
            else
              CertificateNumbers.xee3eb9082bca
          else
            bif Nat.blt t 63 then
              CertificateNumbers.xa28968a4e34d
            else
              bif Nat.blt t 64 then
                CertificateNumbers.xc4daae95b091
              else
                CertificateNumbers.x10eaa16605af
      else
        bif Nat.blt t 70 then
          bif Nat.blt t 67 then
            bif Nat.blt t 66 then
              CertificateNumbers.x234a950a32e0
            else
              CertificateNumbers.x4fd42e7e7684
          else
            bif Nat.blt t 68 then
              CertificateNumbers.x632f7b2e87d2
            else
              bif Nat.blt t 69 then
                CertificateNumbers.x32d5234d33c4
              else
                CertificateNumbers.x2ae81e78fd93
        else
          bif Nat.blt t 72 then
            bif Nat.blt t 71 then
              CertificateNumbers.x46848b506c92
            else
              CertificateNumbers.x9f02719758f0
          else
            bif Nat.blt t 73 then
              CertificateNumbers.xf22500e0b916
            else
              bif Nat.blt t 74 then
                CertificateNumbers.x3d310510f85b
              else
                0x543a8750ea1d42a8550aa1542a85506a0d41a83502a0540a81502a0540a814fe9fd3fa7f4fe9fd3e
private def index (n : ℕ) := ((indexPage (n >>> 7)) >>> (11*(n &&& 127))) &&& 2047

private def packedRegPage (t : ℕ) : ℕ :=
  bif Nat.blt t 11 then
    bif Nat.blt t 5 then
      bif Nat.blt t 2 then
        bif Nat.blt t 1 then
          CertificateNumbers.x86632a0791f2
        else
          CertificateNumbers.x068107fd4a7a
      else
        bif Nat.blt t 3 then
          CertificateNumbers.xb626fb51ca61
        else
          bif Nat.blt t 4 then
            CertificateNumbers.x7083f5f74cdb
          else
            CertificateNumbers.x4035017235d2
    else
      bif Nat.blt t 8 then
        bif Nat.blt t 6 then
          CertificateNumbers.x9dd7a111022d
        else
          bif Nat.blt t 7 then
            CertificateNumbers.x2dee80f42826
          else
            CertificateNumbers.x17bf35e222f6
      else
        bif Nat.blt t 9 then
          CertificateNumbers.xd2c2e50ba2f5
        else
          bif Nat.blt t 10 then
            CertificateNumbers.xcf38bc4eb84f
          else
            CertificateNumbers.xabe5c03dcb81
  else
    bif Nat.blt t 16 then
      bif Nat.blt t 13 then
        bif Nat.blt t 12 then
          CertificateNumbers.xe5471f00f986
        else
          CertificateNumbers.x75f20712d6f0
      else
        bif Nat.blt t 14 then
          CertificateNumbers.x63691e9d33ff
        else
          bif Nat.blt t 15 then
            CertificateNumbers.xc3d4a641b25d
          else
            CertificateNumbers.x7553e3c5f039
    else
      bif Nat.blt t 19 then
        bif Nat.blt t 17 then
          CertificateNumbers.xc404a4433646
        else
          bif Nat.blt t 18 then
            CertificateNumbers.xf01f63af5127
          else
            CertificateNumbers.x52d292606ecb
      else
        bif Nat.blt t 20 then
          CertificateNumbers.x9bd0d70758dc
        else
          bif Nat.blt t 21 then
            CertificateNumbers.xa8e52863d89e
          else
            0x24a28b50ea1b0c4adb7c15d4215ec514b3faf9250f2a85509864a104a0b2a08af7e24ac87749285dd41a82c337591805b50057cce1bb5506494132a05406192842e82ca7e2bdf886c5500
private def packedReg (n : ℕ) := ((packedRegPage (n >>> 6)) >>> (149*(n &&& 63))) &&& 713623846352979940529142984724747568191373311

private def value (n : ℕ) := packedReg (index n)
private def fieldAt (v s mask : ℕ) := (v >>> s) &&& mask
private def reg (n : ℕ) : Reg :=
  let v := value n
  let il := fieldAt v 0 562949953421311
  let ll : ℤ := (fieldAt v 71 8589934591 : ℕ) - (4294967296 : ℤ)
  ⟨il, il+fieldAt v 49 2047, (fieldAt v 60 2047 : ℕ) - (1024 : ℤ),
     ll,ll+fieldAt v 104 2047,fieldAt v 115 2047⟩
private def logs (n : ℕ) := (value n) >>> 126

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x74 : Valid 49 reg logs 0 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 0 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check74x148 : Valid 49 reg logs 74 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 74 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x148 : Valid 49 reg logs 0 148 :=
  Registers.append check0x74 check74x148
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check148x222 : Valid 49 reg logs 148 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 148 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check222x296 : Valid 49 reg logs 222 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 222 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check148x296 : Valid 49 reg logs 148 148 :=
  Registers.append check148x222 check222x296
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x296 : Valid 49 reg logs 0 296 :=
  Registers.append check0x148 check148x296
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check296x370 : Valid 49 reg logs 296 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 296 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check370x444 : Valid 49 reg logs 370 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 370 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check296x444 : Valid 49 reg logs 296 148 :=
  Registers.append check296x370 check370x444
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check444x518 : Valid 49 reg logs 444 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 444 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check518x593 : Valid 49 reg logs 518 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 518 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check444x593 : Valid 49 reg logs 444 149 :=
  Registers.append check444x518 check518x593
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check296x593 : Valid 49 reg logs 296 297 :=
  Registers.append check296x444 check444x593
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x593 : Valid 49 reg logs 0 593 :=
  Registers.append check0x296 check296x593
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check593x667 : Valid 49 reg logs 593 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 593 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check667x741 : Valid 49 reg logs 667 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 667 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check593x741 : Valid 49 reg logs 593 148 :=
  Registers.append check593x667 check667x741
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check741x815 : Valid 49 reg logs 741 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 741 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check815x890 : Valid 49 reg logs 815 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 815 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check741x890 : Valid 49 reg logs 741 149 :=
  Registers.append check741x815 check815x890
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check593x890 : Valid 49 reg logs 593 297 :=
  Registers.append check593x741 check741x890
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check890x964 : Valid 49 reg logs 890 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 890 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check964x1038 : Valid 49 reg logs 964 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 964 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check890x1038 : Valid 49 reg logs 890 148 :=
  Registers.append check890x964 check964x1038
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1038x1112 : Valid 49 reg logs 1038 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1038 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1112x1187 : Valid 49 reg logs 1112 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1112 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1038x1187 : Valid 49 reg logs 1038 149 :=
  Registers.append check1038x1112 check1112x1187
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check890x1187 : Valid 49 reg logs 890 297 :=
  Registers.append check890x1038 check1038x1187
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check593x1187 : Valid 49 reg logs 593 594 :=
  Registers.append check593x890 check890x1187
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x1187 : Valid 49 reg logs 0 1187 :=
  Registers.append check0x593 check593x1187
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1187x1261 : Valid 49 reg logs 1187 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1187 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1261x1335 : Valid 49 reg logs 1261 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1261 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1187x1335 : Valid 49 reg logs 1187 148 :=
  Registers.append check1187x1261 check1261x1335
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1335x1409 : Valid 49 reg logs 1335 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1335 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1409x1484 : Valid 49 reg logs 1409 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1409 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1335x1484 : Valid 49 reg logs 1335 149 :=
  Registers.append check1335x1409 check1409x1484
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1187x1484 : Valid 49 reg logs 1187 297 :=
  Registers.append check1187x1335 check1335x1484
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1484x1558 : Valid 49 reg logs 1484 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1484 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1558x1632 : Valid 49 reg logs 1558 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1558 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1484x1632 : Valid 49 reg logs 1484 148 :=
  Registers.append check1484x1558 check1558x1632
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1632x1706 : Valid 49 reg logs 1632 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1632 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1706x1781 : Valid 49 reg logs 1706 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1706 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1632x1781 : Valid 49 reg logs 1632 149 :=
  Registers.append check1632x1706 check1706x1781
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1484x1781 : Valid 49 reg logs 1484 297 :=
  Registers.append check1484x1632 check1632x1781
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1187x1781 : Valid 49 reg logs 1187 594 :=
  Registers.append check1187x1484 check1484x1781
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1781x1855 : Valid 49 reg logs 1781 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1781 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1855x1929 : Valid 49 reg logs 1855 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1855 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1781x1929 : Valid 49 reg logs 1781 148 :=
  Registers.append check1781x1855 check1855x1929
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1929x2003 : Valid 49 reg logs 1929 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 1929 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2003x2078 : Valid 49 reg logs 2003 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2003 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1929x2078 : Valid 49 reg logs 1929 149 :=
  Registers.append check1929x2003 check2003x2078
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1781x2078 : Valid 49 reg logs 1781 297 :=
  Registers.append check1781x1929 check1929x2078
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2078x2152 : Valid 49 reg logs 2078 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2078 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2152x2226 : Valid 49 reg logs 2152 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2152 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2078x2226 : Valid 49 reg logs 2078 148 :=
  Registers.append check2078x2152 check2152x2226
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2226x2300 : Valid 49 reg logs 2226 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2226 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2300x2375 : Valid 49 reg logs 2300 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2300 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2226x2375 : Valid 49 reg logs 2226 149 :=
  Registers.append check2226x2300 check2300x2375
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2078x2375 : Valid 49 reg logs 2078 297 :=
  Registers.append check2078x2226 check2226x2375
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1781x2375 : Valid 49 reg logs 1781 594 :=
  Registers.append check1781x2078 check2078x2375
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1187x2375 : Valid 49 reg logs 1187 1188 :=
  Registers.append check1187x1781 check1781x2375
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x2375 : Valid 49 reg logs 0 2375 :=
  Registers.append check0x1187 check1187x2375
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x2449 : Valid 49 reg logs 2375 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2375 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2449x2523 : Valid 49 reg logs 2449 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2449 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x2523 : Valid 49 reg logs 2375 148 :=
  Registers.append check2375x2449 check2449x2523
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2523x2597 : Valid 49 reg logs 2523 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2523 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2597x2671 : Valid 49 reg logs 2597 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2597 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2523x2671 : Valid 49 reg logs 2523 148 :=
  Registers.append check2523x2597 check2597x2671
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x2671 : Valid 49 reg logs 2375 296 :=
  Registers.append check2375x2523 check2523x2671
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2671x2745 : Valid 49 reg logs 2671 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2671 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2745x2819 : Valid 49 reg logs 2745 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2745 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2671x2819 : Valid 49 reg logs 2671 148 :=
  Registers.append check2671x2745 check2745x2819
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2819x2893 : Valid 49 reg logs 2819 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2819 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2893x2968 : Valid 49 reg logs 2893 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2893 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2819x2968 : Valid 49 reg logs 2819 149 :=
  Registers.append check2819x2893 check2893x2968
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2671x2968 : Valid 49 reg logs 2671 297 :=
  Registers.append check2671x2819 check2819x2968
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x2968 : Valid 49 reg logs 2375 593 :=
  Registers.append check2375x2671 check2671x2968
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2968x3042 : Valid 49 reg logs 2968 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 2968 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3042x3116 : Valid 49 reg logs 3042 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3042 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2968x3116 : Valid 49 reg logs 2968 148 :=
  Registers.append check2968x3042 check3042x3116
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3116x3190 : Valid 49 reg logs 3116 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3116 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3190x3265 : Valid 49 reg logs 3190 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3190 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3116x3265 : Valid 49 reg logs 3116 149 :=
  Registers.append check3116x3190 check3190x3265
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2968x3265 : Valid 49 reg logs 2968 297 :=
  Registers.append check2968x3116 check3116x3265
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3265x3339 : Valid 49 reg logs 3265 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3265 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3339x3413 : Valid 49 reg logs 3339 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3339 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3265x3413 : Valid 49 reg logs 3265 148 :=
  Registers.append check3265x3339 check3339x3413
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3413x3487 : Valid 49 reg logs 3413 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3413 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3487x3562 : Valid 49 reg logs 3487 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3487 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3413x3562 : Valid 49 reg logs 3413 149 :=
  Registers.append check3413x3487 check3487x3562
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3265x3562 : Valid 49 reg logs 3265 297 :=
  Registers.append check3265x3413 check3413x3562
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2968x3562 : Valid 49 reg logs 2968 594 :=
  Registers.append check2968x3265 check3265x3562
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x3562 : Valid 49 reg logs 2375 1187 :=
  Registers.append check2375x2968 check2968x3562
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3562x3636 : Valid 49 reg logs 3562 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3562 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3636x3710 : Valid 49 reg logs 3636 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3636 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3562x3710 : Valid 49 reg logs 3562 148 :=
  Registers.append check3562x3636 check3636x3710
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3710x3784 : Valid 49 reg logs 3710 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3710 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3784x3859 : Valid 49 reg logs 3784 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3784 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3710x3859 : Valid 49 reg logs 3710 149 :=
  Registers.append check3710x3784 check3784x3859
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3562x3859 : Valid 49 reg logs 3562 297 :=
  Registers.append check3562x3710 check3710x3859
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3859x3933 : Valid 49 reg logs 3859 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3859 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3933x4007 : Valid 49 reg logs 3933 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 3933 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3859x4007 : Valid 49 reg logs 3859 148 :=
  Registers.append check3859x3933 check3933x4007
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4007x4081 : Valid 49 reg logs 4007 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4007 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4081x4156 : Valid 49 reg logs 4081 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4081 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4007x4156 : Valid 49 reg logs 4007 149 :=
  Registers.append check4007x4081 check4081x4156
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3859x4156 : Valid 49 reg logs 3859 297 :=
  Registers.append check3859x4007 check4007x4156
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3562x4156 : Valid 49 reg logs 3562 594 :=
  Registers.append check3562x3859 check3859x4156
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4156x4230 : Valid 49 reg logs 4156 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4156 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4230x4304 : Valid 49 reg logs 4230 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4230 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4156x4304 : Valid 49 reg logs 4156 148 :=
  Registers.append check4156x4230 check4230x4304
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4304x4378 : Valid 49 reg logs 4304 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4304 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4378x4453 : Valid 49 reg logs 4378 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4378 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4304x4453 : Valid 49 reg logs 4304 149 :=
  Registers.append check4304x4378 check4378x4453
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4156x4453 : Valid 49 reg logs 4156 297 :=
  Registers.append check4156x4304 check4304x4453
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4453x4527 : Valid 49 reg logs 4453 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4453 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4527x4601 : Valid 49 reg logs 4527 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4527 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4453x4601 : Valid 49 reg logs 4453 148 :=
  Registers.append check4453x4527 check4527x4601
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4601x4675 : Valid 49 reg logs 4601 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4601 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4675x4750 : Valid 49 reg logs 4675 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4675 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4601x4750 : Valid 49 reg logs 4601 149 :=
  Registers.append check4601x4675 check4675x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4453x4750 : Valid 49 reg logs 4453 297 :=
  Registers.append check4453x4601 check4601x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4156x4750 : Valid 49 reg logs 4156 594 :=
  Registers.append check4156x4453 check4453x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check3562x4750 : Valid 49 reg logs 3562 1188 :=
  Registers.append check3562x4156 check4156x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check2375x4750 : Valid 49 reg logs 2375 2375 :=
  Registers.append check2375x3562 check3562x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x4750 : Valid 49 reg logs 0 4750 :=
  Registers.append check0x2375 check2375x4750
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x4824 : Valid 49 reg logs 4750 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4750 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4824x4898 : Valid 49 reg logs 4824 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4824 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x4898 : Valid 49 reg logs 4750 148 :=
  Registers.append check4750x4824 check4824x4898
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4898x4972 : Valid 49 reg logs 4898 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4898 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4972x5046 : Valid 49 reg logs 4972 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 4972 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4898x5046 : Valid 49 reg logs 4898 148 :=
  Registers.append check4898x4972 check4972x5046
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x5046 : Valid 49 reg logs 4750 296 :=
  Registers.append check4750x4898 check4898x5046
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5046x5120 : Valid 49 reg logs 5046 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5046 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5120x5194 : Valid 49 reg logs 5120 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5120 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5046x5194 : Valid 49 reg logs 5046 148 :=
  Registers.append check5046x5120 check5120x5194
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5194x5268 : Valid 49 reg logs 5194 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5194 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5268x5343 : Valid 49 reg logs 5268 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5268 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5194x5343 : Valid 49 reg logs 5194 149 :=
  Registers.append check5194x5268 check5268x5343
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5046x5343 : Valid 49 reg logs 5046 297 :=
  Registers.append check5046x5194 check5194x5343
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x5343 : Valid 49 reg logs 4750 593 :=
  Registers.append check4750x5046 check5046x5343
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5343x5417 : Valid 49 reg logs 5343 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5343 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5417x5491 : Valid 49 reg logs 5417 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5417 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5343x5491 : Valid 49 reg logs 5343 148 :=
  Registers.append check5343x5417 check5417x5491
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5491x5565 : Valid 49 reg logs 5491 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5491 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5565x5640 : Valid 49 reg logs 5565 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5565 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5491x5640 : Valid 49 reg logs 5491 149 :=
  Registers.append check5491x5565 check5565x5640
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5343x5640 : Valid 49 reg logs 5343 297 :=
  Registers.append check5343x5491 check5491x5640
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5640x5714 : Valid 49 reg logs 5640 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5640 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5714x5788 : Valid 49 reg logs 5714 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5714 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5640x5788 : Valid 49 reg logs 5640 148 :=
  Registers.append check5640x5714 check5714x5788
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5788x5862 : Valid 49 reg logs 5788 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5788 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5862x5937 : Valid 49 reg logs 5862 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5862 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5788x5937 : Valid 49 reg logs 5788 149 :=
  Registers.append check5788x5862 check5862x5937
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5640x5937 : Valid 49 reg logs 5640 297 :=
  Registers.append check5640x5788 check5788x5937
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5343x5937 : Valid 49 reg logs 5343 594 :=
  Registers.append check5343x5640 check5640x5937
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x5937 : Valid 49 reg logs 4750 1187 :=
  Registers.append check4750x5343 check5343x5937
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5937x6011 : Valid 49 reg logs 5937 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 5937 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6011x6085 : Valid 49 reg logs 6011 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6011 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5937x6085 : Valid 49 reg logs 5937 148 :=
  Registers.append check5937x6011 check6011x6085
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6085x6159 : Valid 49 reg logs 6085 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6085 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6159x6234 : Valid 49 reg logs 6159 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6159 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6085x6234 : Valid 49 reg logs 6085 149 :=
  Registers.append check6085x6159 check6159x6234
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5937x6234 : Valid 49 reg logs 5937 297 :=
  Registers.append check5937x6085 check6085x6234
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6234x6308 : Valid 49 reg logs 6234 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6234 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6308x6382 : Valid 49 reg logs 6308 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6308 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6234x6382 : Valid 49 reg logs 6234 148 :=
  Registers.append check6234x6308 check6308x6382
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6382x6456 : Valid 49 reg logs 6382 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6382 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6456x6531 : Valid 49 reg logs 6456 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6456 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6382x6531 : Valid 49 reg logs 6382 149 :=
  Registers.append check6382x6456 check6456x6531
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6234x6531 : Valid 49 reg logs 6234 297 :=
  Registers.append check6234x6382 check6382x6531
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5937x6531 : Valid 49 reg logs 5937 594 :=
  Registers.append check5937x6234 check6234x6531
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6531x6605 : Valid 49 reg logs 6531 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6531 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6605x6679 : Valid 49 reg logs 6605 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6605 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6531x6679 : Valid 49 reg logs 6531 148 :=
  Registers.append check6531x6605 check6605x6679
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6679x6753 : Valid 49 reg logs 6679 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6679 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6753x6828 : Valid 49 reg logs 6753 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6753 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6679x6828 : Valid 49 reg logs 6679 149 :=
  Registers.append check6679x6753 check6753x6828
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6531x6828 : Valid 49 reg logs 6531 297 :=
  Registers.append check6531x6679 check6679x6828
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6828x6902 : Valid 49 reg logs 6828 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6828 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6902x6976 : Valid 49 reg logs 6902 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6902 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6828x6976 : Valid 49 reg logs 6828 148 :=
  Registers.append check6828x6902 check6902x6976
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6976x7050 : Valid 49 reg logs 6976 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 6976 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7050x7125 : Valid 49 reg logs 7050 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7050 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6976x7125 : Valid 49 reg logs 6976 149 :=
  Registers.append check6976x7050 check7050x7125
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6828x7125 : Valid 49 reg logs 6828 297 :=
  Registers.append check6828x6976 check6976x7125
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6531x7125 : Valid 49 reg logs 6531 594 :=
  Registers.append check6531x6828 check6828x7125
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5937x7125 : Valid 49 reg logs 5937 1188 :=
  Registers.append check5937x6531 check6531x7125
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x7125 : Valid 49 reg logs 4750 2375 :=
  Registers.append check4750x5937 check5937x7125
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x7199 : Valid 49 reg logs 7125 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7125 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7199x7273 : Valid 49 reg logs 7199 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7199 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x7273 : Valid 49 reg logs 7125 148 :=
  Registers.append check7125x7199 check7199x7273
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7273x7347 : Valid 49 reg logs 7273 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7273 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7347x7421 : Valid 49 reg logs 7347 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7347 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7273x7421 : Valid 49 reg logs 7273 148 :=
  Registers.append check7273x7347 check7347x7421
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x7421 : Valid 49 reg logs 7125 296 :=
  Registers.append check7125x7273 check7273x7421
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7421x7495 : Valid 49 reg logs 7421 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7421 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7495x7569 : Valid 49 reg logs 7495 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7495 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7421x7569 : Valid 49 reg logs 7421 148 :=
  Registers.append check7421x7495 check7495x7569
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7569x7643 : Valid 49 reg logs 7569 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7569 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7643x7718 : Valid 49 reg logs 7643 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7643 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7569x7718 : Valid 49 reg logs 7569 149 :=
  Registers.append check7569x7643 check7643x7718
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7421x7718 : Valid 49 reg logs 7421 297 :=
  Registers.append check7421x7569 check7569x7718
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x7718 : Valid 49 reg logs 7125 593 :=
  Registers.append check7125x7421 check7421x7718
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7718x7792 : Valid 49 reg logs 7718 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7718 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7792x7866 : Valid 49 reg logs 7792 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7792 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7718x7866 : Valid 49 reg logs 7718 148 :=
  Registers.append check7718x7792 check7792x7866
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7866x7940 : Valid 49 reg logs 7866 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7866 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7940x8015 : Valid 49 reg logs 7940 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 7940 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7866x8015 : Valid 49 reg logs 7866 149 :=
  Registers.append check7866x7940 check7940x8015
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7718x8015 : Valid 49 reg logs 7718 297 :=
  Registers.append check7718x7866 check7866x8015
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8015x8089 : Valid 49 reg logs 8015 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8015 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8089x8163 : Valid 49 reg logs 8089 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8089 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8015x8163 : Valid 49 reg logs 8015 148 :=
  Registers.append check8015x8089 check8089x8163
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8163x8237 : Valid 49 reg logs 8163 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8163 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8237x8312 : Valid 49 reg logs 8237 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8237 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8163x8312 : Valid 49 reg logs 8163 149 :=
  Registers.append check8163x8237 check8237x8312
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8015x8312 : Valid 49 reg logs 8015 297 :=
  Registers.append check8015x8163 check8163x8312
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7718x8312 : Valid 49 reg logs 7718 594 :=
  Registers.append check7718x8015 check8015x8312
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x8312 : Valid 49 reg logs 7125 1187 :=
  Registers.append check7125x7718 check7718x8312
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8312x8386 : Valid 49 reg logs 8312 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8312 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8386x8460 : Valid 49 reg logs 8386 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8386 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8312x8460 : Valid 49 reg logs 8312 148 :=
  Registers.append check8312x8386 check8386x8460
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8460x8534 : Valid 49 reg logs 8460 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8460 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8534x8609 : Valid 49 reg logs 8534 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8534 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8460x8609 : Valid 49 reg logs 8460 149 :=
  Registers.append check8460x8534 check8534x8609
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8312x8609 : Valid 49 reg logs 8312 297 :=
  Registers.append check8312x8460 check8460x8609
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8609x8683 : Valid 49 reg logs 8609 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8609 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8683x8757 : Valid 49 reg logs 8683 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8683 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8609x8757 : Valid 49 reg logs 8609 148 :=
  Registers.append check8609x8683 check8683x8757
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8757x8831 : Valid 49 reg logs 8757 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8757 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8831x8906 : Valid 49 reg logs 8831 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8831 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8757x8906 : Valid 49 reg logs 8757 149 :=
  Registers.append check8757x8831 check8831x8906
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8609x8906 : Valid 49 reg logs 8609 297 :=
  Registers.append check8609x8757 check8757x8906
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8312x8906 : Valid 49 reg logs 8312 594 :=
  Registers.append check8312x8609 check8609x8906
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8906x8980 : Valid 49 reg logs 8906 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8906 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8980x9054 : Valid 49 reg logs 8980 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 8980 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8906x9054 : Valid 49 reg logs 8906 148 :=
  Registers.append check8906x8980 check8980x9054
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9054x9128 : Valid 49 reg logs 9054 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 9054 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9128x9203 : Valid 49 reg logs 9128 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 9128 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9054x9203 : Valid 49 reg logs 9054 149 :=
  Registers.append check9054x9128 check9128x9203
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8906x9203 : Valid 49 reg logs 8906 297 :=
  Registers.append check8906x9054 check9054x9203
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9203x9277 : Valid 49 reg logs 9203 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 9203 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9277x9351 : Valid 49 reg logs 9277 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 9277 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9203x9351 : Valid 49 reg logs 9203 148 :=
  Registers.append check9203x9277 check9277x9351
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9351x9425 : Valid 49 reg logs 9351 74 :=
  batch_ok (by decide +kernel : batch 49 reg logs 9351 74=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9425x9500 : Valid 49 reg logs 9425 75 :=
  batch_ok (by decide +kernel : batch 49 reg logs 9425 75=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9351x9500 : Valid 49 reg logs 9351 149 :=
  Registers.append check9351x9425 check9425x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check9203x9500 : Valid 49 reg logs 9203 297 :=
  Registers.append check9203x9351 check9351x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8906x9500 : Valid 49 reg logs 8906 594 :=
  Registers.append check8906x9203 check9203x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check8312x9500 : Valid 49 reg logs 8312 1188 :=
  Registers.append check8312x8906 check8906x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check7125x9500 : Valid 49 reg logs 7125 2375 :=
  Registers.append check7125x8312 check8312x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check4750x9500 : Valid 49 reg logs 4750 4750 :=
  Registers.append check4750x7125 check7125x9500
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check0x9500 : Valid 49 reg logs 0 9500 :=
  Registers.append check0x4750 check4750x9500

def table : Table 49 := checkedTable (by decide) reg logs (by decide +kernel) check0x9500

end PrimePowerAP.Q49Registers

namespace PrimePowerAP.Q49Knots
open KnotGrid GridTree RangeEnvelope

private def page (p : ℕ) : ℕ :=
  bif Nat.blt p 18 then
    bif Nat.blt p 9 then
      bif Nat.blt p 4 then
        bif Nat.blt p 2 then
          bif Nat.blt p 1 then
            CertificateNumbers.xb89af8d08edc
          else
            CertificateNumbers.x6cf6c7e77cde
        else
          bif Nat.blt p 3 then
            CertificateNumbers.xd73afcb557d1
          else
            CertificateNumbers.xa4de65c22e27
      else
        bif Nat.blt p 6 then
          bif Nat.blt p 5 then
            CertificateNumbers.x5cb64c7452f7
          else
            CertificateNumbers.xf2ebf62d1b98
        else
          bif Nat.blt p 7 then
            CertificateNumbers.x3bfb42b1c400
          else
            bif Nat.blt p 8 then
              CertificateNumbers.xda27b1cc96bf
            else
              CertificateNumbers.x0b91fa93a29d
    else
      bif Nat.blt p 13 then
        bif Nat.blt p 11 then
          bif Nat.blt p 10 then
            CertificateNumbers.x602896120ecb
          else
            CertificateNumbers.xb2f3924fd11c
        else
          bif Nat.blt p 12 then
            CertificateNumbers.xbfd20e3e110f
          else
            CertificateNumbers.x27933d32ebc5
      else
        bif Nat.blt p 15 then
          bif Nat.blt p 14 then
            CertificateNumbers.xb22f2e360562
          else
            CertificateNumbers.x9f8c1416438a
        else
          bif Nat.blt p 16 then
            CertificateNumbers.x352a0acf9018
          else
            bif Nat.blt p 17 then
              CertificateNumbers.x960346a3ead0
            else
              CertificateNumbers.x2881700e053e
  else
    bif Nat.blt p 27 then
      bif Nat.blt p 22 then
        bif Nat.blt p 20 then
          bif Nat.blt p 19 then
            CertificateNumbers.x16d14fa5c3d9
          else
            CertificateNumbers.x20b61c719a91
        else
          bif Nat.blt p 21 then
            CertificateNumbers.x4c9af510c734
          else
            CertificateNumbers.xd42b6bce01fa
      else
        bif Nat.blt p 24 then
          bif Nat.blt p 23 then
            CertificateNumbers.x67b89a842f92
          else
            CertificateNumbers.xdfd0fe476b40
        else
          bif Nat.blt p 25 then
            CertificateNumbers.xa19f65b071f4
          else
            bif Nat.blt p 26 then
              CertificateNumbers.x1dacd40e9a73
            else
              CertificateNumbers.xe9d0e20b6176
    else
      bif Nat.blt p 31 then
        bif Nat.blt p 29 then
          bif Nat.blt p 28 then
            CertificateNumbers.x76a542fa64d8
          else
            CertificateNumbers.xe6c30a43d1d6
        else
          bif Nat.blt p 30 then
            CertificateNumbers.xcaa5d3cc0b89
          else
            CertificateNumbers.x588754280496
      else
        bif Nat.blt p 33 then
          bif Nat.blt p 32 then
            CertificateNumbers.xce0b8767912e
          else
            CertificateNumbers.xc58802c670d0
        else
          bif Nat.blt p 34 then
            CertificateNumbers.x27e982ae6af3
          else
            bif Nat.blt p 35 then
              CertificateNumbers.x36e54826d29f
            else
              CertificateNumbers.xcff081cf1d94

def knots (p : ℕ) := ((page (p >>> 5)) >>> (116*(p &&& 31))) &&& ((1 <<< 116)-1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z14147x96 : Tiles 49 14147 96 :=
  tileBatch (by decide +kernel : testTiles 49 14147 96=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z14243x96 : Tiles 49 14243 96 :=
  tileBatch (by decide +kernel : testTiles 49 14243 96=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z14339x96 : Tiles 49 14339 96 :=
  tileBatch (by decide +kernel : testTiles 49 14339 96=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z14435x96 : Tiles 49 14435 96 :=
  tileBatch (by decide +kernel : testTiles 49 14435 96=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z14531x96 : Tiles 49 14531 96 :=
  tileBatch (by decide +kernel : testTiles 49 14531 96=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z14627x96 : Tiles 49 14627 96 :=
  tileBatch (by decide +kernel : testTiles 49 14627 96=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z14723x96 : Tiles 49 14723 96 :=
  tileBatch (by decide +kernel : testTiles 49 14723 96=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z14819x96 : Tiles 49 14819 96 :=
  tileBatch (by decide +kernel : testTiles 49 14819 96=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z14915x96 : Tiles 49 14915 96 :=
  tileBatch (by decide +kernel : testTiles 49 14915 96=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z15011x96 : Tiles 49 15011 96 :=
  tileBatch (by decide +kernel : testTiles 49 15011 96=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z15107x96 : Tiles 49 15107 96 :=
  tileBatch (by decide +kernel : testTiles 49 15107 96=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem z15203x72 : Tiles 49 15203 72 :=
  tileBatch (by decide +kernel : testTiles 49 15203 72=true)
private theorem u14243x192 : Tiles 49 14243 192 := tileJoin z14243x96 z14339x96
private theorem u14147x288 : Tiles 49 14147 288 := tileJoin z14147x96 u14243x192
private theorem u14531x192 : Tiles 49 14531 192 := tileJoin z14531x96 z14627x96
private theorem u14435x288 : Tiles 49 14435 288 := tileJoin z14435x96 u14531x192
private theorem u14147x576 : Tiles 49 14147 576 := tileJoin u14147x288 u14435x288
private theorem u14819x192 : Tiles 49 14819 192 := tileJoin z14819x96 z14915x96
private theorem u14723x288 : Tiles 49 14723 288 := tileJoin z14723x96 u14819x192
private theorem u15107x168 : Tiles 49 15107 168 := tileJoin z15107x96 z15203x72
private theorem u15011x264 : Tiles 49 15011 264 := tileJoin z15011x96 u15107x168
private theorem u14723x552 : Tiles 49 14723 552 := tileJoin u14723x288 u15011x264
private theorem u14147x1128 : Tiles 49 14147 1128 := tileJoin u14147x576 u14723x552
private theorem pinCertificate : Pins 49 (origin 49) (Mesh.cellCount 49+1) := allPins (by decide) u14147x1128
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v0x32 : PageOK 49 knots Q49Registers.table 0 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 0 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v32x32 : PageOK 49 knots Q49Registers.table 32 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 32 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v64x32 : PageOK 49 knots Q49Registers.table 64 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 64 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v96x32 : PageOK 49 knots Q49Registers.table 96 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 96 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v128x32 : PageOK 49 knots Q49Registers.table 128 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 128 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v160x32 : PageOK 49 knots Q49Registers.table 160 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 160 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v192x32 : PageOK 49 knots Q49Registers.table 192 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 192 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v224x32 : PageOK 49 knots Q49Registers.table 224 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 224 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v256x32 : PageOK 49 knots Q49Registers.table 256 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 256 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v288x32 : PageOK 49 knots Q49Registers.table 288 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 288 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v320x32 : PageOK 49 knots Q49Registers.table 320 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 320 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v352x32 : PageOK 49 knots Q49Registers.table 352 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 352 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v384x32 : PageOK 49 knots Q49Registers.table 384 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 384 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v416x32 : PageOK 49 knots Q49Registers.table 416 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 416 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v448x32 : PageOK 49 knots Q49Registers.table 448 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 448 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v480x32 : PageOK 49 knots Q49Registers.table 480 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 480 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v512x32 : PageOK 49 knots Q49Registers.table 512 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 512 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v544x32 : PageOK 49 knots Q49Registers.table 544 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 544 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v576x32 : PageOK 49 knots Q49Registers.table 576 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 576 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v608x32 : PageOK 49 knots Q49Registers.table 608 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 608 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v640x32 : PageOK 49 knots Q49Registers.table 640 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 640 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v672x32 : PageOK 49 knots Q49Registers.table 672 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 672 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v704x32 : PageOK 49 knots Q49Registers.table 704 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 704 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v736x32 : PageOK 49 knots Q49Registers.table 736 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 736 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v768x32 : PageOK 49 knots Q49Registers.table 768 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 768 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v800x32 : PageOK 49 knots Q49Registers.table 800 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 800 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v832x32 : PageOK 49 knots Q49Registers.table 832 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 832 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v864x32 : PageOK 49 knots Q49Registers.table 864 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 864 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v896x32 : PageOK 49 knots Q49Registers.table 896 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 896 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v928x32 : PageOK 49 knots Q49Registers.table 928 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 928 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v960x32 : PageOK 49 knots Q49Registers.table 960 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 960 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v992x32 : PageOK 49 knots Q49Registers.table 992 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 992 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v1024x32 : PageOK 49 knots Q49Registers.table 1024 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 1024 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v1056x32 : PageOK 49 knots Q49Registers.table 1056 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 1056 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v1088x32 : PageOK 49 knots Q49Registers.table 1088 32 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 1088 32=true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem v1120x8 : PageOK 49 knots Q49Registers.table 1120 8 :=
  page_ok (by decide +kernel : RangeEnvelope.pageTest knots Q49Registers.table 1120 8=true)
private theorem b0x64 : PageOK 49 knots Q49Registers.table 0 64 := page_join v0x32 v32x32
private theorem b64x64 : PageOK 49 knots Q49Registers.table 64 64 := page_join v64x32 v96x32
private theorem b0x128 : PageOK 49 knots Q49Registers.table 0 128 := page_join b0x64 b64x64
private theorem b128x64 : PageOK 49 knots Q49Registers.table 128 64 := page_join v128x32 v160x32
private theorem b224x64 : PageOK 49 knots Q49Registers.table 224 64 := page_join v224x32 v256x32
private theorem b192x96 : PageOK 49 knots Q49Registers.table 192 96 := page_join v192x32 b224x64
private theorem b128x160 : PageOK 49 knots Q49Registers.table 128 160 := page_join b128x64 b192x96
private theorem b0x288 : PageOK 49 knots Q49Registers.table 0 288 := page_join b0x128 b128x160
private theorem b288x64 : PageOK 49 knots Q49Registers.table 288 64 := page_join v288x32 v320x32
private theorem b352x64 : PageOK 49 knots Q49Registers.table 352 64 := page_join v352x32 v384x32
private theorem b288x128 : PageOK 49 knots Q49Registers.table 288 128 := page_join b288x64 b352x64
private theorem b416x64 : PageOK 49 knots Q49Registers.table 416 64 := page_join v416x32 v448x32
private theorem b512x64 : PageOK 49 knots Q49Registers.table 512 64 := page_join v512x32 v544x32
private theorem b480x96 : PageOK 49 knots Q49Registers.table 480 96 := page_join v480x32 b512x64
private theorem b416x160 : PageOK 49 knots Q49Registers.table 416 160 := page_join b416x64 b480x96
private theorem b288x288 : PageOK 49 knots Q49Registers.table 288 288 := page_join b288x128 b416x160
private theorem b0x576 : PageOK 49 knots Q49Registers.table 0 576 := page_join b0x288 b288x288
private theorem b576x64 : PageOK 49 knots Q49Registers.table 576 64 := page_join v576x32 v608x32
private theorem b640x64 : PageOK 49 knots Q49Registers.table 640 64 := page_join v640x32 v672x32
private theorem b576x128 : PageOK 49 knots Q49Registers.table 576 128 := page_join b576x64 b640x64
private theorem b704x64 : PageOK 49 knots Q49Registers.table 704 64 := page_join v704x32 v736x32
private theorem b800x64 : PageOK 49 knots Q49Registers.table 800 64 := page_join v800x32 v832x32
private theorem b768x96 : PageOK 49 knots Q49Registers.table 768 96 := page_join v768x32 b800x64
private theorem b704x160 : PageOK 49 knots Q49Registers.table 704 160 := page_join b704x64 b768x96
private theorem b576x288 : PageOK 49 knots Q49Registers.table 576 288 := page_join b576x128 b704x160
private theorem b864x64 : PageOK 49 knots Q49Registers.table 864 64 := page_join v864x32 v896x32
private theorem b928x64 : PageOK 49 knots Q49Registers.table 928 64 := page_join v928x32 v960x32
private theorem b864x128 : PageOK 49 knots Q49Registers.table 864 128 := page_join b864x64 b928x64
private theorem b992x64 : PageOK 49 knots Q49Registers.table 992 64 := page_join v992x32 v1024x32
private theorem b1088x40 : PageOK 49 knots Q49Registers.table 1088 40 := page_join v1088x32 v1120x8
private theorem b1056x72 : PageOK 49 knots Q49Registers.table 1056 72 := page_join v1056x32 b1088x40
private theorem b992x136 : PageOK 49 knots Q49Registers.table 992 136 := page_join b992x64 b1056x72
private theorem b864x264 : PageOK 49 knots Q49Registers.table 864 264 := page_join b864x128 b992x136
private theorem b576x552 : PageOK 49 knots Q49Registers.table 576 552 := page_join b576x288 b864x264
private theorem b0x1128 : PageOK 49 knots Q49Registers.table 0 1128 := page_join b0x576 b576x552

noncomputable def grid : CellPages.Grid 49 0 (Mesh.cellCount 49) :=
  KnotGrid.grid (by decide) knots Q49Registers.table (RangeEnvelope.span (by decide) _ _ pinCertificate b0x1128)

end PrimePowerAP.Q49Knots

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages CellCheck SignedRows WordOps LaneTools PackedPower

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def lower : {v : ℕ // v=Nat.mul Q49Knots.grid.lo 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def upper : {v : ℕ // v=Nat.mul Q49Knots.grid.hi 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate41 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 41)=true} :=
  ⟨(),by decide +kernel⟩

theorem c41 : check Q49Knots.grid Q49Family.family 41=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 41 (by decide) lower upper gate41

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate39 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 39)=true} :=
  ⟨(),by decide +kernel⟩

theorem c39 : check Q49Knots.grid Q49Family.family 39=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 39 (by decide) lower upper gate39

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate28 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 28)=true} :=
  ⟨(),by decide +kernel⟩

theorem c28 : check Q49Knots.grid Q49Family.family 28=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 28 (by decide) lower upper gate28

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate40 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 40)=true} :=
  ⟨(),by decide +kernel⟩

theorem c40 : check Q49Knots.grid Q49Family.family 40=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 40 (by decide) lower upper gate40

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate5 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 5)=true} :=
  ⟨(),by decide +kernel⟩

theorem c5 : check Q49Knots.grid Q49Family.family 5=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 5 (by decide) lower upper gate5

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate8 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 8)=true} :=
  ⟨(),by decide +kernel⟩

theorem c8 : check Q49Knots.grid Q49Family.family 8=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 8 (by decide) lower upper gate8

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate11 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 11)=true} :=
  ⟨(),by decide +kernel⟩

theorem c11 : check Q49Knots.grid Q49Family.family 11=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 11 (by decide) lower upper gate11

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate0 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 0)=true} :=
  ⟨(),by decide +kernel⟩

theorem c0 : check Q49Knots.grid Q49Family.family 0=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 0 (by decide) lower upper gate0

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate19 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 19)=true} :=
  ⟨(),by decide +kernel⟩

theorem c19 : check Q49Knots.grid Q49Family.family 19=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 19 (by decide) lower upper gate19

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate23 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 23)=true} :=
  ⟨(),by decide +kernel⟩

theorem c23 : check Q49Knots.grid Q49Family.family 23=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 23 (by decide) lower upper gate23

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate37 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 37)=true} :=
  ⟨(),by decide +kernel⟩

theorem c37 : check Q49Knots.grid Q49Family.family 37=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 37 (by decide) lower upper gate37

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate18 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 18)=true} :=
  ⟨(),by decide +kernel⟩

theorem c18 : check Q49Knots.grid Q49Family.family 18=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 18 (by decide) lower upper gate18

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate24 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 24)=true} :=
  ⟨(),by decide +kernel⟩

theorem c24 : check Q49Knots.grid Q49Family.family 24=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 24 (by decide) lower upper gate24

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate20 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 20)=true} :=
  ⟨(),by decide +kernel⟩

theorem c20 : check Q49Knots.grid Q49Family.family 20=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 20 (by decide) lower upper gate20

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate9 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 9)=true} :=
  ⟨(),by decide +kernel⟩

theorem c9 : check Q49Knots.grid Q49Family.family 9=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 9 (by decide) lower upper gate9

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate35 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 35)=true} :=
  ⟨(),by decide +kernel⟩

theorem c35 : check Q49Knots.grid Q49Family.family 35=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 35 (by decide) lower upper gate35

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate14 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 14)=true} :=
  ⟨(),by decide +kernel⟩

theorem c14 : check Q49Knots.grid Q49Family.family 14=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 14 (by decide) lower upper gate14

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate15 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 15)=true} :=
  ⟨(),by decide +kernel⟩

theorem c15 : check Q49Knots.grid Q49Family.family 15=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 15 (by decide) lower upper gate15

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate16 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 16)=true} :=
  ⟨(),by decide +kernel⟩

theorem c16 : check Q49Knots.grid Q49Family.family 16=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 16 (by decide) lower upper gate16

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate32 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 32)=true} :=
  ⟨(),by decide +kernel⟩

theorem c32 : check Q49Knots.grid Q49Family.family 32=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 32 (by decide) lower upper gate32

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate21 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 21)=true} :=
  ⟨(),by decide +kernel⟩

theorem c21 : check Q49Knots.grid Q49Family.family 21=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 21 (by decide) lower upper gate21

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate36 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 36)=true} :=
  ⟨(),by decide +kernel⟩

theorem c36 : check Q49Knots.grid Q49Family.family 36=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 36 (by decide) lower upper gate36

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate2 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 2)=true} :=
  ⟨(),by decide +kernel⟩

theorem c2 : check Q49Knots.grid Q49Family.family 2=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 2 (by decide) lower upper gate2

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate29 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 29)=true} :=
  ⟨(),by decide +kernel⟩

theorem c29 : check Q49Knots.grid Q49Family.family 29=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 29 (by decide) lower upper gate29

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate25 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 25)=true} :=
  ⟨(),by decide +kernel⟩

theorem c25 : check Q49Knots.grid Q49Family.family 25=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 25 (by decide) lower upper gate25

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate17 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 17)=true} :=
  ⟨(),by decide +kernel⟩

theorem c17 : check Q49Knots.grid Q49Family.family 17=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 17 (by decide) lower upper gate17

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate34 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 34)=true} :=
  ⟨(),by decide +kernel⟩

theorem c34 : check Q49Knots.grid Q49Family.family 34=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 34 (by decide) lower upper gate34

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate31 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 31)=true} :=
  ⟨(),by decide +kernel⟩

theorem c31 : check Q49Knots.grid Q49Family.family 31=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 31 (by decide) lower upper gate31

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate3 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 3)=true} :=
  ⟨(),by decide +kernel⟩

theorem c3 : check Q49Knots.grid Q49Family.family 3=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 3 (by decide) lower upper gate3

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate38 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 38)=true} :=
  ⟨(),by decide +kernel⟩

theorem c38 : check Q49Knots.grid Q49Family.family 38=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 38 (by decide) lower upper gate38

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate22 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 22)=true} :=
  ⟨(),by decide +kernel⟩

theorem c22 : check Q49Knots.grid Q49Family.family 22=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 22 (by decide) lower upper gate22

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate30 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 30)=true} :=
  ⟨(),by decide +kernel⟩

theorem c30 : check Q49Knots.grid Q49Family.family 30=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 30 (by decide) lower upper gate30

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate27 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 27)=true} :=
  ⟨(),by decide +kernel⟩

theorem c27 : check Q49Knots.grid Q49Family.family 27=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 27 (by decide) lower upper gate27

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate12 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 12)=true} :=
  ⟨(),by decide +kernel⟩

theorem c12 : check Q49Knots.grid Q49Family.family 12=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 12 (by decide) lower upper gate12

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate33 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 33)=true} :=
  ⟨(),by decide +kernel⟩

theorem c33 : check Q49Knots.grid Q49Family.family 33=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 33 (by decide) lower upper gate33

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate6 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 6)=true} :=
  ⟨(),by decide +kernel⟩

theorem c6 : check Q49Knots.grid Q49Family.family 6=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 6 (by decide) lower upper gate6

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate7 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 7)=true} :=
  ⟨(),by decide +kernel⟩

theorem c7 : check Q49Knots.grid Q49Family.family 7=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 7 (by decide) lower upper gate7

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate26 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 26)=true} :=
  ⟨(),by decide +kernel⟩

theorem c26 : check Q49Knots.grid Q49Family.family 26=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 26 (by decide) lower upper gate26

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate1 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 1)=true} :=
  ⟨(),by decide +kernel⟩

theorem c1 : check Q49Knots.grid Q49Family.family 1=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 1 (by decide) lower upper gate1

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate10 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 10)=true} :=
  ⟨(),by decide +kernel⟩

theorem c10 : check Q49Knots.grid Q49Family.family 10=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 10 (by decide) lower upper gate10

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate4 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 4)=true} :=
  ⟨(),by decide +kernel⟩

theorem c4 : check Q49Knots.grid Q49Family.family 4=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 4 (by decide) lower upper gate4

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments

open Cyclic Mesh CellPages SignedRows
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate13 : {_u : PUnit // JointClassGate.run 49 lower.val upper.val (ExactClassGate.words Q49Family.family 13)=true} :=
  ⟨(),by decide +kernel⟩

theorem c13 : check Q49Knots.grid Q49Family.family 13=true :=
  JointClassGate.from_cache (by decide) Q49Knots.grid Q49Family.family 13 (by decide) lower upper gate13

end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments
end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments
end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Moments
end PrimePowerAP.Q49Moments

namespace PrimePowerAP.Q49Checks

open Cyclic Mesh CellPages CellCheck SignedRows WordOps LaneTools PackedPower Q49Moments

theorem finite_checks (a : ℕ) (ha : a<49) (hc : a.Coprime 49) (i : ℕ) (hi : i<cellCount 49) :
    checked 49 a i := by
  obtain ⟨h,eqn⟩ := cls_spec (q:=49) (by decide) hc
  have repr : res 49 (cls 49 a)=a := eqn.trans (Nat.mod_eq_of_lt ha)
  have all (c : ℕ) (bound : c < size 49) : check Q49Knots.grid Q49Family.family c=true := by
    change c < 42 at bound
    interval_cases c
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
    · exact c11
    · exact c12
    · exact c13
    · exact c14
    · exact c15
    · exact c16
    · exact c17
    · exact c18
    · exact c19
    · exact c20
    · exact c21
    · exact c22
    · exact c23
    · exact c24
    · exact c25
    · exact c26
    · exact c27
    · exact c28
    · exact c29
    · exact c30
    · exact c31
    · exact c32
    · exact c33
    · exact c34
    · exact c35
    · exact c36
    · exact c37
    · exact c38
    · exact c39
    · exact c40
    · exact c41
  rw [← repr]
  exact CellPages.sound (by decide) h _ _ (all _ h) i hi

end PrimePowerAP.Q49Checks
