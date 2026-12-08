import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcA
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcB
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcC
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcE

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 6 := (FastConvolution.join Initial0 Initial3 (by rfl))
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q27Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=27) (d:=18) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable2 : FastConvolution.Table point2 0 11 := (FastConvolution.join Sample2N0 (FastConvolution.join Sample2N3 (FastConvolution.join Sample2N6 Sample2N9 (by rfl)) (by rfl)) (by rfl))
noncomputable abbrev samples2 := ClassProduct.read sampleTable2.vals
noncomputable abbrev output2 (r : ℕ) := FactorCyclo.output (q:=27) (d:=18) (by decide) (by decide) 2 r samples2

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable2 : FastConvolution.Table output2 0 6 := (FastConvolution.join Output2N0 Output2N3 (by rfl))
noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromSamples (q:=27) (d:=18) (by decide) (by decide) layer1 layer1 true (fun _=>rfl) samples2
    (fun t ht=>by
      have hi : t < 11 := ht
      simpa only [Nat.zero_add] using sampleTable2.valid t hi)
    (fun r=>ClassProduct.read outputTable2.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using outputTable2.valid r.val hi)

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic FactorCyclo ComponentCyclo

private theorem divisorCases2 : ∀ d ∈ (18:ℕ).divisors, d=1 ∨ d=2 ∨ d=3 ∨ d=6 ∨ d=9 ∨ d=18 := by decide +kernel
noncomputable def layers2 (d : ℕ) (hd : d ∣ Cyclic.size 27) :
    FactorCyclo.Layer (ComponentCyclo.table 27 d (by decide) hd) 2 := by
  by_cases e1 : d=1
  · subst d
    exact Q27FactorD1.layer2
  by_cases e2 : d=2
  · subst d
    exact Q27FactorD2.layer2
  by_cases e3 : d=3
  · subst d
    exact Q27FactorD3.layer2
  by_cases e6 : d=6
  · subst d
    exact Q27FactorD6.layer2
  by_cases e9 : d=9
  · subst d
    exact Q27FactorD9.layer2
  by_cases e18 : d=18
  · subst d
    exact Q27FactorD18.layer2
  have h := divisorCases2 d (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
  exact False.elim (by omega)
noncomputable abbrev coordinates2 := FactorCyclo.combinedData (by decide : HistBank.Good 27) layers2
noncomputable def exact2 : ClassProduct.Rows 27 2 :=
  TraceIdentities.rows (by decide) coordinates2 (FactorCyclo.asValid (by decide) layers2)
noncomputable abbrev recovered2 := (exact2).data

noncomputable def c2 : ClassProduct.Rows 27 2 := exact2

end PrimePowerAP.Q27Family

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=27) (d:=18) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=27) (d:=18) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18
