import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CommonScalar
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge

namespace PrimePowerAP.Q27Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic Q27Base

private theorem list_force (xs : List ℕ) : xs.map (fun v => Nat.mul v 1)=xs := by
  simp


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rowsBox1 : {v : List ℕ // v=(SeedCache.starting seed).map (fun x => Nat.mul x 1)} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

noncomputable def c1 : Rows 27 1 :=
  startRows (by decide) base rowsBox1.val ((rowsBox1.property.trans (list_force _)).trans baseRows.symm)

end PrimePowerAP.Q27Family

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 27 := by decide
private theorem divides : 2 ∣ Cyclic.size 27 := by decide
noncomputable abbrev chart := ComponentCyclo.table 27 2 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q27Family.c1

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord0 : {v : ℕ // v=Nat.mul (initWord 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Initial0 : FastConvolution.Table initWord 0 1 :=
  FastConvolution.push (f:=initWord) 0 InitialWord0
    (FastConvolution.empty initWord 1)

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 1 := Initial0
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q27Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 1 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 27 := by decide
private theorem divides : 3 ∣ Cyclic.size 27 := by decide
noncomputable abbrev chart := ComponentCyclo.table 27 3 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q27Family.c1

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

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
noncomputable def Initial0 : FastConvolution.Table initWord 0 2 :=
  FastConvolution.push (f:=initWord) 0 InitialWord0
    (FastConvolution.push (f:=initWord) 1 InitialWord1
    (FastConvolution.empty initWord 2))

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 2 := Initial0
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q27Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=27) (d:=3) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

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

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable2 : FastConvolution.Table point2 0 3 := Sample2N0
noncomputable abbrev samples2 := ClassProduct.read sampleTable2.vals
noncomputable abbrev output2 (r : ℕ) := FactorCyclo.output (q:=27) (d:=3) (by decide) (by decide) 2 r samples2

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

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

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable2 : FastConvolution.Table output2 0 2 := Output2N0
noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromSamples (q:=27) (d:=3) (by decide) (by decide) layer1 layer1 true (fun _=>rfl) samples2
    (fun t ht=>by
      have hi : t < 3 := ht
      simpa only [Nat.zero_add] using sampleTable2.valid t hi)
    (fun r=>ClassProduct.read outputTable2.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using outputTable2.valid r.val hi)

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=27) (d:=3) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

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

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable3 : FastConvolution.Table point3 0 3 := Sample3N0
noncomputable abbrev samples3 := ClassProduct.read sampleTable3.vals
noncomputable abbrev output3 (r : ℕ) := FactorCyclo.output (q:=27) (d:=3) (by decide) (by decide) 3 r samples3

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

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

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable3 : FastConvolution.Table output3 0 2 := Output3N0
noncomputable def layer3 : FactorCyclo.Layer chart 3 :=
  FactorCyclo.fromSamples (q:=27) (d:=3) (by decide) (by decide) layer2 layer1 false (by simp) samples3
    (fun t ht=>by
      have hi : t < 3 := ht
      simpa only [Nat.zero_add] using sampleTable3.valid t hi)
    (fun r=>ClassProduct.read outputTable3.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using outputTable3.valid r.val hi)

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point6 := FactorCyclo.point (q:=27) (d:=3) (by decide) (by decide) layer3 layer3 true

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point5 := FactorCyclo.point (q:=27) (d:=3) (by decide) (by decide) layer3 layer2 false

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 27 := by decide
private theorem divides : 1 ∣ Cyclic.size 27 := by decide
noncomputable abbrev chart := ComponentCyclo.table 27 1 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q27Family.c1

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=27) (d:=3) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=27) (d:=2) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 27 := by decide
private theorem divides : 9 ∣ Cyclic.size 27 := by decide
noncomputable abbrev chart := ComponentCyclo.table 27 9 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q27Family.c1

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD6

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 27 := by decide
private theorem divides : 6 ∣ Cyclic.size 27 := by decide
noncomputable abbrev chart := ComponentCyclo.table 27 6 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q27Family.c1

end PrimePowerAP.Q27FactorD6

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 27 := by decide
private theorem divides : 18 ∣ Cyclic.size 27 := by decide
noncomputable abbrev chart := ComponentCyclo.table 27 18 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q27Family.c1

end PrimePowerAP.Q27FactorD18
