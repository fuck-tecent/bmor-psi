import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcA

namespace PrimePowerAP.Q25Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic Q25Base

private theorem list_force (xs : List ℕ) : xs.map (fun v => Nat.mul v 1)=xs := by
  simp


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rowsBox1 : {v : List ℕ // v=(SeedCache.starting seed).map (fun x => Nat.mul x 1)} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

noncomputable def c1 : Rows 25 1 :=
  startRows (by decide) base rowsBox1.val ((rowsBox1.property.trans (list_force _)).trans baseRows.symm)

end PrimePowerAP.Q25Family

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 25 := by decide
private theorem divides : 20 ∣ Cyclic.size 25 := by decide
noncomputable abbrev chart := ComponentCyclo.table 25 20 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q25Family.c1

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD20

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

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
noncomputable def Initial3 : FastConvolution.Table initWord 3 3 :=
  FastConvolution.push (f:=initWord) 3 InitialWord3
    (FastConvolution.push (f:=initWord) 4 InitialWord4
    (FastConvolution.push (f:=initWord) 5 InitialWord5
    (FastConvolution.empty initWord 6)))

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD10

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 25 := by decide
private theorem divides : 10 ∣ Cyclic.size 25 := by decide
noncomputable abbrev chart := ComponentCyclo.table 25 10 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q25Family.c1

end PrimePowerAP.Q25FactorD10

namespace PrimePowerAP.Q25FactorD20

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

end PrimePowerAP.Q25FactorD20

namespace PrimePowerAP.Q25FactorD5

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 25 := by decide
private theorem divides : 5 ∣ Cyclic.size 25 := by decide
noncomputable abbrev chart := ComponentCyclo.table 25 5 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q25Family.c1

end PrimePowerAP.Q25FactorD5

namespace PrimePowerAP.Q25FactorD5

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

end PrimePowerAP.Q25FactorD5

namespace PrimePowerAP.Q25FactorD5

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord3 : {v : ℕ // v=Nat.mul (initWord 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Initial3 : FastConvolution.Table initWord 3 1 :=
  FastConvolution.push (f:=initWord) 3 InitialWord3
    (FastConvolution.empty initWord 4)

end PrimePowerAP.Q25FactorD5

namespace PrimePowerAP.Q25FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 25 := by decide
private theorem divides : 2 ∣ Cyclic.size 25 := by decide
noncomputable abbrev chart := ComponentCyclo.table 25 2 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q25Family.c1

end PrimePowerAP.Q25FactorD2

namespace PrimePowerAP.Q25FactorD4

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 25 := by decide
private theorem divides : 4 ∣ Cyclic.size 25 := by decide
noncomputable abbrev chart := ComponentCyclo.table 25 4 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q25Family.c1

end PrimePowerAP.Q25FactorD4

namespace PrimePowerAP.Q25FactorD5

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 4 := (FastConvolution.join Initial0 Initial3 (by rfl))
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q25Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 4 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q25FactorD5

namespace PrimePowerAP.Q25FactorD5

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=25) (d:=5) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q25FactorD5

namespace PrimePowerAP.Q25FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 25 := by decide
private theorem divides : 1 ∣ Cyclic.size 25 := by decide
noncomputable abbrev chart := ComponentCyclo.table 25 1 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q25Family.c1

end PrimePowerAP.Q25FactorD1
