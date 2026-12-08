import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcA

namespace PrimePowerAP.Q49Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic Q49Base

private theorem list_force (xs : List ℕ) : xs.map (fun v => Nat.mul v 1)=xs := by
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def scalarBox1 : {v : ℕ // v=Nat.mul (trim 64 (span 49 1) seed.scalar) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def s1 : Scalar 49 1 :=
  initial (by decide) base scalarBox1.val ((scalarBox1.property.trans (Nat.mul_one _)).trans baseScalar.symm) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rowsBox1 : {v : List ℕ // v=(SeedCache.starting seed).map (fun x => Nat.mul x 1)} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

noncomputable def c1 : Rows 49 1 :=
  startRows (by decide) base rowsBox1.val ((rowsBox1.property.trans (list_force _)).trans baseRows.symm)

end PrimePowerAP.Q49Family

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 49 := by decide
private theorem divides : 42 ∣ Cyclic.size 49 := by decide
noncomputable abbrev chart := ComponentCyclo.table 49 42 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q49Family.c1

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD42

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord6 : {v : ℕ // v=Nat.mul (initWord 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord7 : {v : ℕ // v=Nat.mul (initWord 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord8 : {v : ℕ // v=Nat.mul (initWord 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord9 : {v : ℕ // v=Nat.mul (initWord 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord10 : {v : ℕ // v=Nat.mul (initWord 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord11 : {v : ℕ // v=Nat.mul (initWord 11) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Initial6 : FastConvolution.Table initWord 6 6 :=
  FastConvolution.push (f:=initWord) 6 InitialWord6
    (FastConvolution.push (f:=initWord) 7 InitialWord7
    (FastConvolution.push (f:=initWord) 8 InitialWord8
    (FastConvolution.push (f:=initWord) 9 InitialWord9
    (FastConvolution.push (f:=initWord) 10 InitialWord10
    (FastConvolution.push (f:=initWord) 11 InitialWord11
    (FastConvolution.empty initWord 12))))))

end PrimePowerAP.Q49FactorD42

namespace PrimePowerAP.Q49FactorD7

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 49 := by decide
private theorem divides : 7 ∣ Cyclic.size 49 := by decide
noncomputable abbrev chart := ComponentCyclo.table 49 7 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q49Family.c1

end PrimePowerAP.Q49FactorD7

namespace PrimePowerAP.Q49FactorD6

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 49 := by decide
private theorem divides : 6 ∣ Cyclic.size 49 := by decide
noncomputable abbrev chart := ComponentCyclo.table 49 6 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q49Family.c1

end PrimePowerAP.Q49FactorD6

namespace PrimePowerAP.Q49FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 49 := by decide
private theorem divides : 1 ∣ Cyclic.size 49 := by decide
noncomputable abbrev chart := ComponentCyclo.table 49 1 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q49Family.c1

end PrimePowerAP.Q49FactorD1

namespace PrimePowerAP.Q49Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic Q49Base

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def scalarGuard : {_u : PUnit // ScalarGuardChain.checks 49 s1.data 1 6 s1.data=true} := ⟨(),by decide +kernel⟩

noncomputable def s2 : Scalar 49 2 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 2 (by decide) (by decide)
noncomputable def s3 : Scalar 49 3 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 3 (by decide) (by decide)
noncomputable def s4 : Scalar 49 4 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 4 (by decide) (by decide)
noncomputable def s5 : Scalar 49 5 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 5 (by decide) (by decide)
noncomputable def s6 : Scalar 49 6 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 6 (by decide) (by decide)
noncomputable def s7 : Scalar 49 7 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 7 (by decide) (by decide)

end PrimePowerAP.Q49Family

namespace PrimePowerAP.Q49FactorD7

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

end PrimePowerAP.Q49FactorD7

namespace PrimePowerAP.Q49FactorD14

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 49 := by decide
private theorem divides : 14 ∣ Cyclic.size 49 := by decide
noncomputable abbrev chart := ComponentCyclo.table 49 14 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q49Family.c1

end PrimePowerAP.Q49FactorD14

namespace PrimePowerAP.Q49FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 49 := by decide
private theorem divides : 3 ∣ Cyclic.size 49 := by decide
noncomputable abbrev chart := ComponentCyclo.table 49 3 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q49Family.c1

end PrimePowerAP.Q49FactorD3

namespace PrimePowerAP.Q49FactorD7

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 6 := Initial0
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q49Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q49FactorD7

namespace PrimePowerAP.Q49FactorD7

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=49) (d:=7) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q49FactorD7

namespace PrimePowerAP.Q49FactorD7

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

end PrimePowerAP.Q49FactorD7
