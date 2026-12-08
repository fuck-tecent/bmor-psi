import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q9CalcA

namespace PrimePowerAP.Q9FactorD2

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

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 1 := Initial0
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q9Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 1 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=9) (d:=2) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord0 : {v : ℕ // v=Nat.mul (point2 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=2) (by decide) (by decide) (by decide)
    layer1 layer1 true (fun _=>rfl) Sample2NWord0.val (Sample2NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=9) (d:=2) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=9) (d:=2) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord0 : {v : ℕ // v=Nat.mul (point2 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=1) (by decide) (by decide) (by decide)
    layer1 layer1 true (fun _=>rfl) Sample2NWord0.val (Sample2NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=9) (d:=1) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord0 : {v : ℕ // v=Nat.mul (point4 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer4 : FactorCyclo.Layer chart 4 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=1) (by decide) (by decide) (by decide)
    layer2 layer2 true (fun _=>rfl) Sample4NWord0.val (Sample4NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord1 : {v : ℕ // v=Nat.mul (initWord 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Initial1 : FastConvolution.Table initWord 1 1 :=
  FastConvolution.push (f:=initWord) 1 InitialWord1
    (FastConvolution.empty initWord 2)

end PrimePowerAP.Q9FactorD3

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord0 : {v : ℕ // v=Nat.mul (point4 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer4 : FactorCyclo.Layer chart 4 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=2) (by decide) (by decide) (by decide)
    layer2 layer2 true (fun _=>rfl) Sample4NWord0.val (Sample4NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=9) (d:=1) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord0 : {v : ℕ // v=Nat.mul (point3 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer3 : FactorCyclo.Layer chart 3 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=1) (by decide) (by decide) (by decide)
    layer2 layer1 false (by simp) Sample3NWord0.val (Sample3NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point6 := FactorCyclo.point (q:=9) (d:=1) (by decide) (by decide) layer3 layer3 true

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point7 := FactorCyclo.point (q:=9) (d:=1) (by decide) (by decide) layer4 layer3 false

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord0 : {v : ℕ // v=Nat.mul (point7 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point5 := FactorCyclo.point (q:=9) (d:=1) (by decide) (by decide) layer3 layer2 false

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord0 : {v : ℕ // v=Nat.mul (point6 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer6 : FactorCyclo.Layer chart 6 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=1) (by decide) (by decide) (by decide)
    layer3 layer3 true (fun _=>rfl) Sample6NWord0.val (Sample6NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer7 : FactorCyclo.Layer chart 7 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=1) (by decide) (by decide) (by decide)
    layer4 layer3 false (by simp) Sample7NWord0.val (Sample7NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord0 : {v : ℕ // v=Nat.mul (point5 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer5 : FactorCyclo.Layer chart 5 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=1) (by decide) (by decide) (by decide)
    layer3 layer2 false (by simp) Sample5NWord0.val (Sample5NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord0 : {v : ℕ // v=Nat.mul (point3 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer3 : FactorCyclo.Layer chart 3 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=2) (by decide) (by decide) (by decide)
    layer2 layer1 false (by simp) Sample3NWord0.val (Sample3NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point7 := FactorCyclo.point (q:=9) (d:=2) (by decide) (by decide) layer4 layer3 false

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord0 : {v : ℕ // v=Nat.mul (point7 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer7 : FactorCyclo.Layer chart 7 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=2) (by decide) (by decide) (by decide)
    layer4 layer3 false (by simp) Sample7NWord0.val (Sample7NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point6 := FactorCyclo.point (q:=9) (d:=2) (by decide) (by decide) layer3 layer3 true

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord0 : {v : ℕ // v=Nat.mul (point6 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer6 : FactorCyclo.Layer chart 6 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=2) (by decide) (by decide) (by decide)
    layer3 layer3 true (fun _=>rfl) Sample6NWord0.val (Sample6NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point5 := FactorCyclo.point (q:=9) (d:=2) (by decide) (by decide) layer3 layer2 false

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord0 : {v : ℕ // v=Nat.mul (point5 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer5 : FactorCyclo.Layer chart 5 :=
  FactorCyclo.fromUnitSample (q:=9) (d:=2) (by decide) (by decide) (by decide)
    layer3 layer2 false (by simp) Sample5NWord0.val (Sample5NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD6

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

end PrimePowerAP.Q9FactorD6

namespace PrimePowerAP.Q9FactorD6

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord1 : {v : ℕ // v=Nat.mul (initWord 1) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Initial1 : FastConvolution.Table initWord 1 1 :=
  FastConvolution.push (f:=initWord) 1 InitialWord1
    (FastConvolution.empty initWord 2)

end PrimePowerAP.Q9FactorD6

namespace PrimePowerAP.Q9FactorD3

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

end PrimePowerAP.Q9FactorD3

namespace PrimePowerAP.Q9FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 2 := (FastConvolution.join Initial0 Initial1 (by rfl))
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q9Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q9FactorD3

namespace PrimePowerAP.Q9FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=9) (d:=3) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q9FactorD3

namespace PrimePowerAP.Q9FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord0 : {v : ℕ // v=Nat.mul (point2 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2N0 : FastConvolution.Table point2 0 1 :=
  FastConvolution.push (f:=point2) 0 Sample2NWord0
    (FastConvolution.empty point2 1)

end PrimePowerAP.Q9FactorD3

namespace PrimePowerAP.Q9FactorD6

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 2 := (FastConvolution.join Initial0 Initial1 (by rfl))
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q9Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q9FactorD6

namespace PrimePowerAP.Q9FactorD6

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=9) (d:=6) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q9FactorD6
