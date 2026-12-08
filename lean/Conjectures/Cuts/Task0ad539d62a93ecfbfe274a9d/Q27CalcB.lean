import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcA

namespace PrimePowerAP.Q27FactorD3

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
noncomputable def Sample6N0 : FastConvolution.Table point6 0 3 :=
  FastConvolution.push (f:=point6) 0 Sample6NWord0
    (FastConvolution.push (f:=point6) 1 Sample6NWord1
    (FastConvolution.push (f:=point6) 2 Sample6NWord2
    (FastConvolution.empty point6 3)))

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable6 : FastConvolution.Table point6 0 3 := Sample6N0
noncomputable abbrev samples6 := ClassProduct.read sampleTable6.vals
noncomputable abbrev output6 (r : ℕ) := FactorCyclo.output (q:=27) (d:=3) (by decide) (by decide) 6 r samples6

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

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
noncomputable def Output6N0 : FastConvolution.Table output6 0 2 :=
  FastConvolution.push (f:=output6) 0 Output6NWord0
    (FastConvolution.push (f:=output6) 1 Output6NWord1
    (FastConvolution.empty output6 2))

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable6 : FastConvolution.Table output6 0 2 := Output6N0
noncomputable def layer6 : FactorCyclo.Layer chart 6 :=
  FactorCyclo.fromSamples (q:=27) (d:=3) (by decide) (by decide) layer3 layer3 true (fun _=>rfl) samples6
    (fun t ht=>by
      have hi : t < 3 := ht
      simpa only [Nat.zero_add] using sampleTable6.valid t hi)
    (fun r=>ClassProduct.read outputTable6.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using outputTable6.valid r.val hi)

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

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
noncomputable def Sample5N0 : FastConvolution.Table point5 0 3 :=
  FastConvolution.push (f:=point5) 0 Sample5NWord0
    (FastConvolution.push (f:=point5) 1 Sample5NWord1
    (FastConvolution.push (f:=point5) 2 Sample5NWord2
    (FastConvolution.empty point5 3)))

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable5 : FastConvolution.Table point5 0 3 := Sample5N0
noncomputable abbrev samples5 := ClassProduct.read sampleTable5.vals
noncomputable abbrev output5 (r : ℕ) := FactorCyclo.output (q:=27) (d:=3) (by decide) (by decide) 5 r samples5

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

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
noncomputable def Output5N0 : FastConvolution.Table output5 0 2 :=
  FastConvolution.push (f:=output5) 0 Output5NWord0
    (FastConvolution.push (f:=output5) 1 Output5NWord1
    (FastConvolution.empty output5 2))

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable5 : FastConvolution.Table output5 0 2 := Output5N0
noncomputable def layer5 : FactorCyclo.Layer chart 5 :=
  FactorCyclo.fromSamples (q:=27) (d:=3) (by decide) (by decide) layer3 layer2 false (by simp) samples5
    (fun t ht=>by
      have hi : t < 3 := ht
      simpa only [Nat.zero_add] using sampleTable5.valid t hi)
    (fun r=>ClassProduct.read outputTable5.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using outputTable5.valid r.val hi)

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD1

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

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD3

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
noncomputable def Sample4N0 : FastConvolution.Table point4 0 3 :=
  FastConvolution.push (f:=point4) 0 Sample4NWord0
    (FastConvolution.push (f:=point4) 1 Sample4NWord1
    (FastConvolution.push (f:=point4) 2 Sample4NWord2
    (FastConvolution.empty point4 3)))

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable4 : FastConvolution.Table point4 0 3 := Sample4N0
noncomputable abbrev samples4 := ClassProduct.read sampleTable4.vals
noncomputable abbrev output4 (r : ℕ) := FactorCyclo.output (q:=27) (d:=3) (by decide) (by decide) 4 r samples4

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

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
noncomputable def Output4N0 : FastConvolution.Table output4 0 2 :=
  FastConvolution.push (f:=output4) 0 Output4NWord0
    (FastConvolution.push (f:=output4) 1 Output4NWord1
    (FastConvolution.empty output4 2))

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable4 : FastConvolution.Table output4 0 2 := Output4N0
noncomputable def layer4 : FactorCyclo.Layer chart 4 :=
  FactorCyclo.fromSamples (q:=27) (d:=3) (by decide) (by decide) layer2 layer2 true (fun _=>rfl) samples4
    (fun t ht=>by
      have hi : t < 3 := ht
      simpa only [Nat.zero_add] using sampleTable4.valid t hi)
    (fun r=>ClassProduct.read outputTable4.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using outputTable4.valid r.val hi)

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point7 := FactorCyclo.point (q:=27) (d:=3) (by decide) (by decide) layer4 layer3 false

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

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
noncomputable def Sample7N0 : FastConvolution.Table point7 0 3 :=
  FastConvolution.push (f:=point7) 0 Sample7NWord0
    (FastConvolution.push (f:=point7) 1 Sample7NWord1
    (FastConvolution.push (f:=point7) 2 Sample7NWord2
    (FastConvolution.empty point7 3)))

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable7 : FastConvolution.Table point7 0 3 := Sample7N0
noncomputable abbrev samples7 := ClassProduct.read sampleTable7.vals
noncomputable abbrev output7 (r : ℕ) := FactorCyclo.output (q:=27) (d:=3) (by decide) (by decide) 7 r samples7

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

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
noncomputable def Output7N0 : FastConvolution.Table output7 0 2 :=
  FastConvolution.push (f:=output7) 0 Output7NWord0
    (FastConvolution.push (f:=output7) 1 Output7NWord1
    (FastConvolution.empty output7 2))

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable7 : FastConvolution.Table output7 0 2 := Output7N0
noncomputable def layer7 : FactorCyclo.Layer chart 7 :=
  FactorCyclo.fromSamples (q:=27) (d:=3) (by decide) (by decide) layer4 layer3 false (by simp) samples7
    (fun t ht=>by
      have hi : t < 3 := ht
      simpa only [Nat.zero_add] using sampleTable7.valid t hi)
    (fun r=>ClassProduct.read outputTable7.vals r.val)
    (fun r=>by
      have hi : r.val < 2 := r.isLt
      simpa only [Nat.zero_add] using outputTable7.valid r.val hi)

end PrimePowerAP.Q27FactorD3

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord0 : {v : ℕ // v=Nat.mul (point2 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=2) (by decide) (by decide) (by decide)
    layer1 layer1 true (fun _=>rfl) Sample2NWord0.val (Sample2NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=27) (d:=2) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord0 : {v : ℕ // v=Nat.mul (point4 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer4 : FactorCyclo.Layer chart 4 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=2) (by decide) (by decide) (by decide)
    layer2 layer2 true (fun _=>rfl) Sample4NWord0.val (Sample4NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=27) (d:=2) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord0 : {v : ℕ // v=Nat.mul (point3 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer3 : FactorCyclo.Layer chart 3 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=2) (by decide) (by decide) (by decide)
    layer2 layer1 false (by simp) Sample3NWord0.val (Sample3NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point6 := FactorCyclo.point (q:=27) (d:=2) (by decide) (by decide) layer3 layer3 true

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord0 : {v : ℕ // v=Nat.mul (point6 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer6 : FactorCyclo.Layer chart 6 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=2) (by decide) (by decide) (by decide)
    layer3 layer3 true (fun _=>rfl) Sample6NWord0.val (Sample6NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point5 := FactorCyclo.point (q:=27) (d:=2) (by decide) (by decide) layer3 layer2 false

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord0 : {v : ℕ // v=Nat.mul (point5 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer5 : FactorCyclo.Layer chart 5 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=2) (by decide) (by decide) (by decide)
    layer3 layer2 false (by simp) Sample5NWord0.val (Sample5NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point7 := FactorCyclo.point (q:=27) (d:=2) (by decide) (by decide) layer4 layer3 false

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord0 : {v : ℕ // v=Nat.mul (point7 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer7 : FactorCyclo.Layer chart 7 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=2) (by decide) (by decide) (by decide)
    layer4 layer3 false (by simp) Sample7NWord0.val (Sample7NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD2

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 1 := Initial0
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q27Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 1 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=27) (d:=1) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample2NWord0 : {v : ℕ // v=Nat.mul (point2 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer2 : FactorCyclo.Layer chart 2 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=1) (by decide) (by decide) (by decide)
    layer1 layer1 true (fun _=>rfl) Sample2NWord0.val (Sample2NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point4 := FactorCyclo.point (q:=27) (d:=1) (by decide) (by decide) layer2 layer2 true

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample4NWord0 : {v : ℕ // v=Nat.mul (point4 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point3 := FactorCyclo.point (q:=27) (d:=1) (by decide) (by decide) layer2 layer1 false

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer4 : FactorCyclo.Layer chart 4 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=1) (by decide) (by decide) (by decide)
    layer2 layer2 true (fun _=>rfl) Sample4NWord0.val (Sample4NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample3NWord0 : {v : ℕ // v=Nat.mul (point3 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer3 : FactorCyclo.Layer chart 3 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=1) (by decide) (by decide) (by decide)
    layer2 layer1 false (by simp) Sample3NWord0.val (Sample3NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point5 := FactorCyclo.point (q:=27) (d:=1) (by decide) (by decide) layer3 layer2 false

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point6 := FactorCyclo.point (q:=27) (d:=1) (by decide) (by decide) layer3 layer3 true

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample6NWord0 : {v : ℕ // v=Nat.mul (point6 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point7 := FactorCyclo.point (q:=27) (d:=1) (by decide) (by decide) layer4 layer3 false

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample7NWord0 : {v : ℕ // v=Nat.mul (point7 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer7 : FactorCyclo.Layer chart 7 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=1) (by decide) (by decide) (by decide)
    layer4 layer3 false (by simp) Sample7NWord0.val (Sample7NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer6 : FactorCyclo.Layer chart 6 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=1) (by decide) (by decide) (by decide)
    layer3 layer3 true (fun _=>rfl) Sample6NWord0.val (Sample6NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord0 : {v : ℕ // v=Nat.mul (point5 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def layer5 : FactorCyclo.Layer chart 5 :=
  FactorCyclo.fromUnitSample (q:=27) (d:=1) (by decide) (by decide) (by decide)
    layer3 layer2 false (by simp) Sample5NWord0.val (Sample5NWord0.property.trans (Nat.mul_one _))

end PrimePowerAP.Q27FactorD1

namespace PrimePowerAP.Q27FactorD9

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

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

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

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 6 := (FastConvolution.join Initial0 Initial3 (by rfl))
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q27Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=27) (d:=9) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q27FactorD9

namespace PrimePowerAP.Q27FactorD9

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

end PrimePowerAP.Q27FactorD9
