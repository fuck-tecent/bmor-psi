import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcA
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcB
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcD
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcE
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcF

namespace PrimePowerAP.CertificateNumbers

abbrev xf9a7c57482ad : Nat := 0x7e3ffffff8f75d1f8ffffffe3dc087e3ffffff8f8469f8ffffffe3dfb07e3ffffff8f92fdf8ffffffe3e3577e3ffffff8fa195f8ffffffe3e6fd7e3ffffff8fb039f8ffffffe3eaa27e3ffffff8fbed9f8ffffffe3ee4c7e3ffffff8fcd71f8ffffffe3f1f47e3ffffff8fdc09f8ffffffe3f59b7e3ffffff8fea9df8ffffffe3f9417e3ffffff8ff93df8ffffffe3fce77e3ffffff9007ddf8ffffffe4008f7e3ffffff901679f8ffffffe404387e3ffffff902515f8ffffffe407df7e3ffffff9033a9f8ffffffe40b867e3ffffff904241f8ffffffe40f2c7e3ffffff9050e5f8ffffffe412d27e3ffffff905f81f8ffffffe4167b7e3ffffff906e1df8ffffffe41a237e3ffffff907cb5f8ffffffe41dca7e3ffffff908b45f8ffffffe421707e3ffffff9099d5f8ffffffe425157e3ffffff90a861f8ffffffe428ba7e3ffffff90b6fdf8ffffffe42c5d7e3ffffff90c595f8ffffffe430047e3ffffff90d429f8ffffffe433ab7e3ffffff90e2b9f8ffffffe437507e3ffffff90f145f8ffffffe43af57e3ffffff90ffd9f8ffffffe43e987e3ffffff910e75f8ffffffe4423d7e3ffffff911d09f8ffffffe445e47e3ffffff912b9df8ffffffe4498a7e3ffffff913a2df8ffffffe44d2f

end PrimePowerAP.CertificateNumbers

namespace PrimePowerAP.Q27FactorD18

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
noncomputable def Sample3N0 : FastConvolution.Table point3 0 4 :=
  FastConvolution.push (f:=point3) 0 Sample3NWord0
    (FastConvolution.push (f:=point3) 1 Sample3NWord1
    (FastConvolution.push (f:=point3) 2 Sample3NWord2
    (FastConvolution.push (f:=point3) 3 Sample3NWord3
    (FastConvolution.empty point3 4))))

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable3 : FastConvolution.Table point3 0 11 := (FastConvolution.join Sample3N0 (FastConvolution.join Sample3N4 Sample3N8 (by rfl)) (by rfl))
noncomputable abbrev samples3 := ClassProduct.read sampleTable3.vals
noncomputable abbrev output3 (r : ℕ) := FactorCyclo.output (q:=27) (d:=18) (by decide) (by decide) 3 r samples3

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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
noncomputable def Output3N0 : FastConvolution.Table output3 0 4 :=
  FastConvolution.push (f:=output3) 0 Output3NWord0
    (FastConvolution.push (f:=output3) 1 Output3NWord1
    (FastConvolution.push (f:=output3) 2 Output3NWord2
    (FastConvolution.push (f:=output3) 3 Output3NWord3
    (FastConvolution.empty output3 4))))

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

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
noncomputable def Output3N4 : FastConvolution.Table output3 4 2 :=
  FastConvolution.push (f:=output3) 4 Output3NWord4
    (FastConvolution.push (f:=output3) 5 Output3NWord5
    (FastConvolution.empty output3 6))

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable3 : FastConvolution.Table output3 0 6 := (FastConvolution.join Output3N0 Output3N4 (by rfl))
noncomputable def layer3 : FactorCyclo.Layer chart 3 :=
  FactorCyclo.fromSamples (q:=27) (d:=18) (by decide) (by decide) layer2 layer1 false (by simp) samples3
    (fun t ht=>by
      have hi : t < 11 := ht
      simpa only [Nat.zero_add] using sampleTable3.valid t hi)
    (fun r=>ClassProduct.read outputTable3.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using outputTable3.valid r.val hi)

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic FactorCyclo ComponentCyclo

private theorem divisorCases3 : ∀ d ∈ (18:ℕ).divisors, d=1 ∨ d=2 ∨ d=3 ∨ d=6 ∨ d=9 ∨ d=18 := by decide +kernel
noncomputable def layers3 (d : ℕ) (hd : d ∣ Cyclic.size 27) :
    FactorCyclo.Layer (ComponentCyclo.table 27 d (by decide) hd) 3 := by
  by_cases e1 : d=1
  · subst d
    exact Q27FactorD1.layer3
  by_cases e2 : d=2
  · subst d
    exact Q27FactorD2.layer3
  by_cases e3 : d=3
  · subst d
    exact Q27FactorD3.layer3
  by_cases e6 : d=6
  · subst d
    exact Q27FactorD6.layer3
  by_cases e9 : d=9
  · subst d
    exact Q27FactorD9.layer3
  by_cases e18 : d=18
  · subst d
    exact Q27FactorD18.layer3
  have h := divisorCases3 d (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
  exact False.elim (by omega)
noncomputable abbrev coordinates3 := FactorCyclo.combinedData (by decide : HistBank.Good 27) layers3
noncomputable def exact3 : ClassProduct.Rows 27 3 :=
  TraceIdentities.rows (by decide) coordinates3 (FactorCyclo.asValid (by decide) layers3)
noncomputable abbrev recovered3 := (exact3).data

noncomputable def c3 : ClassProduct.Rows 27 3 := exact3

end PrimePowerAP.Q27Family

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point6 := FactorCyclo.point (q:=27) (d:=18) (by decide) (by decide) layer3 layer3 true

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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
noncomputable def Sample6N0 : FastConvolution.Table point6 0 11 :=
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
    (FastConvolution.empty point6 11)))))))))))

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable6 : FastConvolution.Table point6 0 11 := Sample6N0
noncomputable abbrev samples6 := ClassProduct.read sampleTable6.vals
noncomputable abbrev output6 (r : ℕ) := FactorCyclo.output (q:=27) (d:=18) (by decide) (by decide) 6 r samples6

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable6 : FastConvolution.Table output6 0 6 := Output6N0
noncomputable def layer6 : FactorCyclo.Layer chart 6 :=
  FactorCyclo.fromSamples (q:=27) (d:=18) (by decide) (by decide) layer3 layer3 true (fun _=>rfl) samples6
    (fun t ht=>by
      have hi : t < 11 := ht
      simpa only [Nat.zero_add] using sampleTable6.valid t hi)
    (fun r=>ClassProduct.read outputTable6.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using outputTable6.valid r.val hi)

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic FactorCyclo ComponentCyclo

private theorem divisorCases6 : ∀ d ∈ (18:ℕ).divisors, d=1 ∨ d=2 ∨ d=3 ∨ d=6 ∨ d=9 ∨ d=18 := by decide +kernel
noncomputable def layers6 (d : ℕ) (hd : d ∣ Cyclic.size 27) :
    FactorCyclo.Layer (ComponentCyclo.table 27 d (by decide) hd) 6 := by
  by_cases e1 : d=1
  · subst d
    exact Q27FactorD1.layer6
  by_cases e2 : d=2
  · subst d
    exact Q27FactorD2.layer6
  by_cases e3 : d=3
  · subst d
    exact Q27FactorD3.layer6
  by_cases e6 : d=6
  · subst d
    exact Q27FactorD6.layer6
  by_cases e9 : d=9
  · subst d
    exact Q27FactorD9.layer6
  by_cases e18 : d=18
  · subst d
    exact Q27FactorD18.layer6
  have h := divisorCases6 d (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
  exact False.elim (by omega)
noncomputable abbrev coordinates6 := FactorCyclo.combinedData (by decide : HistBank.Good 27) layers6
noncomputable def exact6 : ClassProduct.Rows 27 6 :=
  TraceIdentities.rows (by decide) coordinates6 (FactorCyclo.asValid (by decide) layers6)
noncomputable abbrev recovered6 := (exact6).data

noncomputable def c6 : ClassProduct.Rows 27 6 := exact6

end PrimePowerAP.Q27Family

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point5 := FactorCyclo.point (q:=27) (d:=18) (by decide) (by decide) layer3 layer2 false

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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
noncomputable def Sample5NWord3 : {v : ℕ // v=Nat.mul (point5 3) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord4 : {v : ℕ // v=Nat.mul (point5 4) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord5 : {v : ℕ // v=Nat.mul (point5 5) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord6 : {v : ℕ // v=Nat.mul (point5 6) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5N0 : FastConvolution.Table point5 0 7 :=
  FastConvolution.push (f:=point5) 0 Sample5NWord0
    (FastConvolution.push (f:=point5) 1 Sample5NWord1
    (FastConvolution.push (f:=point5) 2 Sample5NWord2
    (FastConvolution.push (f:=point5) 3 Sample5NWord3
    (FastConvolution.push (f:=point5) 4 Sample5NWord4
    (FastConvolution.push (f:=point5) 5 Sample5NWord5
    (FastConvolution.push (f:=point5) 6 Sample5NWord6
    (FastConvolution.empty point5 7)))))))

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord7 : {v : ℕ // v=Nat.mul (point5 7) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord8 : {v : ℕ // v=Nat.mul (point5 8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord9 : {v : ℕ // v=Nat.mul (point5 9) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5NWord10 : {v : ℕ // v=Nat.mul (point5 10) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Sample5N7 : FastConvolution.Table point5 7 4 :=
  FastConvolution.push (f:=point5) 7 Sample5NWord7
    (FastConvolution.push (f:=point5) 8 Sample5NWord8
    (FastConvolution.push (f:=point5) 9 Sample5NWord9
    (FastConvolution.push (f:=point5) 10 Sample5NWord10
    (FastConvolution.empty point5 11))))

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def sampleTable5 : FastConvolution.Table point5 0 11 := (FastConvolution.join Sample5N0 Sample5N7 (by rfl))
noncomputable abbrev samples5 := ClassProduct.read sampleTable5.vals
noncomputable abbrev output5 (r : ℕ) := FactorCyclo.output (q:=27) (d:=18) (by decide) (by decide) 5 r samples5

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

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

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27FactorD18

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def outputTable5 : FastConvolution.Table output5 0 6 := Output5N0
noncomputable def layer5 : FactorCyclo.Layer chart 5 :=
  FactorCyclo.fromSamples (q:=27) (d:=18) (by decide) (by decide) layer3 layer2 false (by simp) samples5
    (fun t ht=>by
      have hi : t < 11 := ht
      simpa only [Nat.zero_add] using sampleTable5.valid t hi)
    (fun r=>ClassProduct.read outputTable5.vals r.val)
    (fun r=>by
      have hi : r.val < 6 := r.isLt
      simpa only [Nat.zero_add] using outputTable5.valid r.val hi)

end PrimePowerAP.Q27FactorD18

namespace PrimePowerAP.Q27Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic FactorCyclo ComponentCyclo

private theorem divisorCases5 : ∀ d ∈ (18:ℕ).divisors, d=1 ∨ d=2 ∨ d=3 ∨ d=6 ∨ d=9 ∨ d=18 := by decide +kernel
noncomputable def layers5 (d : ℕ) (hd : d ∣ Cyclic.size 27) :
    FactorCyclo.Layer (ComponentCyclo.table 27 d (by decide) hd) 5 := by
  by_cases e1 : d=1
  · subst d
    exact Q27FactorD1.layer5
  by_cases e2 : d=2
  · subst d
    exact Q27FactorD2.layer5
  by_cases e3 : d=3
  · subst d
    exact Q27FactorD3.layer5
  by_cases e6 : d=6
  · subst d
    exact Q27FactorD6.layer5
  by_cases e9 : d=9
  · subst d
    exact Q27FactorD9.layer5
  by_cases e18 : d=18
  · subst d
    exact Q27FactorD18.layer5
  have h := divisorCases5 d (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
  exact False.elim (by omega)
noncomputable abbrev coordinates5 := FactorCyclo.combinedData (by decide : HistBank.Good 27) layers5
noncomputable def exact5 : ClassProduct.Rows 27 5 :=
  TraceIdentities.rows (by decide) coordinates5 (FactorCyclo.asValid (by decide) layers5)
noncomputable abbrev recovered5 := (exact5).data

noncomputable def c5 : ClassProduct.Rows 27 5 := exact5

end PrimePowerAP.Q27Family

namespace PrimePowerAP.Q27FactorD18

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
noncomputable def Sample4N0 : FastConvolution.Table point4 0 5 :=
  FastConvolution.push (f:=point4) 0 Sample4NWord0
    (FastConvolution.push (f:=point4) 1 Sample4NWord1
    (FastConvolution.push (f:=point4) 2 Sample4NWord2
    (FastConvolution.push (f:=point4) 3 Sample4NWord3
    (FastConvolution.push (f:=point4) 4 Sample4NWord4
    (FastConvolution.empty point4 5)))))

end PrimePowerAP.Q27FactorD18
