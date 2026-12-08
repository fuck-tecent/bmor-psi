import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SeventhCheck
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData

namespace PrimePowerAP.Seventh
open Finset AtomTuples BinTransfer

private theorem prefix_weight (j k d : ℕ) :
    (∑ i ∈ range (j+1), (i+d)*count 9 B b k 1 i) =
      (spec j k 0 1).2 + d*(spec j k 0 1).1 := by
  let weight : (ℕ × ℕ) →+ ℕ := {
    toFun := fun x => x.2+d*x.1
    map_zero' := by simp
    map_add' := by
      intro x y
      change x.2+y.2 + d*(x.1+y.1) = x.2+d*x.1+(y.2+d*y.1)
      ring }
  change _ = weight (spec j k 0 1)
  rw [spec, map_sum]
  simp_rw [count_tuples, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_ite, Nat.mul_one, Nat.mul_zero, zero_add, one_mul, show Nat.mod 1 9 = 1 by decide]
  by_cases hc : Nat.mod (product t) 9 = 1
  · by_cases hx : index b t ≤ j <;> simp [hc, hx, sum_ite_eq, Nat.lt_succ_iff, weight]
  · simp [hc, weight]

theorem first_cell_row {j : ℕ} (jl : j₀ ≤ j) (jh : j ≤ j₀+4) :
    (ShortInt.row 524288 9 B 7 1 j).lo = 302523456907 ∧
    (ShortInt.row 524288 9 B 7 1 j).hi = 302523604054 := by
  have jb : 7 ≤ j₀ := by decide
  have lm := first_cell_moment (j:=j-7) (by omega) (by omega)
  have um := first_cell_moment (j:=j) (by omega) jh
  have low := prefix_weight (j-7) 7 0
  have high := prefix_weight j 7 7
  rw [lm] at low
  rw [um] at high
  have filter_eq : (range (j+1)).filter (fun i => i+7 ≤ j) = range (j-7+1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  unfold ShortInt.row
  rw [filter_eq]
  change ((∑ i ∈ range (j-7+1), i*count 9 B b 7 1 i : ℕ) : ℤ) = 302523456907 ∧
    ((∑ i ∈ range (j+1), (i+7)*count 9 B b 7 1 i : ℕ) : ℤ) = 302523604054
  have l : (∑ i ∈ range (j-7+1), i*count 9 B b 7 1 i) = 302523456907 := by simpa using low
  have u : (∑ i ∈ range (j+1), (i+7)*count 9 B b 7 1 i) = 302523604054 := high
  rw [l,u] <;> norm_num

end PrimePowerAP.Seventh

namespace PrimePowerAP.Q27Hist
open SharedBand

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10240x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb20480k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb20480k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10240x6 : HistBank.Block 27 6 10240 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20480k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20480+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10240 i) vb10240x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10304x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb20608k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb20608k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10304x6 : HistBank.Block 27 6 10304 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20608k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20608+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10304 i) vb10304x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10368x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb20736k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb20736k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10368x6 : HistBank.Block 27 6 10368 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20736k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20736+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10368 i) vb10368x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10432x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb20864k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb20864k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10432x6 : HistBank.Block 27 6 10432 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20864k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20864+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10432 i) vb10432x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10496x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb20992k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb20992k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10496x6 : HistBank.Block 27 6 10496 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20992k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20992+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10496 i) vb10496x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10560x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb21120k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb21120k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10560x6 : HistBank.Block 27 6 10560 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21120k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21120+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10560 i) vb10560x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10624x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb21248k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb21248k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10624x6 : HistBank.Block 27 6 10624 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21248k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21248+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10624 i) vb10624x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10688x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb21376k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb21376k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10688x6 : HistBank.Block 27 6 10688 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21376k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21376+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10688 i) vb10688x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10752x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb21504k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb21504k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10752x6 : HistBank.Block 27 6 10752 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21504k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21504+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10752 i) vb10752x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10816x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb21632k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb21632k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10816x6 : HistBank.Block 27 6 10816 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21632k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21632+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10816 i) vb10816x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10880x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb21760k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb21760k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10880x6 : HistBank.Block 27 6 10880 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21760k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21760+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10880 i) vb10880x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10944x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb21888k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb21888k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10944x6 : HistBank.Block 27 6 10944 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb21888k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21888+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10944 i) vb10944x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11008x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb22016k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb22016k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11008x6 : HistBank.Block 27 6 11008 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22016k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22016+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11008 i) vb11008x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11072x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb22144k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb22144k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11072x6 : HistBank.Block 27 6 11072 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22144k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22144+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11072 i) vb11072x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11136x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb22272k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb22272k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11136x6 : HistBank.Block 27 6 11136 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22272k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22272+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11136 i) vb11136x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11200x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb22400k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb22400k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11200x6 : HistBank.Block 27 6 11200 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22400k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22400+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11200 i) vb11200x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11264x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb22528k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb22528k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11264x6 : HistBank.Block 27 6 11264 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22528k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22528+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11264 i) vb11264x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11328x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb22656k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb22656k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11328x6 : HistBank.Block 27 6 11328 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22656k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22656+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11328 i) vb11328x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11392x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb22784k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb22784k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11392x6 : HistBank.Block 27 6 11392 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22784k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22784+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11392 i) vb11392x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11456x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb22912k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb22912k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11456x6 : HistBank.Block 27 6 11456 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb22912k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 22912+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11456 i) vb11456x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11520x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb23040k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb23040k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11520x6 : HistBank.Block 27 6 11520 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23040k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23040+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11520 i) vb11520x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11584x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb23168k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb23168k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11584x6 : HistBank.Block 27 6 11584 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23168k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23168+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11584 i) vb11584x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11648x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb23296k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb23296k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11648x6 : HistBank.Block 27 6 11648 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23296k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23296+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11648 i) vb11648x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11712x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb23424k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb23424k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11712x6 : HistBank.Block 27 6 11712 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23424k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23424+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11712 i) vb11712x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11776x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb23552k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb23552k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11776x6 : HistBank.Block 27 6 11776 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23552k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23552+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11776 i) vb11776x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11840x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb23680k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb23680k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11840x6 : HistBank.Block 27 6 11840 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23680k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23680+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11840 i) vb11840x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11904x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb23808k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb23808k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11904x6 : HistBank.Block 27 6 11904 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23808k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23808+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11904 i) vb11904x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11968x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb23936k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb23936k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11968x6 : HistBank.Block 27 6 11968 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb23936k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 23936+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 11968 i) vb11968x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12032x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb24064k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb24064k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12032x6 : HistBank.Block 27 6 12032 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24064k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24064+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12032 i) vb12032x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12096x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb24192k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb24192k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12096x6 : HistBank.Block 27 6 12096 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24192k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24192+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12096 i) vb12096x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12160x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb24320k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb24320k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12160x6 : HistBank.Block 27 6 12160 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24320k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24320+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12160 i) vb12160x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12224x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb24448k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb24448k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12224x6 : HistBank.Block 27 6 12224 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24448k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24448+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12224 i) vb12224x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12288x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb24576k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12288x6 : HistBank.Block 27 6 12288 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24576k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24576+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12288 i) vb12288x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12352x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb24704k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12352x6 : HistBank.Block 27 6 12352 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24704k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24704+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12352 i) vb12352x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12416x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb24832k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12416x6 : HistBank.Block 27 6 12416 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24832k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24832+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12416 i) vb12416x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12480x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb24960k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12480x6 : HistBank.Block 27 6 12480 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb24960k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 24960+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12480 i) vb12480x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12544x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb25088k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12544x6 : HistBank.Block 27 6 12544 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25088k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25088+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12544 i) vb12544x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12608x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb25216k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12608x6 : HistBank.Block 27 6 12608 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25216k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25216+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12608 i) vb12608x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12672x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb25344k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12672x6 : HistBank.Block 27 6 12672 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25344k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25344+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12672 i) vb12672x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12736x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb25472k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12736x6 : HistBank.Block 27 6 12736 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25472k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25472+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12736 i) vb12736x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12800x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb25600k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12800x6 : HistBank.Block 27 6 12800 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25600k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25600+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12800 i) vb12800x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12864x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb25728k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12864x6 : HistBank.Block 27 6 12864 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25728k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25728+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12864 i) vb12864x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12928x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb25856k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12928x6 : HistBank.Block 27 6 12928 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25856k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25856+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12928 i) vb12928x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12992x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb25984k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12992x6 : HistBank.Block 27 6 12992 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb25984k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 25984+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 12992 i) vb12992x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13056x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb26112k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13056x6 : HistBank.Block 27 6 13056 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26112k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26112+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13056 i) vb13056x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13120x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb26240k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13120x6 : HistBank.Block 27 6 13120 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26240k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26240+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13120 i) vb13120x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13184x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb26368k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13184x6 : HistBank.Block 27 6 13184 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26368k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26368+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13184 i) vb13184x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13248x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb26496k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13248x6 : HistBank.Block 27 6 13248 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26496k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26496+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13248 i) vb13248x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13312x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb26624k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13312x6 : HistBank.Block 27 6 13312 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26624k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26624+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13312 i) vb13312x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13376x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb26752k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13376x6 : HistBank.Block 27 6 13376 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26752k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26752+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13376 i) vb13376x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13440x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb26880k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13440x6 : HistBank.Block 27 6 13440 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb26880k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 26880+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13440 i) vb13440x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13504x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb27008k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13504x6 : HistBank.Block 27 6 13504 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27008k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27008+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13504 i) vb13504x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13568x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb27136k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13568x6 : HistBank.Block 27 6 13568 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27136k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27136+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13568 i) vb13568x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13632x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb27264k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13632x6 : HistBank.Block 27 6 13632 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27264k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27264+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13632 i) vb13632x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13696x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb27392k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13696x6 : HistBank.Block 27 6 13696 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27392k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27392+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13696 i) vb13696x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13760x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb27520k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13760x6 : HistBank.Block 27 6 13760 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27520k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27520+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13760 i) vb13760x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13824x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb27648k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13824x6 : HistBank.Block 27 6 13824 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27648k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27648+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13824 i) vb13824x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13888x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb27776k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13888x6 : HistBank.Block 27 6 13888 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27776k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27776+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13888 i) vb13888x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13952x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb27904k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13952x6 : HistBank.Block 27 6 13952 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb27904k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 27904+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 13952 i) vb13952x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14016x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb28032k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14016x6 : HistBank.Block 27 6 14016 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28032k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28032+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14016 i) vb14016x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14080x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb28160k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14080x6 : HistBank.Block 27 6 14080 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28160k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28160+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14080 i) vb14080x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14144x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb28288k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14144x6 : HistBank.Block 27 6 14144 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28288k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28288+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14144 i) vb14144x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14208x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb28416k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14208x6 : HistBank.Block 27 6 14208 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28416k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28416+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14208 i) vb14208x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14272x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb28544k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14272x6 : HistBank.Block 27 6 14272 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28544k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28544+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14272 i) vb14272x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14336x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb28672k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14336x6 : HistBank.Block 27 6 14336 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28672k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28672+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14336 i) vb14336x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14400x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb28800k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14400x6 : HistBank.Block 27 6 14400 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28800k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28800+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14400 i) vb14400x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14464x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb28928k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14464x6 : HistBank.Block 27 6 14464 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb28928k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 28928+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14464 i) vb14464x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14528x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb29056k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14528x6 : HistBank.Block 27 6 14528 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29056k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29056+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14528 i) vb14528x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14592x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb29184k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14592x6 : HistBank.Block 27 6 14592 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29184k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29184+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14592 i) vb14592x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14656x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb29312k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14656x6 : HistBank.Block 27 6 14656 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29312k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29312+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14656 i) vb14656x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14720x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb29440k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14720x6 : HistBank.Block 27 6 14720 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29440k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29440+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14720 i) vb14720x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14784x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb29568k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14784x6 : HistBank.Block 27 6 14784 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29568k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29568+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14784 i) vb14784x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14848x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb29696k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14848x6 : HistBank.Block 27 6 14848 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29696k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29696+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14848 i) vb14848x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14912x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb29824k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14912x6 : HistBank.Block 27 6 14912 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29824k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29824+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14912 i) vb14912x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14976x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb29952k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14976x6 : HistBank.Block 27 6 14976 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb29952k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 29952+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 14976 i) vb14976x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15040x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb30080k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15040x6 : HistBank.Block 27 6 15040 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30080k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30080+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15040 i) vb15040x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15104x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb30208k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15104x6 : HistBank.Block 27 6 15104 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30208k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30208+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15104 i) vb15104x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15168x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb30336k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15168x6 : HistBank.Block 27 6 15168 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30336k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30336+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15168 i) vb15168x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15232x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb30464k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15232x6 : HistBank.Block 27 6 15232 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30464k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30464+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15232 i) vb15232x6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15296x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb30592k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15296x6 : HistBank.Block 27 6 15296 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30592k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30592+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15296 i) vb15296x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15360x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb30720k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15360x6 : HistBank.Block 27 6 15360 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30720k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30720+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15360 i) vb15360x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15424x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb30848k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15424x6 : HistBank.Block 27 6 15424 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30848k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30848+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15424 i) vb15424x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15488x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb30976k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15488x6 : HistBank.Block 27 6 15488 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb30976k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 30976+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15488 i) vb15488x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15552x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb31104k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15552x6 : HistBank.Block 27 6 15552 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31104k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31104+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15552 i) vb15552x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15616x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb31232k7)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15616x6 : HistBank.Block 27 6 15616 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31232k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31232+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15616 i) vb15616x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15680x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb31360k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15680x5 : HistBank.Block 27 5 15680 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31360k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31360+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15680 i) vb15680x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15712x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb31424k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15712x5 : HistBank.Block 27 5 15712 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31424k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31424+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15712 i) vb15712x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15744x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb31488k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15744x5 : HistBank.Block 27 5 15744 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31488k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31488+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15744 i) vb15744x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15776x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb31552k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15776x5 : HistBank.Block 27 5 15776 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31552k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31552+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15776 i) vb15776x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15808x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb31616k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15808x5 : HistBank.Block 27 5 15808 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31616k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31616+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15808 i) vb15808x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15840x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb31680k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15840x5 : HistBank.Block 27 5 15840 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31680k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31680+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15840 i) vb15840x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15872x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb31744k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15872x5 : HistBank.Block 27 5 15872 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31744k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31744+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15872 i) vb15872x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15904x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb31808k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15904x5 : HistBank.Block 27 5 15904 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31808k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31808+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15904 i) vb15904x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15936x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb31872k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15936x5 : HistBank.Block 27 5 15936 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31872k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31872+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15936 i) vb15936x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15968x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb31936k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15968x5 : HistBank.Block 27 5 15968 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb31936k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 31936+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 15968 i) vb15968x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16000x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32000k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16000x5 : HistBank.Block 27 5 16000 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32000k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32000+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16000 i) vb16000x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16032x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32064k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16032x5 : HistBank.Block 27 5 16032 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32064k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32064+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16032 i) vb16032x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16064x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32128k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16064x5 : HistBank.Block 27 5 16064 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32128k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32128+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16064 i) vb16064x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16096x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32192k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16096x5 : HistBank.Block 27 5 16096 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32192k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32192+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16096 i) vb16096x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16128x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32256k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16128x5 : HistBank.Block 27 5 16128 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32256k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32256+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16128 i) vb16128x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16160x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32320k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16160x5 : HistBank.Block 27 5 16160 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32320k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32320+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16160 i) vb16160x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16192x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32384k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16192x5 : HistBank.Block 27 5 16192 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32384k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32384+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16192 i) vb16192x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16224x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32448k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16224x5 : HistBank.Block 27 5 16224 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32448k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32448+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16224 i) vb16224x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16256x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32512k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16256x5 : HistBank.Block 27 5 16256 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32512k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32512+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16256 i) vb16256x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16288x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32576k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16288x5 : HistBank.Block 27 5 16288 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32576k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32576+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16288 i) vb16288x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16320x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32640k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16320x5 : HistBank.Block 27 5 16320 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32640k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32640+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16320 i) vb16320x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16352x5 : Cache (FastRows.permute 27 5 (projected 27 CommonBands.hb32704k6)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16352x5 : HistBank.Block 27 5 16352 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32704k6 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32704+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16352 i) vb16352x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16384x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb32768k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16384x4 : HistBank.Block 27 4 16384 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32768k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32768+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16384 i) vb16384x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16400x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb32800k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16400x4 : HistBank.Block 27 4 16400 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32800k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32800+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16400 i) vb16400x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16416x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb32832k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16416x4 : HistBank.Block 27 4 16416 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32832k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32832+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16416 i) vb16416x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16432x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb32864k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16432x4 : HistBank.Block 27 4 16432 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32864k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32864+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16432 i) vb16432x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16448x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb32896k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16448x4 : HistBank.Block 27 4 16448 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32896k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32896+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16448 i) vb16448x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16464x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb32928k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16464x4 : HistBank.Block 27 4 16464 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32928k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32928+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16464 i) vb16464x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16480x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb32960k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16480x4 : HistBank.Block 27 4 16480 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32960k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32960+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16480 i) vb16480x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16496x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb32992k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16496x4 : HistBank.Block 27 4 16496 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb32992k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 32992+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16496 i) vb16496x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16512x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33024k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16512x4 : HistBank.Block 27 4 16512 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33024k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33024+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16512 i) vb16512x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16528x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33056k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16528x4 : HistBank.Block 27 4 16528 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33056k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33056+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16528 i) vb16528x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16544x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33088k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16544x4 : HistBank.Block 27 4 16544 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33088k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33088+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16544 i) vb16544x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16560x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33120k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16560x4 : HistBank.Block 27 4 16560 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33120k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33120+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16560 i) vb16560x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16576x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33152k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16576x4 : HistBank.Block 27 4 16576 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33152k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33152+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16576 i) vb16576x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16592x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33184k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16592x4 : HistBank.Block 27 4 16592 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33184k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33184+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16592 i) vb16592x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16608x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33216k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16608x4 : HistBank.Block 27 4 16608 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33216k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33216+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16608 i) vb16608x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16624x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33248k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16624x4 : HistBank.Block 27 4 16624 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33248k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33248+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16624 i) vb16624x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16640x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33280k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16640x4 : HistBank.Block 27 4 16640 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33280k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33280+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16640 i) vb16640x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16656x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33312k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16656x4 : HistBank.Block 27 4 16656 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33312k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33312+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16656 i) vb16656x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16672x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33344k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16672x4 : HistBank.Block 27 4 16672 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33344k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33344+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16672 i) vb16672x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16688x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33376k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16688x4 : HistBank.Block 27 4 16688 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33376k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33376+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16688 i) vb16688x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16704x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33408k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16704x4 : HistBank.Block 27 4 16704 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33408k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33408+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16704 i) vb16704x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16720x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33440k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16720x4 : HistBank.Block 27 4 16720 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33440k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33440+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16720 i) vb16720x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16736x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33472k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16736x4 : HistBank.Block 27 4 16736 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33472k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33472+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16736 i) vb16736x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16752x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33504k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16752x4 : HistBank.Block 27 4 16752 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33504k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33504+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16752 i) vb16752x4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16768x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33536k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16768x4 : HistBank.Block 27 4 16768 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33536k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33536+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16768 i) vb16768x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16784x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33568k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16784x4 : HistBank.Block 27 4 16784 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33568k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33568+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16784 i) vb16784x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16800x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33600k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16800x4 : HistBank.Block 27 4 16800 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33600k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33600+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16800 i) vb16800x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16816x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33632k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16816x4 : HistBank.Block 27 4 16816 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33632k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33632+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16816 i) vb16816x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16832x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33664k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16832x4 : HistBank.Block 27 4 16832 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33664k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33664+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16832 i) vb16832x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16848x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33696k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16848x4 : HistBank.Block 27 4 16848 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33696k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33696+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16848 i) vb16848x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16864x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33728k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16864x4 : HistBank.Block 27 4 16864 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33728k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33728+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16864 i) vb16864x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16880x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33760k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16880x4 : HistBank.Block 27 4 16880 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33760k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33760+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16880 i) vb16880x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16896x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33792k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16896x4 : HistBank.Block 27 4 16896 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33792k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33792+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16896 i) vb16896x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16912x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33824k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16912x4 : HistBank.Block 27 4 16912 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33824k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33824+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16912 i) vb16912x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16928x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33856k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16928x4 : HistBank.Block 27 4 16928 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33856k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33856+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16928 i) vb16928x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16944x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33888k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16944x4 : HistBank.Block 27 4 16944 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33888k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33888+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16944 i) vb16944x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16960x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33920k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16960x4 : HistBank.Block 27 4 16960 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33920k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33920+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16960 i) vb16960x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16976x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33952k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16976x4 : HistBank.Block 27 4 16976 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33952k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33952+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16976 i) vb16976x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16992x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb33984k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16992x4 : HistBank.Block 27 4 16992 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb33984k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 33984+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 16992 i) vb16992x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17008x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb34016k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17008x4 : HistBank.Block 27 4 17008 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34016k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34016+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17008 i) vb17008x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17024x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb34048k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17024x4 : HistBank.Block 27 4 17024 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34048k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34048+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17024 i) vb17024x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17040x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb34080k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17040x4 : HistBank.Block 27 4 17040 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34080k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34080+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17040 i) vb17040x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17056x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb34112k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17056x4 : HistBank.Block 27 4 17056 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34112k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34112+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17056 i) vb17056x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17072x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb34144k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17072x4 : HistBank.Block 27 4 17072 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34144k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34144+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17072 i) vb17072x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17088x4 : Cache (FastRows.permute 27 4 (projected 27 CommonBands.hb34176k5)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17088x4 : HistBank.Block 27 4 17088 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34176k5 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34176+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17088 i) vb17088x4 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17104x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34208k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17104x3 : HistBank.Block 27 3 17104 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34208k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34208+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17104 i) vb17104x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17112x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34224k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17112x3 : HistBank.Block 27 3 17112 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34224k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34224+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17112 i) vb17112x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17120x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34240k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17120x3 : HistBank.Block 27 3 17120 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34240k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34240+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17120 i) vb17120x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17128x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34256k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17128x3 : HistBank.Block 27 3 17128 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34256k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34256+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17128 i) vb17128x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17136x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34272k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17136x3 : HistBank.Block 27 3 17136 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34272k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34272+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17136 i) vb17136x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17144x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34288k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17144x3 : HistBank.Block 27 3 17144 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34288k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34288+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17144 i) vb17144x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17152x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34304k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17152x3 : HistBank.Block 27 3 17152 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34304k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34304+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17152 i) vb17152x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17160x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34320k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17160x3 : HistBank.Block 27 3 17160 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34320k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34320+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17160 i) vb17160x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17168x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34336k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17168x3 : HistBank.Block 27 3 17168 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34336k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34336+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17168 i) vb17168x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17176x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34352k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17176x3 : HistBank.Block 27 3 17176 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34352k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34352+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17176 i) vb17176x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17184x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34368k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17184x3 : HistBank.Block 27 3 17184 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34368k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34368+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17184 i) vb17184x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17192x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34384k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17192x3 : HistBank.Block 27 3 17192 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34384k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34384+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17192 i) vb17192x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17200x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34400k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17200x3 : HistBank.Block 27 3 17200 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34400k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34400+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17200 i) vb17200x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17208x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34416k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17208x3 : HistBank.Block 27 3 17208 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34416k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34416+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17208 i) vb17208x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17216x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34432k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17216x3 : HistBank.Block 27 3 17216 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34432k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34432+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17216 i) vb17216x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17224x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34448k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17224x3 : HistBank.Block 27 3 17224 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34448k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34448+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17224 i) vb17224x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17232x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34464k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17232x3 : HistBank.Block 27 3 17232 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34464k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34464+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17232 i) vb17232x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17240x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34480k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17240x3 : HistBank.Block 27 3 17240 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34480k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34480+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17240 i) vb17240x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17248x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34496k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17248x3 : HistBank.Block 27 3 17248 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34496k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34496+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17248 i) vb17248x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17256x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34512k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17256x3 : HistBank.Block 27 3 17256 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34512k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34512+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17256 i) vb17256x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17264x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34528k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17264x3 : HistBank.Block 27 3 17264 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34528k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34528+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17264 i) vb17264x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17272x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34544k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17272x3 : HistBank.Block 27 3 17272 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34544k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34544+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17272 i) vb17272x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17280x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34560k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17280x3 : HistBank.Block 27 3 17280 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34560k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34560+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17280 i) vb17280x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17288x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34576k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17288x3 : HistBank.Block 27 3 17288 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34576k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34576+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17288 i) vb17288x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17296x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34592k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17296x3 : HistBank.Block 27 3 17296 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34592k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34592+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17296 i) vb17296x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17304x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34608k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17304x3 : HistBank.Block 27 3 17304 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34608k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34608+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17304 i) vb17304x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17312x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34624k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17312x3 : HistBank.Block 27 3 17312 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34624k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34624+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17312 i) vb17312x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17320x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34640k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17320x3 : HistBank.Block 27 3 17320 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34640k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34640+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17320 i) vb17320x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17328x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34656k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17328x3 : HistBank.Block 27 3 17328 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34656k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34656+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17328 i) vb17328x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17336x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34672k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17336x3 : HistBank.Block 27 3 17336 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34672k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34672+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17336 i) vb17336x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17344x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34688k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17344x3 : HistBank.Block 27 3 17344 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34688k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34688+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17344 i) vb17344x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17352x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34704k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17352x3 : HistBank.Block 27 3 17352 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34704k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34704+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17352 i) vb17352x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17360x3 : Cache (FastRows.permute 27 3 (projected 27 CommonBands.hb34720k4)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17360x3 : HistBank.Block 27 3 17360 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34720k4 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34720+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17360 i) vb17360x3 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17368x1 : Cache (FastRows.permute 27 1 (projected 27 CommonBands.hb34736k2)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17368x1 : HistBank.Block 27 1 17368 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb34736k2 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 34736+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 17368 i) vb17368x1 (by decide +kernel)

end PrimePowerAP.Q27Hist
