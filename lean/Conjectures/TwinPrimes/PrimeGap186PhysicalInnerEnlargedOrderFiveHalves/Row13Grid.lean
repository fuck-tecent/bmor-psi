import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row13
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 36813⟩,
    ⟨1, 0, 29345, 36813⟩,
    ⟨2, 0, 23757, 36813⟩,
    ⟨3, 0, 53588, 36327⟩,
    ⟨0, 2, 0, 36813⟩,
    ⟨1, 2, 29345, 36813⟩,
    ⟨2, 2, 23757, 36813⟩,
    ⟨3, 2, 53588, 36327⟩,
    ⟨0, 4, 0, 36813⟩,
    ⟨1, 4, 29345, 36813⟩,
    ⟨2, 4, 23757, 36813⟩,
    ⟨3, 4, 53588, 36327⟩,
    ⟨0, 6, 0, 36813⟩,
    ⟨1, 6, 29345, 36813⟩,
    ⟨2, 6, 23757, 36813⟩,
    ⟨3, 6, 53588, 36327⟩,
    ⟨0, 8, 0, 36813⟩,
    ⟨1, 8, 29345, 36813⟩,
    ⟨2, 8, 23757, 36813⟩,
    ⟨3, 8, 53588, 36327⟩,
    ⟨0, 10, 0, 36813⟩,
    ⟨1, 10, 29345, 36813⟩,
    ⟨2, 10, 23757, 36813⟩,
    ⟨3, 10, 53588, 36327⟩,
    ⟨0, 12, 0, 36813⟩,
    ⟨1, 12, 29345, 36813⟩,
    ⟨2, 12, 23757, 36813⟩,
    ⟨3, 12, 53588, 36327⟩,
    ⟨0, 11, 0, 36813⟩,
    ⟨0, 9, 0, 36813⟩,
    ⟨0, 3, 0, 36813⟩,
    ⟨0, 7, 0, 36813⟩,
    ⟨0, 5, 0, 36813⟩,
    ⟨1, 3, 29345, 36813⟩,
    ⟨2, 3, 23757, 36813⟩,
    ⟨3, 3, 53588, 36327⟩,
    ⟨1, 5, 29345, 36813⟩,
    ⟨2, 5, 23757, 36813⟩,
    ⟨3, 5, 53588, 36327⟩,
    ⟨1, 7, 29345, 36813⟩,
    ⟨2, 7, 23757, 36813⟩,
    ⟨3, 7, 53588, 36327⟩,
    ⟨1, 9, 29345, 36813⟩,
    ⟨2, 9, 23757, 36813⟩,
    ⟨3, 9, 53588, 36327⟩,
    ⟨1, 11, 29345, 36813⟩,
    ⟨2, 11, 23757, 36813⟩,
    ⟨3, 11, 53588, 36327⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T57.template
    Physical186.Coarse.Graph.T57.constants 8965117775846119083981, Physical186.Coarse.Graph.T57.faceUses⟩

def x : Piece := (block, 3542624487910681695415116182588445151815006280952839853801445180651861687263589836758884)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : PalmSetup (RankData.ofRow 5 13) 5 13 := by
  refine ⟨by decide +kernel, by decide +kernel, RankData.ready_ofCheck (b := 5) (q := 13) (by decide +kernel) ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (rankMaskEnd 5) [3] (palmTarget 39) [x] := by
  unfold Schedule
  decide +kernel

open PackedNat
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid0 : {u : ℕ // u = RhoFast.upper 30561 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid1 : {u : ℕ // u = RhoFast.upper 24244 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid2 : {u : ℕ // u = RhoFast.lower 23757 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

def pData := RankData.ofRow 5 13
def grid : RankFields := ⟨grid0.val,grid1.val,grid2.val⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem grid_eq : pData.fastFields (N+1) = grid := by
  have hb : pData.bUp = 30561 := by decide +kernel
  have hr : pData.rHi = 24244 := by decide +kernel
  have hl : pData.rLo = 23757 := by decide +kernel
  unfold RankData.fastFields grid
  rw [hb,hr,hl,grid0.property,grid1.property,grid2.property]

def stored (p : RankData) (v : RankFields) (atoms : List RankAtom) : List Stored :=
  let (f₀,k₀,e₀) := layout 0 atoms
  let (f₁,k₁,e₁) := layout 1 atoms
  let (f₂,k₂,e₂) := layout 2 atoms
  let (f₃,k₃,e₃) := layout 3 atoms
  let a₀ := Swift.power p v 0 f₀ k₀ e₀
  let a₁ := Swift.power p v 1 f₁ k₁ e₁
  let a₂ := Swift.power p v 2 f₂ k₂ e₂
  let a₃ := Swift.power p v 3 f₃ k₃ e₃
  atoms.map fun a =>
    let value := if a.channel=0 then a₀ else if a.channel=1 then a₁ else if a.channel=2 then a₂ else a₃
    restrict a.offset a.length (value.getD a.power zero)

theorem packed_eq : pData.packedAtoms inputs = fun i => (stored pData grid inputs).getD i Stored.empty := by
  funext i
  change (stored pData (pData.fastFields (N+1)) inputs).getD i Stored.empty = _
  rw [grid_eq]
