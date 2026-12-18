import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row15
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 35113⟩,
    ⟨1, 0, 32989, 35113⟩,
    ⟨2, 0, 21813, 35113⟩,
    ⟨3, 0, 55775, 34140⟩,
    ⟨0, 2, 0, 35113⟩,
    ⟨1, 2, 32989, 35113⟩,
    ⟨2, 2, 21813, 35113⟩,
    ⟨3, 2, 55775, 34140⟩,
    ⟨0, 4, 0, 35113⟩,
    ⟨1, 4, 32989, 35113⟩,
    ⟨2, 4, 21813, 35113⟩,
    ⟨3, 4, 55775, 34140⟩,
    ⟨0, 6, 0, 35113⟩,
    ⟨1, 6, 32989, 35113⟩,
    ⟨2, 6, 21813, 35113⟩,
    ⟨3, 6, 55775, 34140⟩,
    ⟨0, 8, 0, 35113⟩,
    ⟨1, 8, 32989, 35113⟩,
    ⟨2, 8, 21813, 35113⟩,
    ⟨3, 8, 55775, 34140⟩,
    ⟨0, 10, 0, 35113⟩,
    ⟨1, 10, 32989, 35113⟩,
    ⟨2, 10, 21813, 35113⟩,
    ⟨3, 10, 55775, 34140⟩,
    ⟨0, 12, 0, 35113⟩,
    ⟨1, 12, 32989, 35113⟩,
    ⟨2, 12, 21813, 35113⟩,
    ⟨3, 12, 55775, 34140⟩,
    ⟨0, 11, 0, 35113⟩,
    ⟨0, 9, 0, 35113⟩,
    ⟨0, 3, 0, 35113⟩,
    ⟨0, 7, 0, 35113⟩,
    ⟨0, 5, 0, 35113⟩,
    ⟨1, 3, 32989, 35113⟩,
    ⟨2, 3, 21813, 35113⟩,
    ⟨3, 3, 55775, 34140⟩,
    ⟨1, 5, 32989, 35113⟩,
    ⟨2, 5, 21813, 35113⟩,
    ⟨3, 5, 55775, 34140⟩,
    ⟨1, 7, 32989, 35113⟩,
    ⟨2, 7, 21813, 35113⟩,
    ⟨3, 7, 55775, 34140⟩,
    ⟨1, 9, 32989, 35113⟩,
    ⟨2, 9, 21813, 35113⟩,
    ⟨3, 9, 55775, 34140⟩,
    ⟨1, 11, 32989, 35113⟩,
    ⟨2, 11, 21813, 35113⟩,
    ⟨3, 11, 55775, 34140⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T57.template
    Physical186.Coarse.Graph.T57.constants 17948682130349577242921, Physical186.Coarse.Graph.T57.faceUses⟩

def x : Piece := (block, 3590541727702654155906038460640250755304412300290226262783204507471765351780322200103462)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : PalmSetup (RankData.ofRow 5 15) 5 15 := by
  refine ⟨by decide +kernel, by decide +kernel, RankData.ready_ofCheck (b := 5) (q := 15) (by decide +kernel) ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (rankMaskEnd 5) [3] (palmTarget 39) [x] := by
  unfold Schedule
  decide +kernel

open PackedNat
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid0 : {u : ℕ // u = RhoFast.upper 35419 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid1 : {u : ℕ // u = RhoFast.upper 22786 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid2 : {u : ℕ // u = RhoFast.lower 21813 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

def pData := RankData.ofRow 5 15
def grid : RankFields := ⟨grid0.val,grid1.val,grid2.val⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem grid_eq : pData.fastFields (N+1) = grid := by
  have hb : pData.bUp = 35419 := by decide +kernel
  have hr : pData.rHi = 22786 := by decide +kernel
  have hl : pData.rLo = 21813 := by decide +kernel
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
