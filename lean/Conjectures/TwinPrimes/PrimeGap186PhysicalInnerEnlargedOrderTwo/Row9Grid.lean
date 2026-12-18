import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 扩张掩码的二阶内层估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace InnerEnlarged186.Row9
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 24823⟩,
    ⟨1, 0, 39978, 24823⟩,
    ⟨2, 0, 22488, 24823⟩,
    ⟨3, 0, 64966, 22323⟩,
    ⟨0, 2, 0, 24823⟩,
    ⟨1, 2, 39978, 24823⟩,
    ⟨2, 2, 22488, 24823⟩,
    ⟨3, 2, 64966, 22323⟩,
    ⟨0, 4, 0, 24823⟩,
    ⟨1, 4, 39978, 24823⟩,
    ⟨2, 4, 22488, 24823⟩,
    ⟨3, 4, 64966, 22323⟩,
    ⟨0, 6, 0, 24823⟩,
    ⟨1, 6, 39978, 24823⟩,
    ⟨2, 6, 22488, 24823⟩,
    ⟨3, 6, 64966, 22323⟩,
    ⟨0, 8, 0, 24823⟩,
    ⟨1, 8, 39978, 24823⟩,
    ⟨2, 8, 22488, 24823⟩,
    ⟨3, 8, 64966, 22323⟩,
    ⟨0, 10, 0, 24823⟩,
    ⟨1, 10, 39978, 24823⟩,
    ⟨2, 10, 22488, 24823⟩,
    ⟨3, 10, 64966, 22323⟩,
    ⟨0, 12, 0, 24823⟩,
    ⟨1, 12, 39978, 24823⟩,
    ⟨2, 12, 22488, 24823⟩,
    ⟨3, 12, 64966, 22323⟩,
    ⟨0, 11, 0, 24823⟩,
    ⟨0, 9, 0, 24823⟩,
    ⟨0, 3, 0, 24823⟩,
    ⟨0, 7, 0, 24823⟩,
    ⟨0, 5, 0, 24823⟩,
    ⟨1, 3, 39978, 24823⟩,
    ⟨2, 3, 22488, 24823⟩,
    ⟨3, 3, 64966, 22323⟩,
    ⟨1, 5, 39978, 24823⟩,
    ⟨2, 5, 22488, 24823⟩,
    ⟨3, 5, 64966, 22323⟩,
    ⟨1, 7, 39978, 24823⟩,
    ⟨2, 7, 22488, 24823⟩,
    ⟨3, 7, 64966, 22323⟩,
    ⟨1, 9, 39978, 24823⟩,
    ⟨2, 9, 22488, 24823⟩,
    ⟨3, 9, 64966, 22323⟩,
    ⟨1, 11, 39978, 24823⟩,
    ⟨2, 11, 22488, 24823⟩,
    ⟨3, 11, 64966, 22323⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T57.template
    Physical186.Coarse.Graph.T57.constants 46116860280150434013431, Physical186.Coarse.Graph.T57.faceUses⟩

def x : Piece := (block, 35820083190496390450090139506472778368007537518581512231729020133806101575480755497309)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : PalmSetup (RankData.ofRow 4 9) 4 9 := by
  refine ⟨by decide +kernel, by decide +kernel, RankData.ready_ofCheck (b := 4) (q := 9) (by decide +kernel) ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (rankMaskEnd 4) [3] (palmTarget 39) [x] := by
  unfold Schedule
  decide +kernel

open PackedNat
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid0 : {u : ℕ // u = RhoFast.upper 44976 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid1 : {u : ℕ // u = RhoFast.upper 24988 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid2 : {u : ℕ // u = RhoFast.lower 22488 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

def pData := RankData.ofRow 4 9
def grid : RankFields := ⟨grid0.val,grid1.val,grid2.val⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem grid_eq : pData.fastFields (N+1) = grid := by
  have hb : pData.bUp = 44976 := by decide +kernel
  have hr : pData.rHi = 24988 := by decide +kernel
  have hl : pData.rLo = 22488 := by decide +kernel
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
