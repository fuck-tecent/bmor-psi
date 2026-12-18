import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 扩张掩码的二阶内层估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace InnerEnlarged186.Row8
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 24822⟩,
    ⟨1, 0, 37480, 24822⟩,
    ⟨2, 0, 24987, 24822⟩,
    ⟨3, 0, 63717, 23572⟩,
    ⟨0, 2, 0, 24822⟩,
    ⟨1, 2, 37480, 24822⟩,
    ⟨2, 2, 24987, 24822⟩,
    ⟨3, 2, 63717, 23572⟩,
    ⟨0, 4, 0, 24822⟩,
    ⟨1, 4, 37480, 24822⟩,
    ⟨2, 4, 24987, 24822⟩,
    ⟨3, 4, 63717, 23572⟩,
    ⟨0, 6, 0, 24822⟩,
    ⟨1, 6, 37480, 24822⟩,
    ⟨2, 6, 24987, 24822⟩,
    ⟨3, 6, 63717, 23572⟩,
    ⟨0, 8, 0, 24822⟩,
    ⟨1, 8, 37480, 24822⟩,
    ⟨2, 8, 24987, 24822⟩,
    ⟨3, 8, 63717, 23572⟩,
    ⟨0, 10, 0, 24822⟩,
    ⟨1, 10, 37480, 24822⟩,
    ⟨2, 10, 24987, 24822⟩,
    ⟨3, 10, 63717, 23572⟩,
    ⟨0, 12, 0, 24822⟩,
    ⟨1, 12, 37480, 24822⟩,
    ⟨2, 12, 24987, 24822⟩,
    ⟨3, 12, 63717, 23572⟩,
    ⟨0, 11, 0, 24822⟩,
    ⟨0, 9, 0, 24822⟩,
    ⟨0, 3, 0, 24822⟩,
    ⟨0, 7, 0, 24822⟩,
    ⟨0, 5, 0, 24822⟩,
    ⟨1, 3, 37480, 24822⟩,
    ⟨2, 3, 24987, 24822⟩,
    ⟨3, 3, 63717, 23572⟩,
    ⟨1, 5, 37480, 24822⟩,
    ⟨2, 5, 24987, 24822⟩,
    ⟨3, 5, 63717, 23572⟩,
    ⟨1, 7, 37480, 24822⟩,
    ⟨2, 7, 24987, 24822⟩,
    ⟨3, 7, 63717, 23572⟩,
    ⟨1, 9, 37480, 24822⟩,
    ⟨2, 9, 24987, 24822⟩,
    ⟨3, 9, 63717, 23572⟩,
    ⟨1, 11, 37480, 24822⟩,
    ⟨2, 11, 24987, 24822⟩,
    ⟨3, 11, 63717, 23572⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T57.template
    Physical186.Coarse.Graph.T57.constants 23058430193377908646134, Physical186.Coarse.Graph.T57.faceUses⟩

def x : Piece := (block, 33491494151334237028064099477424435968973220993101417791979686332088938851563572643437)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : PalmSetup (RankData.ofRow 4 8) 4 8 := by
  refine ⟨by decide +kernel, by decide +kernel, RankData.ready_ofCheck (b := 4) (q := 8) (by decide +kernel) ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (rankMaskEnd 4) [3] (palmTarget 39) [x] := by
  unfold Schedule
  decide +kernel

open PackedNat
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid0 : {u : ℕ // u = RhoFast.upper 39979 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid1 : {u : ℕ // u = RhoFast.upper 26237 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid2 : {u : ℕ // u = RhoFast.lower 24987 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

def pData := RankData.ofRow 4 8
def grid : RankFields := ⟨grid0.val,grid1.val,grid2.val⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem grid_eq : pData.fastFields (N+1) = grid := by
  have hb : pData.bUp = 39979 := by decide +kernel
  have hr : pData.rHi = 26237 := by decide +kernel
  have hl : pData.rLo = 24987 := by decide +kernel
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
