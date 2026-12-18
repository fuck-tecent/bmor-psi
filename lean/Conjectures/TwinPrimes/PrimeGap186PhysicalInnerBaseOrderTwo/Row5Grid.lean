import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderTwo.Row5
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 34989⟩,
    ⟨1, 0, 29854, 34989⟩,
    ⟨2, 0, 22391, 34989⟩,
    ⟨3, 0, 59708, 27526⟩,
    ⟨0, 2, 0, 34989⟩,
    ⟨1, 2, 29854, 34989⟩,
    ⟨2, 2, 22391, 34989⟩,
    ⟨3, 2, 59708, 27526⟩,
    ⟨0, 4, 0, 34989⟩,
    ⟨1, 4, 29854, 34989⟩,
    ⟨2, 4, 22391, 34989⟩,
    ⟨3, 4, 59708, 27526⟩,
    ⟨0, 6, 0, 34989⟩,
    ⟨1, 6, 29854, 34989⟩,
    ⟨2, 6, 22391, 34989⟩,
    ⟨3, 6, 59708, 27526⟩,
    ⟨0, 8, 0, 34989⟩,
    ⟨1, 8, 29854, 34989⟩,
    ⟨2, 8, 22391, 34989⟩,
    ⟨3, 8, 59708, 27526⟩,
    ⟨0, 10, 0, 34989⟩,
    ⟨1, 10, 29854, 34989⟩,
    ⟨2, 10, 22391, 34989⟩,
    ⟨3, 10, 59708, 27526⟩,
    ⟨0, 12, 0, 34989⟩,
    ⟨1, 12, 29854, 34989⟩,
    ⟨2, 12, 22391, 34989⟩,
    ⟨3, 12, 59708, 27526⟩,
    ⟨0, 11, 0, 34989⟩,
    ⟨0, 9, 0, 34989⟩,
    ⟨0, 3, 0, 34989⟩,
    ⟨0, 7, 0, 34989⟩,
    ⟨0, 5, 0, 34989⟩,
    ⟨1, 3, 29854, 34989⟩,
    ⟨2, 3, 22391, 34989⟩,
    ⟨3, 3, 59708, 27526⟩,
    ⟨1, 5, 29854, 34989⟩,
    ⟨2, 5, 22391, 34989⟩,
    ⟨3, 5, 59708, 27526⟩,
    ⟨1, 7, 29854, 34989⟩,
    ⟨2, 7, 22391, 34989⟩,
    ⟨3, 7, 59708, 27526⟩,
    ⟨1, 9, 29854, 34989⟩,
    ⟨2, 9, 22391, 34989⟩,
    ⟨3, 9, 59708, 27526⟩,
    ⟨1, 11, 29854, 34989⟩,
    ⟨2, 11, 22391, 34989⟩,
    ⟨3, 11, 59708, 27526⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T57.template
    Physical186.Coarse.Graph.T57.constants 137668051140317653534893, Physical186.Coarse.Graph.T57.faceUses⟩

def x : Piece := (block, 4738807677212105456032074145361584497904158572297916447803362441954998031684457189378355)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : PalmSetup (RankData.ofRow 2 5) 2 5 := by
  refine ⟨by decide +kernel, by decide +kernel, RankData.ready_ofCheck (b := 2) (q := 5) (by decide +kernel) ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (rankMaskEnd 2) [3] (palmTarget 39) [x] := by
  unfold Schedule
  decide +kernel

open PackedNat
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid0 : {u : ℕ // u = RhoFast.upper 44781 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid1 : {u : ℕ // u = RhoFast.upper 29855 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid2 : {u : ℕ // u = RhoFast.lower 22391 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

def pData := RankData.ofRow 2 5
def grid : RankFields := ⟨grid0.val,grid1.val,grid2.val⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem grid_eq : pData.fastFields (N+1) = grid := by
  have hb : pData.bUp = 44781 := by decide +kernel
  have hr : pData.rHi = 29855 := by decide +kernel
  have hl : pData.rLo = 22391 := by decide +kernel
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
