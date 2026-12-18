import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row12
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 38757⟩,
    ⟨1, 0, 26915, 38757⟩,
    ⟨2, 0, 24243, 38757⟩,
    ⟨3, 0, 52131, 37784⟩,
    ⟨0, 2, 0, 38757⟩,
    ⟨1, 2, 26915, 38757⟩,
    ⟨2, 2, 24243, 38757⟩,
    ⟨3, 2, 52131, 37784⟩,
    ⟨0, 4, 0, 38757⟩,
    ⟨1, 4, 26915, 38757⟩,
    ⟨2, 4, 24243, 38757⟩,
    ⟨3, 4, 52131, 37784⟩,
    ⟨0, 6, 0, 38757⟩,
    ⟨1, 6, 26915, 38757⟩,
    ⟨2, 6, 24243, 38757⟩,
    ⟨3, 6, 52131, 37784⟩,
    ⟨0, 8, 0, 38757⟩,
    ⟨1, 8, 26915, 38757⟩,
    ⟨2, 8, 24243, 38757⟩,
    ⟨3, 8, 52131, 37784⟩,
    ⟨0, 10, 0, 38757⟩,
    ⟨1, 10, 26915, 38757⟩,
    ⟨2, 10, 24243, 38757⟩,
    ⟨3, 10, 52131, 37784⟩,
    ⟨0, 12, 0, 38757⟩,
    ⟨1, 12, 26915, 38757⟩,
    ⟨2, 12, 24243, 38757⟩,
    ⟨3, 12, 52131, 37784⟩,
    ⟨0, 11, 0, 38757⟩,
    ⟨0, 9, 0, 38757⟩,
    ⟨0, 3, 0, 38757⟩,
    ⟨0, 7, 0, 38757⟩,
    ⟨0, 5, 0, 38757⟩,
    ⟨1, 3, 26915, 38757⟩,
    ⟨2, 3, 24243, 38757⟩,
    ⟨3, 3, 52131, 37784⟩,
    ⟨1, 5, 26915, 38757⟩,
    ⟨2, 5, 24243, 38757⟩,
    ⟨3, 5, 52131, 37784⟩,
    ⟨1, 7, 26915, 38757⟩,
    ⟨2, 7, 24243, 38757⟩,
    ⟨3, 7, 52131, 37784⟩,
    ⟨1, 9, 26915, 38757⟩,
    ⟨2, 9, 24243, 38757⟩,
    ⟨3, 9, 52131, 37784⟩,
    ⟨1, 11, 26915, 38757⟩,
    ⟨2, 11, 24243, 38757⟩,
    ⟨3, 11, 52131, 37784⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T57.template
    Physical186.Coarse.Graph.T57.constants 17948682146000438073189, Physical186.Coarse.Graph.T57.faceUses⟩

def x : Piece := (block, 11315879967871807723891508895446202644649494868687971434211290272855677082264468766624154)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : PalmSetup (RankData.ofRow 5 12) 5 12 := by
  refine ⟨by decide +kernel, by decide +kernel, RankData.ready_ofCheck (b := 5) (q := 12) (by decide +kernel) ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (rankMaskEnd 5) [3] (palmTarget 39) [x] := by
  unfold Schedule
  decide +kernel

open PackedNat
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid0 : {u : ℕ // u = RhoFast.upper 29346 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid1 : {u : ℕ // u = RhoFast.upper 25216 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid2 : {u : ℕ // u = RhoFast.lower 24243 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

def pData := RankData.ofRow 5 12
def grid : RankFields := ⟨grid0.val,grid1.val,grid2.val⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem grid_eq : pData.fastFields (N+1) = grid := by
  have hb : pData.bUp = 29346 := by decide +kernel
  have hr : pData.rHi = 25216 := by decide +kernel
  have hl : pData.rLo = 24243 := by decide +kernel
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
