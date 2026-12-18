import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row14
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 36570⟩,
    ⟨1, 0, 30560, 36570⟩,
    ⟨2, 0, 22785, 36570⟩,
    ⟨3, 0, 54317, 35598⟩,
    ⟨0, 2, 0, 36570⟩,
    ⟨1, 2, 30560, 36570⟩,
    ⟨2, 2, 22785, 36570⟩,
    ⟨3, 2, 54317, 35598⟩,
    ⟨0, 4, 0, 36570⟩,
    ⟨1, 4, 30560, 36570⟩,
    ⟨2, 4, 22785, 36570⟩,
    ⟨3, 4, 54317, 35598⟩,
    ⟨0, 6, 0, 36570⟩,
    ⟨1, 6, 30560, 36570⟩,
    ⟨2, 6, 22785, 36570⟩,
    ⟨3, 6, 54317, 35598⟩,
    ⟨0, 8, 0, 36570⟩,
    ⟨1, 8, 30560, 36570⟩,
    ⟨2, 8, 22785, 36570⟩,
    ⟨3, 8, 54317, 35598⟩,
    ⟨0, 10, 0, 36570⟩,
    ⟨1, 10, 30560, 36570⟩,
    ⟨2, 10, 22785, 36570⟩,
    ⟨3, 10, 54317, 35598⟩,
    ⟨0, 12, 0, 36570⟩,
    ⟨1, 12, 30560, 36570⟩,
    ⟨2, 12, 22785, 36570⟩,
    ⟨3, 12, 54317, 35598⟩,
    ⟨0, 11, 0, 36570⟩,
    ⟨0, 9, 0, 36570⟩,
    ⟨0, 3, 0, 36570⟩,
    ⟨0, 7, 0, 36570⟩,
    ⟨0, 5, 0, 36570⟩,
    ⟨1, 3, 30560, 36570⟩,
    ⟨2, 3, 22785, 36570⟩,
    ⟨3, 3, 54317, 35598⟩,
    ⟨1, 5, 30560, 36570⟩,
    ⟨2, 5, 22785, 36570⟩,
    ⟨3, 5, 54317, 35598⟩,
    ⟨1, 7, 30560, 36570⟩,
    ⟨2, 7, 22785, 36570⟩,
    ⟨3, 7, 54317, 35598⟩,
    ⟨1, 9, 30560, 36570⟩,
    ⟨2, 9, 22785, 36570⟩,
    ⟨3, 9, 54317, 35598⟩,
    ⟨1, 11, 30560, 36570⟩,
    ⟨2, 11, 22785, 36570⟩,
    ⟨3, 11, 54317, 35598⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T57.template
    Physical186.Coarse.Graph.T57.constants 17930235392537930010330, Physical186.Coarse.Graph.T57.faceUses⟩

def x : Piece := (block, 5969264886539565646629542373417339575843435137119402536060780221540013572861928092847298)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : PalmSetup (RankData.ofRow 5 14) 5 14 := by
  refine ⟨by decide +kernel, by decide +kernel, RankData.ready_ofCheck (b := 5) (q := 14) (by decide +kernel) ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (rankMaskEnd 5) [3] (palmTarget 39) [x] := by
  unfold Schedule
  decide +kernel

open PackedNat
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid0 : {u : ℕ // u = RhoFast.upper 32990 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid1 : {u : ℕ // u = RhoFast.upper 23758 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid2 : {u : ℕ // u = RhoFast.lower 22785 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

def pData := RankData.ofRow 5 14
def grid : RankFields := ⟨grid0.val,grid1.val,grid2.val⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem grid_eq : pData.fastFields (N+1) = grid := by
  have hb : pData.bUp = 32990 := by decide +kernel
  have hr : pData.rHi = 23758 := by decide +kernel
  have hl : pData.rLo = 22785 := by decide +kernel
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
