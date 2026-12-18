import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderFiveHalves.Row8
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 37379⟩,
    ⟨1, 0, 30427, 37379⟩,
    ⟨2, 0, 21719, 37379⟩,
    ⟨3, 0, 54081, 35444⟩,
    ⟨0, 2, 0, 37379⟩,
    ⟨1, 2, 30427, 37379⟩,
    ⟨2, 2, 21719, 37379⟩,
    ⟨3, 2, 54081, 35444⟩,
    ⟨0, 4, 0, 37379⟩,
    ⟨1, 4, 30427, 37379⟩,
    ⟨2, 4, 21719, 37379⟩,
    ⟨3, 4, 54081, 35444⟩,
    ⟨0, 6, 0, 37379⟩,
    ⟨1, 6, 30427, 37379⟩,
    ⟨2, 6, 21719, 37379⟩,
    ⟨3, 6, 54081, 35444⟩,
    ⟨0, 8, 0, 37379⟩,
    ⟨1, 8, 30427, 37379⟩,
    ⟨2, 8, 21719, 37379⟩,
    ⟨3, 8, 54081, 35444⟩,
    ⟨0, 10, 0, 37379⟩,
    ⟨1, 10, 30427, 37379⟩,
    ⟨2, 10, 21719, 37379⟩,
    ⟨3, 10, 54081, 35444⟩,
    ⟨0, 12, 0, 37379⟩,
    ⟨1, 12, 30427, 37379⟩,
    ⟨2, 12, 21719, 37379⟩,
    ⟨3, 12, 54081, 35444⟩,
    ⟨0, 11, 0, 37379⟩,
    ⟨0, 9, 0, 37379⟩,
    ⟨0, 3, 0, 37379⟩,
    ⟨0, 7, 0, 37379⟩,
    ⟨0, 5, 0, 37379⟩,
    ⟨1, 3, 30427, 37379⟩,
    ⟨2, 3, 21719, 37379⟩,
    ⟨3, 3, 54081, 35444⟩,
    ⟨1, 5, 30427, 37379⟩,
    ⟨2, 5, 21719, 37379⟩,
    ⟨3, 5, 54081, 35444⟩,
    ⟨1, 7, 30427, 37379⟩,
    ⟨2, 7, 21719, 37379⟩,
    ⟨3, 7, 54081, 35444⟩,
    ⟨1, 9, 30427, 37379⟩,
    ⟨2, 9, 21719, 37379⟩,
    ⟨3, 9, 54081, 35444⟩,
    ⟨1, 11, 30427, 37379⟩,
    ⟨2, 11, 21719, 37379⟩,
    ⟨3, 11, 54081, 35444⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T57.template
    Physical186.Coarse.Graph.T57.constants 35694449934858803253763, Physical186.Coarse.Graph.T57.faceUses⟩

def x : Piece := (block, 11682690703495901930403908811434896533401204695501701315515059976150682040391586623520331)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : PalmSetup (RankData.ofRow 3 8) 3 8 := by
  refine ⟨by decide +kernel, by decide +kernel, RankData.ready_ofCheck (b := 3) (q := 8) (by decide +kernel) ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (rankMaskEnd 3) [3] (palmTarget 39) [x] := by
  unfold Schedule
  decide +kernel

open PackedNat
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid0 : {u : ℕ // u = RhoFast.upper 35265 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid1 : {u : ℕ // u = RhoFast.upper 23655 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def grid2 : {u : ℕ // u = RhoFast.lower 21719 (N+1)} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

def pData := RankData.ofRow 3 8
def grid : RankFields := ⟨grid0.val,grid1.val,grid2.val⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem grid_eq : pData.fastFields (N+1) = grid := by
  have hb : pData.bUp = 35265 := by decide +kernel
  have hr : pData.rHi = 23655 := by decide +kernel
  have hl : pData.rLo = 21719 := by decide +kernel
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
