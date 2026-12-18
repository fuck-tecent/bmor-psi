import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.FastProfile
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderFiveHalves.Row9
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 35789⟩,
    ⟨1, 0, 17912, 35789⟩,
    ⟨2, 0, 35824, 35789⟩,
    ⟨3, 0, 53736, 35789⟩,
    ⟨0, 2, 0, 35789⟩,
    ⟨1, 2, 17912, 35789⟩,
    ⟨2, 2, 35824, 35789⟩,
    ⟨3, 2, 53736, 35789⟩,
    ⟨0, 4, 0, 35789⟩,
    ⟨1, 4, 17912, 35789⟩,
    ⟨2, 4, 35824, 35789⟩,
    ⟨3, 4, 53736, 35789⟩,
    ⟨0, 6, 0, 35789⟩,
    ⟨1, 6, 17912, 35789⟩,
    ⟨2, 6, 35824, 35789⟩,
    ⟨3, 6, 53736, 35789⟩,
    ⟨0, 8, 0, 35789⟩,
    ⟨1, 8, 17912, 35789⟩,
    ⟨2, 8, 35824, 35789⟩,
    ⟨3, 8, 53736, 35789⟩,
    ⟨0, 10, 0, 35789⟩,
    ⟨1, 10, 17912, 35789⟩,
    ⟨2, 10, 35824, 35789⟩,
    ⟨3, 10, 53736, 35789⟩,
    ⟨0, 12, 0, 35789⟩,
    ⟨1, 12, 17912, 35789⟩,
    ⟨2, 12, 35824, 35789⟩,
    ⟨3, 12, 53736, 35789⟩,
    ⟨0, 11, 0, 35789⟩,
    ⟨1, 11, 17912, 35789⟩,
    ⟨2, 11, 35824, 35789⟩,
    ⟨3, 11, 53736, 35789⟩,
    ⟨0, 9, 0, 35789⟩,
    ⟨1, 9, 17912, 35789⟩,
    ⟨2, 9, 35824, 35789⟩,
    ⟨3, 9, 53736, 35789⟩,
    ⟨0, 3, 0, 35789⟩,
    ⟨1, 3, 17912, 35789⟩,
    ⟨2, 3, 35824, 35789⟩,
    ⟨3, 3, 53736, 35789⟩,
    ⟨0, 7, 0, 35789⟩,
    ⟨1, 7, 17912, 35789⟩,
    ⟨2, 7, 35824, 35789⟩,
    ⟨3, 7, 53736, 35789⟩,
    ⟨0, 5, 0, 35789⟩,
    ⟨1, 5, 17912, 35789⟩,
    ⟨2, 5, 35824, 35789⟩,
    ⟨3, 5, 53736, 35789⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T58.template
    Physical186.Coarse.Graph.T58.constants 35789, Physical186.Coarse.Graph.T58.faceUses⟩

def x : Piece := (block, 668250328459621464089896656197517281615267531439022644783617610103549633774264510955283)

def fam := highFamily 3
def init := starting (rowWidth x.1) x.1.atoms (Trim186.atoms fam x.1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def seedPack : Store.freezeSet (rowWidth x.1) init (List.range inputs.length) := by
  unfold Store.freezeSet
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce
