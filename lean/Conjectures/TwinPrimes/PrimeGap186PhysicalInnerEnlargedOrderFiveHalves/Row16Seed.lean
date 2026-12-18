import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row16
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 35945⟩,
    ⟨1, 0, 17990, 35945⟩,
    ⟨2, 0, 35980, 35945⟩,
    ⟨3, 0, 53970, 35945⟩,
    ⟨0, 2, 0, 35945⟩,
    ⟨1, 2, 17990, 35945⟩,
    ⟨2, 2, 35980, 35945⟩,
    ⟨3, 2, 53970, 35945⟩,
    ⟨0, 4, 0, 35945⟩,
    ⟨1, 4, 17990, 35945⟩,
    ⟨2, 4, 35980, 35945⟩,
    ⟨3, 4, 53970, 35945⟩,
    ⟨0, 6, 0, 35945⟩,
    ⟨1, 6, 17990, 35945⟩,
    ⟨2, 6, 35980, 35945⟩,
    ⟨3, 6, 53970, 35945⟩,
    ⟨0, 8, 0, 35945⟩,
    ⟨1, 8, 17990, 35945⟩,
    ⟨2, 8, 35980, 35945⟩,
    ⟨3, 8, 53970, 35945⟩,
    ⟨0, 10, 0, 35945⟩,
    ⟨1, 10, 17990, 35945⟩,
    ⟨2, 10, 35980, 35945⟩,
    ⟨3, 10, 53970, 35945⟩,
    ⟨0, 12, 0, 35945⟩,
    ⟨1, 12, 17990, 35945⟩,
    ⟨2, 12, 35980, 35945⟩,
    ⟨3, 12, 53970, 35945⟩,
    ⟨0, 11, 0, 35945⟩,
    ⟨1, 11, 17990, 35945⟩,
    ⟨2, 11, 35980, 35945⟩,
    ⟨3, 11, 53970, 35945⟩,
    ⟨0, 9, 0, 35945⟩,
    ⟨1, 9, 17990, 35945⟩,
    ⟨2, 9, 35980, 35945⟩,
    ⟨3, 9, 53970, 35945⟩,
    ⟨0, 3, 0, 35945⟩,
    ⟨1, 3, 17990, 35945⟩,
    ⟨2, 3, 35980, 35945⟩,
    ⟨3, 3, 53970, 35945⟩,
    ⟨0, 7, 0, 35945⟩,
    ⟨1, 7, 17990, 35945⟩,
    ⟨2, 7, 35980, 35945⟩,
    ⟨3, 7, 53970, 35945⟩,
    ⟨0, 5, 0, 35945⟩,
    ⟨1, 5, 17990, 35945⟩,
    ⟨2, 5, 35980, 35945⟩,
    ⟨3, 5, 53970, 35945⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T58.template
    Physical186.Coarse.Graph.T58.constants 35945, Physical186.Coarse.Graph.T58.faceUses⟩

def x : Piece := (block, 717095825116279727625183671735854694005605805749193580203443436914518304269371669724631)

def fam := highFamily 5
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
