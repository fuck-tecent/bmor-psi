import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.FastProfile
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 扩张掩码的二阶内层估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace InnerEnlarged186.Row10
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 19825⟩,
    ⟨1, 0, 22488, 19825⟩,
    ⟨2, 0, 44976, 19825⟩,
    ⟨3, 0, 67464, 19825⟩,
    ⟨0, 2, 0, 19825⟩,
    ⟨1, 2, 22488, 19825⟩,
    ⟨2, 2, 44976, 19825⟩,
    ⟨3, 2, 67464, 19825⟩,
    ⟨0, 4, 0, 19825⟩,
    ⟨1, 4, 22488, 19825⟩,
    ⟨2, 4, 44976, 19825⟩,
    ⟨3, 4, 67464, 19825⟩,
    ⟨0, 6, 0, 19825⟩,
    ⟨1, 6, 22488, 19825⟩,
    ⟨2, 6, 44976, 19825⟩,
    ⟨3, 6, 67464, 19825⟩,
    ⟨0, 8, 0, 19825⟩,
    ⟨1, 8, 22488, 19825⟩,
    ⟨2, 8, 44976, 19825⟩,
    ⟨3, 8, 67464, 19825⟩,
    ⟨0, 10, 0, 19825⟩,
    ⟨1, 10, 22488, 19825⟩,
    ⟨2, 10, 44976, 19825⟩,
    ⟨3, 10, 67464, 19825⟩,
    ⟨0, 12, 0, 19825⟩,
    ⟨1, 12, 22488, 19825⟩,
    ⟨2, 12, 44976, 19825⟩,
    ⟨3, 12, 67464, 19825⟩,
    ⟨0, 11, 0, 19825⟩,
    ⟨1, 11, 22488, 19825⟩,
    ⟨2, 11, 44976, 19825⟩,
    ⟨3, 11, 67464, 19825⟩,
    ⟨0, 9, 0, 19825⟩,
    ⟨1, 9, 22488, 19825⟩,
    ⟨2, 9, 44976, 19825⟩,
    ⟨3, 9, 67464, 19825⟩,
    ⟨0, 3, 0, 19825⟩,
    ⟨1, 3, 22488, 19825⟩,
    ⟨2, 3, 44976, 19825⟩,
    ⟨3, 3, 67464, 19825⟩,
    ⟨0, 7, 0, 19825⟩,
    ⟨1, 7, 22488, 19825⟩,
    ⟨2, 7, 44976, 19825⟩,
    ⟨3, 7, 67464, 19825⟩,
    ⟨0, 5, 0, 19825⟩,
    ⟨1, 5, 22488, 19825⟩,
    ⟨2, 5, 44976, 19825⟩,
    ⟨3, 5, 67464, 19825⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T58.template
    Physical186.Coarse.Graph.T58.constants 19825, Physical186.Coarse.Graph.T58.faceUses⟩

def x : Piece := (block, 17613958948771515545204257090619260466188015495067425689388673163118488431029018925)

def fam := highFamily 4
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
