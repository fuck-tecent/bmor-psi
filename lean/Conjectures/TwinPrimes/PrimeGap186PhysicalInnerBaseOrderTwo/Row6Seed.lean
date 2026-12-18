import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.FastProfile
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderTwo.Row6
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 20064⟩,
    ⟨1, 0, 22390, 20064⟩,
    ⟨2, 0, 44780, 20064⟩,
    ⟨3, 0, 67170, 20064⟩,
    ⟨0, 2, 0, 20064⟩,
    ⟨1, 2, 22390, 20064⟩,
    ⟨2, 2, 44780, 20064⟩,
    ⟨3, 2, 67170, 20064⟩,
    ⟨0, 4, 0, 20064⟩,
    ⟨1, 4, 22390, 20064⟩,
    ⟨2, 4, 44780, 20064⟩,
    ⟨3, 4, 67170, 20064⟩,
    ⟨0, 6, 0, 20064⟩,
    ⟨1, 6, 22390, 20064⟩,
    ⟨2, 6, 44780, 20064⟩,
    ⟨3, 6, 67170, 20064⟩,
    ⟨0, 8, 0, 20064⟩,
    ⟨1, 8, 22390, 20064⟩,
    ⟨2, 8, 44780, 20064⟩,
    ⟨3, 8, 67170, 20064⟩,
    ⟨0, 10, 0, 20064⟩,
    ⟨1, 10, 22390, 20064⟩,
    ⟨2, 10, 44780, 20064⟩,
    ⟨3, 10, 67170, 20064⟩,
    ⟨0, 12, 0, 20064⟩,
    ⟨1, 12, 22390, 20064⟩,
    ⟨2, 12, 44780, 20064⟩,
    ⟨3, 12, 67170, 20064⟩,
    ⟨0, 11, 0, 20064⟩,
    ⟨1, 11, 22390, 20064⟩,
    ⟨2, 11, 44780, 20064⟩,
    ⟨3, 11, 67170, 20064⟩,
    ⟨0, 9, 0, 20064⟩,
    ⟨1, 9, 22390, 20064⟩,
    ⟨2, 9, 44780, 20064⟩,
    ⟨3, 9, 67170, 20064⟩,
    ⟨0, 3, 0, 20064⟩,
    ⟨1, 3, 22390, 20064⟩,
    ⟨2, 3, 44780, 20064⟩,
    ⟨3, 3, 67170, 20064⟩,
    ⟨0, 7, 0, 20064⟩,
    ⟨1, 7, 22390, 20064⟩,
    ⟨2, 7, 44780, 20064⟩,
    ⟨3, 7, 67170, 20064⟩,
    ⟨0, 5, 0, 20064⟩,
    ⟨1, 5, 22390, 20064⟩,
    ⟨2, 5, 44780, 20064⟩,
    ⟨3, 5, 67170, 20064⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T58.template
    Physical186.Coarse.Graph.T58.constants 20064, Physical186.Coarse.Graph.T58.faceUses⟩

def x : Piece := (block, 23295522000770600331897575644377881478727776559700894729947025832419836828436835092)

def fam := highFamily 2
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
