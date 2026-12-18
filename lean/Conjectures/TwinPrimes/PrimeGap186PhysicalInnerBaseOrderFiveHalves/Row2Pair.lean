import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderFiveHalves.Row2
noncomputable section

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def inputsPair : {v : ℕ // v = DualInput.pair 940 3176 35265 26900403902818929208152207562036440864994539202127210630564844236703} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

def fam := DualInput.use 940 inputsPair.val

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem eqFam : fam = lowFamily 3 2 :=
  (DualInput.spec (b := 3) (q := 2) (a := 940) (c := 3176) (t := 35265) (z := 26900403902818929208152207562036440864994539202127210630564844236703)
    (by decide +kernel) inputsPair.property (by decide +kernel)).1
