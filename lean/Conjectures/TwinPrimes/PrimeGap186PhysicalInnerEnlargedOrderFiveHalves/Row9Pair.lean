import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row9
noncomputable section

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def inputsPair : {v : ℕ // v = DualInput.pair 14045 16855 35419 26945335054690794819524621849629795589080477751529391540536816391638} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

def fam := DualInput.use 14045 inputsPair.val

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem eqFam : fam = lowFamily 5 9 :=
  (DualInput.spec (b := 5) (q := 9) (a := 14045) (c := 16855) (t := 35419) (z := 26945335054690794819524621849629795589080477751529391540536816391638)
    (by decide +kernel) inputsPair.property (by decide +kernel)).1
