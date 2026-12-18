import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row0
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row1
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row2
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row3
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row4
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row5
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row6
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row7
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row8
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row9
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row10
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row11
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row12
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row13
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row14
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row15
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row16

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

theorem Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves : (∀ j : Fin PrimeGap186.innerEnlargedOrderFiveHalvesBounds.length,
    PrimeGap186.physicalSourceInnerMass 5 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.innerEnlargedOrderFiveHalvesBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) := by
  intro j
  refine (div_le_div_of_nonneg_right (Physical186.inner_amount (b := 5) (by decide) j.val) (by norm_num : 0 ≤ (23685317816 : ℝ) / 10^24)).trans ?_
  fin_cases j
  · exact Inner186EnlargedOrderFiveHalves.Row0.result
  · exact Inner186EnlargedOrderFiveHalves.Row1.result
  · exact Inner186EnlargedOrderFiveHalves.Row2.result
  · exact Inner186EnlargedOrderFiveHalves.Row3.result
  · exact Inner186EnlargedOrderFiveHalves.Row4.result
  · exact Inner186EnlargedOrderFiveHalves.Row5.result
  · exact Inner186EnlargedOrderFiveHalves.Row6.result
  · exact Inner186EnlargedOrderFiveHalves.Row7.result
  · exact Inner186EnlargedOrderFiveHalves.Row8.result
  · exact Inner186EnlargedOrderFiveHalves.Row9.result
  · exact Inner186EnlargedOrderFiveHalves.Row10.result
  · exact Inner186EnlargedOrderFiveHalves.Row11.result
  · exact Inner186EnlargedOrderFiveHalves.Row12.result
  · exact Inner186EnlargedOrderFiveHalves.Row13.result
  · exact Inner186EnlargedOrderFiveHalves.Row14.result
  · exact Inner186EnlargedOrderFiveHalves.Row15.result
  · exact Inner186EnlargedOrderFiveHalves.Row16.result
