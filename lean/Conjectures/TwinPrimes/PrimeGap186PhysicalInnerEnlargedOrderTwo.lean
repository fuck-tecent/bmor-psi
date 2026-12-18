import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row0
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row1
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row2
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row3
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row4
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row5
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row6
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row7
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row8
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row9
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row10

/- 扩张掩码的二阶内层估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

theorem Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo : (∀ j : Fin PrimeGap186.innerEnlargedOrderTwoBounds.length,
    PrimeGap186.physicalSourceInnerMass 4 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.innerEnlargedOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) := by
  intro j
  refine (div_le_div_of_nonneg_right (Physical186.inner_amount (b := 4) (by decide) j.val) (by norm_num : 0 ≤ (23685317816 : ℝ) / 10^24)).trans ?_
  fin_cases j
  · exact InnerEnlarged186.Row0.result
  · exact InnerEnlarged186.Row1.result
  · exact InnerEnlarged186.Row2.result
  · exact InnerEnlarged186.Row3.result
  · exact InnerEnlarged186.Row4.result
  · exact InnerEnlarged186.Row5.result
  · exact InnerEnlarged186.Row6.result
  · exact InnerEnlarged186.Row7.result
  · exact InnerEnlarged186.Row8.result
  · exact InnerEnlarged186.Row9.result
  · exact InnerEnlarged186.Row10.result
