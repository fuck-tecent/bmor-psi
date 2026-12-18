import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row0
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row1
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row2
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row3
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row4
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row5
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row6

/- 内层积分的分行估计。沿用已核验的积分比较和分块卷积模板，
   由本组的网格端点确定各通道的起点和长度。行预算取使归一化上界
   不超出归档值的最大整数，各数值不等式交由内核检查。
   积分与数值框架来自 OpenAI PrimeGaps186 及社区 Physical186 模块。 -/
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

theorem Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo : (∀ j : Fin PrimeGap186.innerBaseOrderTwoBounds.length,
    PrimeGap186.physicalSourceInnerMass 2 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.innerBaseOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) := by
  intro j
  refine (div_le_div_of_nonneg_right (Physical186.inner_amount (b := 2) (by decide) j.val) (by norm_num : 0 ≤ (23685317816 : ℝ) / 10^24)).trans ?_
  fin_cases j
  · exact Inner186BaseOrderTwo.Row0.result
  · exact Inner186BaseOrderTwo.Row1.result
  · exact Inner186BaseOrderTwo.Row2.result
  · exact Inner186BaseOrderTwo.Row3.result
  · exact Inner186BaseOrderTwo.Row4.result
  · exact Inner186BaseOrderTwo.Row5.result
  · exact Inner186BaseOrderTwo.Row6.result
