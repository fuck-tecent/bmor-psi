import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanSumTotal
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGrowth
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APRanges
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMean

/-! Absolute period means, summed over the two moduli and the two short variables. -/

namespace TDAP.MeanSum
open Finset Filter

theorem mean_sum : ∀ᶠ x : ℕ in atTop, ∀ a : ℤ, ∀ M N Q : ℕ, Box x M N → Near x Q →
    (∑ q₁ ∈ (Icc Q (2*Q)).filter (fun q => q.Coprime a.natAbs),
     ∑ q₂ ∈ (Icc Q (2*Q)).filter (fun q => q.Coprime a.natAbs),
     ∑ n₁ ∈ (Icc 1 N).filter (fun n => n.Coprime q₁),
     ∑ n₂ ∈ (Icc 1 N).filter (fun n => n.Coprime q₂),
       |(∑ m ∈ range (q₁.lcm q₂), ker (Z x) a q₁ (m*n₁) * ker (Z x) a q₂ (m*n₂)) /
          ((q₁.lcm q₂):ℝ)|) ≤ (N:ℝ)^2 / (L x)^9000 := by
  filter_upwards [tau_small, phi_small, tendsto_L.eventually (eventually_ge_atTop 8)] with x ht hf hL
  intro a M N Q hBox hNear
  obtain ⟨hQ, hxQ⟩ := hNear.bounds hBox.hx
  have hpos : 0 < L x := lt_of_lt_of_le (by norm_num) hL
  refine le_trans ?_ (absorb hL N)
  refine total_bound (N := N) (Q := Q) (T := L x) (W := L x ^ 10000)
    ((Icc Q (2*Q)).filter fun q => q.Coprime a.natAbs)
    (fun q => (Icc 1 N).filter fun n => n.Coprime q)
    (fun q₁ q₂ n₁ n₂ =>
      |(∑ m ∈ range (q₁.lcm q₂), ker (Z x) a q₁ (m*n₁) * ker (Z x) a q₂ (m*n₂)) /
        ((q₁.lcm q₂):ℝ)|)
    (by positivity) hBox.le_n hpos.le hQ (filter_subset _ _) (fun _ _ => filter_subset _ _)
    (fun q hq => ht q (hq.trans hxQ)) ?_ ?_
  · intro q hq
    exact hf q ((mem_Icc.mp (mem_filter.mp hq).1).2.trans hxQ)
  intro q₁ hq₁ q₂ hq₂ n₁ hn₁ n₂ hn₂
  obtain ⟨h₁, ha₁⟩ := mem_filter.mp hq₁
  obtain ⟨h₂, ha₂⟩ := mem_filter.mp hq₂
  exact Mean.abs_ker_mean_le (Z x) (hQ.trans (mem_Icc.mp h₁).1) (hQ.trans (mem_Icc.mp h₂).1)
    ha₁ ha₂ (mem_filter.mp hn₁).2 (mem_filter.mp hn₂).2

end TDAP.MeanSum
