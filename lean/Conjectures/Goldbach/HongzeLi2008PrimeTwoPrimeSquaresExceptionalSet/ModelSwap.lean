import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.Defs

/-! Rearranging the truncated Ramanujan sum by divisors. -/
namespace HLi

open Finset
open scoped Classical

private lemma divisors_in_range {R q : ℕ} (hq : q ∈ Icc 1 R) :
    q.divisors = (Icc 1 R).filter (fun d => d ∣ q) := by
  obtain ⟨hqpos, hqR⟩ := mem_Icc.mp hq
  ext d
  rw [Nat.mem_divisors, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hqpos, (Nat.le_of_dvd hqpos h.1).trans hqR⟩,
    h.1⟩, fun h => ⟨h.2, Nat.ne_of_gt hqpos⟩⟩

theorem model_swap (R m : ℕ) :
    model R m = ∑ d ∈ (Icc 1 R).filter (fun d => d ∣ m),
      (d : ℝ) * ∑ q ∈ (Icc 1 R).filter (fun q => d ∣ q),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) / (Nat.totient q : ℝ) := by
  unfold model
  calc
    _ = ∑ q ∈ Icc 1 R, ∑ d ∈ (Icc 1 R).filter (fun d => d ∣ m),
        (d : ℝ) * (if d ∣ q then mu q * mu (q / d) / (q.totient : ℝ) else 0) := by
      refine sum_congr rfl fun q hq => ?_
      rw [divisors_in_range hq, mul_sum, sum_filter, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases hm : d ∣ m <;> by_cases hd : d ∣ q <;> simp [hm, hd]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      simp only [sum_filter, mul_sum, mu]

end HLi
