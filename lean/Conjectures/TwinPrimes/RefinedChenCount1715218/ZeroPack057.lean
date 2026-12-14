import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack055
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

noncomputable section
open Finset Real TwinSwitch.RChenDisp

namespace Chen1715.High

def RoughAt (w : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → w ≤ (p:ℝ)

structure ShortWeight (H N K : ℕ) (F : ℕ → ℝ) : Prop where
  size : ∀ i ∈ Ioc N (2*N), |F i| ≤ (log H * (i.divisors.card:ℝ))^4
  rough : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → RoughAt (log H ^ K) i

structure ColumnWeight (H R S B : ℕ) (u : ℝ) (β : ℕ → ℂ) : Prop where
  size : ∀ t ∈ bulkT R S, ‖β t‖ ≤ (t.divisors.card:ℝ)^B
  rough : ∀ t ∈ bulkT R S, β t ≠ 0 → RoughAt ((H:ℝ)^u) t

theorem divisor_moment (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Icc 1 n, (i.divisors.card:ℝ)^k ≤ (n:ℝ) * (1 + log n)^(2^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ExceptionalModuli.sum_divisors_pow_div_le k n hn) (Nat.cast_nonneg n))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have h := mem_Icc.mp hi
  have hip : (0:ℝ) < i := Nat.cast_pos.mpr h.1
  rw [← mul_div_assoc,le_div_iff₀ hip,mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.2) (by positivity)

end Chen1715.High
end
