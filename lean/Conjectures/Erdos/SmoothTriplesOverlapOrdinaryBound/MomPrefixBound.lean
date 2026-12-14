import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomConv

namespace OrdinaryPairInput
open Filter Topology

open Finset Real

theorem theta_upper (x : ℝ) (hx : 1 ≤ x) :
    ∑ p ∈ primes x, Real.log (p:ℝ) ≤ Real.log 4 * x := by
  have h : primes x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [primes, mem_filter, mem_Icc, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1.2⟩, h.2⟩⟩
  rw [h]
  exact Chebyshev.theta_le_log4_mul_x (by linarith)

theorem prefix_bound (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d) (Y C : ℝ) (hy : 1 ≤ Y)
    (he : ∑ d ∈ Icc 1 ⌊Y⌋₊, g d / d ≤ C)
    (hm : ∑ d ∈ Icc 1 ⌊Y⌋₊, g d * log (d:ℝ) ≤ log 4*C*Y) :
    (∑ d ∈ Icc 1 ⌊Y⌋₊, g d) * log Y ≤ (log 4+1)*C*Y := by
  have hy0 : 0 < Y := by linarith
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ Icc 1 ⌊Y⌋₊, (g d * log (d:ℝ) + g d / d * Y) := by
      refine sum_le_sum fun d hd => ?_
      have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
      have hl := Real.log_le_sub_one_of_pos (div_pos hy0 hd0)
      rw [Real.log_div hy0.ne' hd0.ne'] at hl
      have := mul_le_mul_of_nonneg_left (show log Y ≤ log (d:ℝ) + Y/d by linarith) (hg d)
      exact this.trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      linarith [mul_le_mul_of_nonneg_right he hy0.le]

end OrdinaryPairInput
