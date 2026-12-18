import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Bilinear
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Unweight
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Outcome

open Finset Filter
open scoped Classical
noncomputable section
namespace Wedge717

theorem scale_pos {N : ℕ} (h : 1 < N) : 0 < WangSieve.H N := by
  have hn : (1 : ℝ) < N := by exact_mod_cast h
  exact div_pos (mul_pos (by linarith [WangSieve.sing_half N]) (zero_lt_one.trans hn))
    (pow_pos (Real.log_pos hn) 2)

def theta (N : ℕ) : ℝ :=
  (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1)^2 else 1) *
    (∏ p ∈ N.primeFactors.filter (2 < ·), ((p:ℝ)-1) / ((p:ℝ)-2)) *
    (N:ℝ) / (Real.log (N:ℝ))^2

theorem scale_eq (N : ℕ) : WangSieve.H N = theta N := by
  have h : Function.mulSupport (fun p : ℕ => 1 - WangSieve.defect p) ⊆
      {p : ℕ | p.Prime} := by
    intro p hp
    by_contra hn
    exact hp (by simp [WangSieve.defect, show ¬ p.Prime from hn])
  unfold WangSieve.H WangSieve.sing WangSieve.universal WangSieve.divisorFactor theta
  rw [← tprod_subtype_eq_of_mulSupport_subset h]
  congr 4
  funext p
  by_cases h₂ : 2 < p.val <;> simp [WangSieve.defect,show p.val.Prime from p.property,h₂]

set_option maxHeartbeats 600000 in
theorem log_bound : Real.log (1/β) ≤ 33267944/100000000 := by
  apply (Real.log_le_iff_le_exp (by norm_num [β])).mpr
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Nat.factorial]
  norm_num [β]

theorem upper :
    ∀ᶠ N : ℕ in atTop, Even N →
      ((excluded N).card : ℝ) ≤ (22564759/10000000:ℝ) * theta N := by
  filter_upwards [result (fun J => unweight J 31 (theta_bound J 31))
    (show (0:ℝ) < 1/10000000 by norm_num), eventually_gt_atTop 1] with N h hn he
  rw [← scale_eq]
  apply (div_le_iff₀ (scale_pos hn)).mp
  linarith only [h he,log_bound]

end Wedge717
end
