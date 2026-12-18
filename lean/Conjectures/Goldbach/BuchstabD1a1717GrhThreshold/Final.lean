import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Control
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Lower
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Point
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Close

open Finset Filter OC
open scoped Classical
namespace Wedge717
open Pack

theorem sum_cap (s t : Finset ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (∑ p ∈ s, if p ∈ t then w else 0) ≤ w * t.card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (show s.filter (· ∈ t) ⊆ t from fun _ h => (mem_filter.mp h).2))) hw

theorem upper_score {N : ℕ} (hn : 1 < N) (he : Even N) :
    (∑ p ∈ inputs N, score N (N-p)) ≤
      8 * (ordinary N).card + 300 * (squareCost N).card +
        ∑ c ∈ patterns, (coeff c.2:ℝ) * (targets (c.1-1) c.2 N).card := by
  refine (sum_le_sum fun _ h => point hn he h).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s:=inputs N) (t:=patterns)]
  refine add_le_add (add_le_add (sum_cap _ _ (by norm_num)) (sum_cap _ _ (by norm_num))) ?_
  exact sum_le_sum fun c _ => sum_cap _ _ (Nat.cast_nonneg (coeff c.2))

theorem ordinary_bound : ∀ᶠ N : ℕ in atTop, Even N →
      (2257547 / 1000000 : ℝ) * theta N ≤ ((ordinary N).card : ℝ) := by
  filter_upwards [lower_score,control,square_bound,eventually_gt_atTop 1] with N hl hc hs hn he
  have hpos := scale_pos hn
  have hlo := (le_div_iff₀ hpos).mp (hl he)
  have hhi := (div_le_iff₀ hpos).mp (hc he)
  rw [← scale_eq]
  linarith only [hlo,hhi,hs,hpos,upper_score hn he]

end Wedge717
