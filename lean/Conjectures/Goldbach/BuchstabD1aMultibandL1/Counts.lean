import Conjectures.Goldbach.BuchstabD1aMultibandL1.Scores
import Conjectures.Goldbach.BuchstabD1aMultibandL1.DenseControl
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Ordinary

open Finset Filter OC
open scoped Classical
noncomputable section
namespace Wedge717
open Pack

def inside (N : ℕ) := (inputs N).filter fun p => p ∈ ordinary N

theorem inside_sub {N : ℕ} (he : Even N) : inside N ⊆ Multiband.good N := by
  intro p hp
  obtain ⟨hl,ho⟩ := mem_filter.mp hp
  obtain ⟨hpN,hpr,hd,_⟩ := info he hl
  obtain ⟨_,_,r,q,hr,hq,_,heq⟩ := mem_filter.mp ho
  refine mem_filter.mpr ⟨mem_range.mpr hpN,hpr,
    (Nat.coprime_self_sub_left hpN.le).mpr (hpr.coprime_iff_not_dvd.mpr hd),?_⟩
  rw [show N-p = r*q by omega]
  rcases hr with rfl|hr
  · simp [Nat.primeFactorsList_prime hq]
  rw [(Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).length_eq,
    Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hq]
  simp

def penalty (N : ℕ) : ℝ :=
  ∑ c ∈ patterns, (coeff c.2:ℝ) * (targets (c.1-1) c.2 N).card

theorem inside_upper {N : ℕ} (hn : 1 < N) (he : Even N) :
    (∑ p ∈ inputs N, score N (N-p)) ≤
      8 * (inside N).card + 300 * (squareCost N).card + penalty N := by
  refine (sum_le_sum fun _ h => point hn he h).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s:=inputs N) (t:=patterns)]
  refine add_le_add (add_le_add ?_ (sum_cap _ _ (by norm_num))) ?_
  · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact le_rfl
  exact sum_le_sum fun c _ => sum_cap _ _ (Nat.cast_nonneg (coeff c.2))

theorem adaptive_count (cv : Adaptive.Coverage) :
    ∀ᶠ N : ℕ in atTop, Even N →
    (2373979 / 1000000 : ℝ) * theta N ≤ ((Multiband.good N).card : ℝ) := by
  filter_upwards [adaptive_score cv,Pack.Dense.control,square_bound,eventually_gt_atTop 1]
    with N hl hc hs hn he
  have hpos := scale_pos hn
  have hlo := (le_div_iff₀ hpos).mp (hl he)
  have hhi : penalty N ≤ 15.712845 * WangSieve.H N := (div_le_iff₀ hpos).mp (hc he)
  rw [← scale_eq]
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card (inside_sub he)))
  linarith only [hlo,hhi,hs,hpos,inside_upper hn he]
end Wedge717
end
