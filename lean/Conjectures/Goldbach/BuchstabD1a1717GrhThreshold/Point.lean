import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Classify

open Finset OC
open scoped Classical
noncomputable section
namespace Wedge717
open Pack

def surcharge (N p : ℕ) (c : ℕ × List ℕ) : ℝ :=
  if p ∈ targets (c.1-1) c.2 N then coeff c.2 else 0

theorem surcharge_nn (N p : ℕ) (c : ℕ × List ℕ) : 0 ≤ surcharge N p c := by
  unfold surcharge
  split <;> positivity

set_option maxHeartbeats 1500000 in
theorem point {N p : ℕ} (hN : 1 < N) (he : Even N) (hp : p ∈ inputs N) :
    score N (N-p) ≤ (if p ∈ ordinary N then (8:ℝ) else 0) +
      (if p ∈ squareCost N then (300:ℝ) else 0) + ∑ c ∈ patterns, surcharge N p c := by
  obtain ⟨hpN,hpr,_,hr⟩ := info he hp
  have hm0 : 0 < N-p := by omega
  have hlen := rank_bound hN hm0 (Nat.sub_le N p) hr
  have ho : 0 ≤ (if p ∈ ordinary N then (8:ℝ) else 0) := by split <;> norm_num
  have hz := sum_nonneg (s:=patterns) (fun c _ => surcharge_nn N p c)
  by_cases hs : p ∈ squareCost N
  · have hl := high_score hN hm0 (Nat.sub_le N p) hr
    rw [ite_eq_left hs]
    linarith only [hl,ho,hz]
  rw [ite_eq_right hs,add_zero]
  have ha := regular he hp hs
  obtain ⟨e,hv⟩ := classes hN hm0 ha.2.2.2.1 hr
  have hsum := occ_sum N (N-p)
  by_cases ht : (N-p).primeFactorsList.length ≤ 2
  · rw [ite_eq_left (ordinary_of_short hpN hpr ha.2.2.1 ht)]
    refine (poly_low ?_).trans (le_add_of_nonneg_right hz)
    rw [hv] at hsum
    simp only [List.sum_cons,List.sum_nil] at hsum
    omega
  let c := ((N-p).primeFactorsList.length,occupation N (N-p))
  have hc : c ∈ patterns := List.mem_toFinset.mpr ((enumeration.1 _ _).mpr
    ⟨by omega,hlen,by rw [hv]; rfl,hsum⟩)
  have hmem : p ∈ targets (c.1-1) c.2 N := by
    refine mem_filter.mpr ⟨mem_range.mpr hpN,ha,?_⟩
    simp only [c,Nat.sub_add_cancel (show 1 ≤ (N-p).primeFactorsList.length by omega)]
  refine le_trans ?_ (le_add_of_nonneg_left ho)
  refine le_trans ?_ (single_le_sum (f:=surcharge N p) (fun i _ => surcharge_nn N p i) hc)
  rw [surcharge,ite_eq_left hmem]
  change score N (N-p) ≤ (coeff (occupation N (N-p)):ℝ)
  rw [hv]
  exact poly_cost _ _ _ _ _

end Wedge717
end
