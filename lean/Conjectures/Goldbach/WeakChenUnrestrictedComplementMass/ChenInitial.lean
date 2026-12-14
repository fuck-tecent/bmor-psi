import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBands
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

/-! Align the initial set with the one in the verified S1 lower bound. -/

namespace ChenMass
open Finset WangSieve
open scoped Classical

theorem initial_survivors {N : ℕ} (hev : Even N) :
    WangSieve.count N ≤ ((picked N (9/100)).card:ℝ) := by
  have hs : WangSieve.count N ≤ ∑ p ∈ range N, if p ∈ picked N (9/100) then (1:ℝ) else 0 := by
    unfold WangSieve.count
    apply sum_le_sum
    intro p hp
    unfold primeFlag
    split
    next hh =>
      obtain ⟨hpi,hs⟩ := hh
      obtain ⟨_,hpr,hnd⟩ := mem_filter.mp hpi
      have hpN := mem_range.mp hp
      have hmem : p ∈ picked N (9/100) := by
        refine mem_filter.mpr ⟨hp,hpr,hnd,?_⟩
        intro q hq hdiv
        have hqn : ¬ q ∣ N := by
          intro hn
          have hd := Nat.dvd_sub hn hdiv
          rw [show N-(N-p) = p by omega] at hd
          exact hnd ((Nat.prime_dvd_prime_iff_eq hq hpr).mp hd ▸ hn)
        have hq2 : 2 < q := lt_of_le_of_ne hq.two_le (by
          rintro rfl
          exact hqn (even_iff_two_dvd.mp hev))
        have hqN : q ≤ N := (Nat.le_of_dvd (by omega) hdiv).trans (Nat.sub_le _ _)
        have hqa : q ∈ allowed N := mem_filter.mpr
          ⟨mem_range.mpr (by omega),hq,hq2,hqn⟩
        exact le_of_not_gt (fun h => hs q hqa h hdiv)
      rw [ite_eq_left hmem]
    next => split <;> norm_num
  rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one] at hs
  exact hs.trans (Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2))

theorem scale_pos {N : ℕ} (hN : 1 < N) : 0 < WangSieve.H N := by
  have hlog := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have hs : 0 < sing N := lt_of_lt_of_le (by norm_num) (sing_half N)
  unfold WangSieve.H
  positivity

end ChenMass
