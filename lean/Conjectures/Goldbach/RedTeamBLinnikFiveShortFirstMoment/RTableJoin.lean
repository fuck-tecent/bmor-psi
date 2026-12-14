import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTableHarmonic
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrderTable
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTableConfirm
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTableHeadBound

/-! Short-shift estimates adapted from BlueLinnikSubpowerTripleVariance.TableJoin
(Goldbach-Proofs, d602db3e9). -/

/- AliasOrderSection4 -/
section

/-! A block of the coprimality test for omitted orders. -/

namespace GBLin.Alias.OrderData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem test4 : sectionTest residual 4 := by
  apply section_of_fast
  decide +kernel

end GBLin.Alias.OrderData

end

/- AliasOrderJoin -/
section

/-! Exact membership in the order table, and the resulting two-sided bound. -/

namespace GBLin.Alias
namespace OrderData

theorem verified : Verified := by
  refine verify_of_split checked cache residual listed_or_residual ?_
  intro i hi
  interval_cases i
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4

theorem bucket_nodup {k : ℕ} (hk : 0 < k) (h : k ≤ 150000) : (bucket k).Nodup :=
  verified.nodup hk h

theorem mem_bucket {k p : ℕ} (hk : 0 < k) (h : k ≤ 150000) :
    p ∈ bucket k ↔ p ∈ knownPrimes ∧ tailOrder p = k :=
  verified.mem hk h

theorem flat_nodup {n : ℕ} (hn : 0 < n) (h : n ≤ 150000) :
    ((divs n).flatMap bucket).Nodup :=
  verified.flat_nodup hn h

theorem flat_eq {n : ℕ} (hn : 0 < n) (h : n ≤ 150000) :
    ((divs n).flatMap bucket).toFinset = knownPrimes.filter (fun p => tailOrder p ∣ n) :=
  verified.flat_eq hn h

end OrderData

theorem J_bounds {n : ℕ} (hn : 0 < n) (h : n ≤ 150000) :
    (Jlo n : ℝ)/10^18 ≤ J n ∧ J n ≤ (Jhi n : ℝ)/10^18 :=
  OrderData.verified.J_bounds hn h

end GBLin.Alias

end

/- AliasHead -/
section

/-!
At exact order n the primitive moment is at most the full moment.
Only the shorter initial interval needs the sharper Euler product.
-/
noncomputable section
open Finset
namespace GBLin.Alias

private theorem exact_le_A (n : ℕ) : KHead.exactMass n ≤ A n / n := by
  rw [KHead.exactMass,A, Finset.sum_div]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  have h := AliasPack.prim_bound (mem_knownQ.mp hq).1 (h:=tailOrder q) rfl 0
  rw [he,zero_add,pow_zero,mul_one] at h
  rw [tailMoment,tailWeight,div_right_comm (q:ℝ)]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem k11_head : (∑ n ∈ Icc 1 10000, KHead.exactMass n) ≤ 1.278490 := by
  refine KHead.k11_head_of ?_ KHead.total_rows
  intro n hn h
  exact ⟨OrderData.flat_nodup hn h,OrderData.flat_eq hn h⟩

theorem k11_known_of_middle
    (hm : (∑ n ∈ Icc 10001 150000, A n / (n:ℝ)) ≤ 0.000138)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, tailOrder q ≤ 150000) (hk : ∀ q ∈ S, tailKnown q) :
    (∑ q ∈ S, tailMoment q 1) ≤ 1.27863 := by
  have hmap (q : ℕ) (hq : q ∈ S) : tailOrder q ∈ Icc 1 150000 :=
    mem_Icc.mpr ⟨tailOrder_pos (hS q hq).1,ht q hq⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ n ∈ Icc 1 150000, KHead.exactMass n := by
      refine sum_le_sum fun n _ => sum_le_sum_of_subset_of_nonneg ?_
        (fun q _ _ => tailMoment_nonneg q 1)
      intro q hq
      obtain ⟨hq,he⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_knownQ.mpr ⟨(hS q hq).1,(hS q hq).2,hk q hq⟩,he⟩
    _ = (∑ n ∈ Icc 1 10000, KHead.exactMass n) +
        (∑ n ∈ Icc 10001 150000, KHead.exactMass n) := by
      have he : Icc 1 150000 = Icc 1 10000 ∪ Icc 10001 (150000:ℕ) := by
        ext
        simp only [mem_Icc,mem_union]
        omega
      rw [he,sum_union (by
        rw [disjoint_left]
        intro x hx hx'
        have := (mem_Icc.mp hx).2
        have := (mem_Icc.mp hx').1
        omega)]
    _ ≤ _ := (add_le_add k11_head ((sum_le_sum (fun n _ => exact_le_A n)).trans hm)).trans
      (by norm_num)

end GBLin.Alias

end

end
