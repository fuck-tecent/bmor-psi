import Conjectures.Goldbach.RefinedChenCount17693.DuetBinsBox
import Conjectures.Goldbach.RefinedChenCount17693.DuetBinsBelt

/-!
# Counting ordered pairs by disjoint cells

SPDX-License-Identifier: Apache-2.0
Only boxes with a middle witness are used. Their full pools are disjoint
subsets of the ordered pool. Summing the exceptional increment separately
therefore charges that increment only to the transition band.
-/
noncomputable section
namespace DuetMass.Bins
open Finset
open ChenMass.Bins (Good denom)
open scoped Classical
variable {k N : ℕ} (h : Good k N) (he : Even N)

theorem cell_card (k N : ℕ) : Fintype.card (Cell k N) ≤ 512*(k+1)^12 := by
  calc
    _ = (chosen k N).card := Fintype.card_coe _
    _ ≤ _ := (card_filter_le _ _).trans (grid_card k)

theorem sum_pool_le {S : Finset (Cell k N)} {T : Finset (ℕ × ℕ)}
    (hT : ∀ i ∈ S, (box h he i).pool ⊆ T) :
    ∑ i ∈ S, ((box h he i).pool.card : ℝ) ≤ (T.card:ℝ) := by
  let f := fun i : Cell k N => (box h he i).pool
  have hd : (S : Set (Cell k N)).PairwiseDisjoint f :=
    fun _ _ _ _ hne => disjoint_boxes h he hne
  have hsub : S.biUnion f ⊆ T := by
    intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    exact hT i hi hv
  have hc := card_le_card hsub
  rw [card_biUnion hd] at hc
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr hc

theorem weighted_pool :
    ∑ i : Cell k N, (box h he i).rate * ((box h he i).pool.card:ℝ) ≤
      709/100 * ((pool N).card:ℝ) + 4/10 * ((belt N).card:ℝ) := by
  let S := (univ : Finset (Cell k N)).filter fun i => (box h he i).belt
  have h₁ := sum_pool_le h he (S := univ) (T := pool N) (fun i _ => box_subset h he i)
  have h₂ := sum_pool_le h he (S := S) (T := belt N) (by
    intro i hi v hv
    exact mem_filter.mpr ⟨box_subset h he i hv,
      box_transition h (box h he i) (mem_filter.mp hi).2 hv⟩)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁
    (by norm_num : (0:ℝ) ≤ 709/100)) (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0:ℝ) ≤ 4/10)))
  unfold S
  rw [mul_sum,mul_sum,sum_filter,← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  unfold DuetBox.Box.rate
  split <;> ring

theorem switched_count :
    ((switched N).card:ℝ) ≤
      (∑ i : Cell k N, ((box h he i).hits.card:ℝ)) +
        (((switched N).filter (fun v => ¬ Middle N (denom k) v)).card:ℝ) := by
  let f := fun i : Cell k N => (box h he i).hits
  have hsub : (switched N).filter (Middle N (denom k)) ⊆ univ.biUnion f := by
    intro v hv
    obtain ⟨hv,hm⟩ := mem_filter.mp hv
    obtain ⟨hv,hp⟩ := mem_filter.mp hv
    obtain ⟨i,hi,hv⟩ := covered h hv hm
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,mem_filter.mpr ⟨hv,hp⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hh := Nat.add_le_add_right hc
    (((switched N).filter (fun v => ¬ Middle N (denom k) v)).card)
  rw [card_filter_add_card_filter_not] at hh
  rw [← Nat.cast_sum,← Nat.cast_add]
  exact Nat.cast_le.mpr hh

end DuetMass.Bins
end
