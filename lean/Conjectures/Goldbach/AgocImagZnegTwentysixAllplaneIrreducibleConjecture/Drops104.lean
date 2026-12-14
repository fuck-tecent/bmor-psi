import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Limit104

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

variable {z a : R}

theorem levels_unblocked (B L : ℝ) (I : Idl) (j : ℕ) :
    levels B L I j ⊆ levels B L 1 j := by
  intro p hp
  simp only [levels,mem_union,mem_biUnion,clean_one] at hp ⊢
  rcases hp with h|⟨k,hk,hp⟩
  · exact Or.inl h
  exact Or.inr ⟨k,hk,(mem_filter.mp hp).1⟩

namespace Stage
variable (S : Stage z B)

def simple (L : ℝ) (j : ℕ) := (S.x L).filter (safe (hit z L) (levels B L 1 j))

def dropP (L : ℝ) (j : ℕ) (p : Idl) :=
  if dual L p then S.guarded L p 0 j ∪ S.guarded L p z j else S.guarded L p 0 j

def dropBin (L : ℝ) (j : ℕ) := (fresh L j).biUnion (S.dropP L j)

theorem start_simple (L : ℝ) : ((S.simple L 250).card:ℝ) = S.remaining L L := by
  rw [simple,levels_init,remaining,survivors]
  congr 2
  ext a
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro _
  exact forall_congr' fun p => forall_congr' fun hp => not_congr (hit_restrict hp z a)

theorem drop_bound (h : S.Sound L) (hj : j ∈ Ico 250 1325) (hp : p ∈ fresh L j) :
    ((S.dropP L j p).card:ℝ) ≤ S.target L * (weight L p * feeR j) := by
  have hr := prime_rich (by linarith [h.fit.window.1]) hj (mem_filter.mp hp).1
  have he : 250 * ell p ≤ ((j:ℝ)+1)*L := by
    linarith only [(mem_band.mp (mem_filter.mp hp).1).2.2]
  have h₁ := S.guard_bound h hr 0 hj he
  rw [dropP,weight]
  split
  · have h₂ := S.guard_bound h hr z hj he
    have hc : ((S.guarded L p 0 j ∪ S.guarded L p z j).card:ℝ) ≤
        ((S.guarded L p 0 j).card:ℝ) + (S.guarded L p z j).card := by
      exact_mod_cast card_union_le (S.guarded L p 0 j) (S.guarded L p z j)
    rw [g]
    linarith only [h₁,h₂,hc]
  exact h₁

theorem bin_bound (h : S.Sound L) (hj : j ∈ Ico 250 1325) :
    ((S.dropBin L j).card:ℝ) ≤ S.target L * (highR j * feeR j) := by
  have hu : ((S.dropBin L j).card:ℝ) ≤ ∑ p ∈ fresh L j, ((S.dropP L j p).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  have ht := hu.trans (sum_le_sum fun _ hp => S.drop_bound h hj hp)
  rw [← mul_sum,← sum_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h.counts.upper j hj) (fee_nonneg j)) (S.target_pos h.fit).le)

theorem into_guard {k : ℕ} (ha : a ∈ S.simple L k) (hj : j ≤ k) {c : R}
    (he : red I a = red I c) : a ∈ S.guarded L I c j := by
  obtain ⟨hx,hs⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,he⟩,fun p hp =>
    hs p (levels_le hj (levels_unblocked B L I j hp))⟩

theorem simple_step (hj : 250 ≤ j) :
    S.simple L j ⊆ S.simple L (j+1) ∪ S.dropBin L j := by
  intro a ha
  obtain ⟨hx,hs⟩ := mem_filter.mp ha
  by_cases hh : ∀ p ∈ fresh L j, ¬hit z L p a
  · refine mem_union_left _ (mem_filter.mpr ⟨hx,?_⟩)
    rw [levels_succ _ _ _ hj,clean_one]
    exact fun p hp => (mem_union.mp hp).elim (hs p) (hh p)
  push Not at hh
  obtain ⟨p,hp,hp'⟩ := hh
  refine mem_union_right _ (mem_biUnion.mpr ⟨p,hp,?_⟩)
  rw [dropP]
  rcases hp' with he|⟨hd,he⟩
  · have hm : a ∈ S.guarded L p 0 j := S.into_guard ha le_rfl (by rw [map_zero];exact he)
    split
    · exact mem_union_left _ hm
    exact hm
  rw [ite_eq_left hd]
  exact mem_union_right _ (S.into_guard ha le_rfl he)

theorem simple_loss (h : S.Sound L) (hj : j ∈ Ico 250 1325) :
    ((S.simple L j).card:ℝ) - (S.simple L (j+1)).card ≤ S.target L * (highR j * feeR j) := by
  have hh := (card_le_card (S.simple_step (L := L) (mem_Ico.mp hj).1)).trans (card_union_le _ _)
  have he : ((S.simple L j).card:ℝ) ≤ ((S.simple L (j+1)).card:ℝ) + (S.dropBin L j).card := by
    exact_mod_cast hh
  linarith only [he,S.bin_bound h hj]

theorem simple_lower (h : S.Sound L) (he : 9974/10000 * S.target L ≤ S.remaining L L) :
    19965/100000 * S.target L ≤ ((S.simple L 1325).card:ℝ) := by
  have hu := sum_le_sum (s := Ico 250 1325) (fun _ hj => S.simple_loss h hj)
  have hsum := sum_Ico_sub (fun i => ((S.simple L i).card:ℝ)) (by decide : (250:ℕ) ≤ 1325)
  rw [sum_sub_distrib,← mul_sum] at hu
  rw [sum_sub_distrib,S.start_simple] at hsum
  have hb := mul_le_mul_of_nonneg_left first_sum (S.target_pos h.fit).le
  linarith only [he,hu,hb,hsum]

end Stage

end Disc104.Fine
end
