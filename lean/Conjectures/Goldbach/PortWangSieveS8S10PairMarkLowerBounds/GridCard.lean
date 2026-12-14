import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridTarget

/-! Cardinalities of diagonal and separated ordered mark-pair sets.
The diagonal pair map adapts PortWangSieveSbbSameBandPairLowerPremise.Point (#3110). -/

open Finset

namespace PM.Grid

theorem card_same (N m : ℕ) (a b : ℝ) :
    (ordered N m a b a b).card = ((interval N m a b).powersetCard 2).card := by
  refine card_bij (fun z _ => ({z.1, z.2} : Finset ℕ)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hprod, hlt⟩ := mem_filter.mp hz
    obtain ⟨h1, h2⟩ := mem_product.mp hprod
    refine mem_powersetCard.mpr ⟨?_, card_pair hlt.ne⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact h1
    · rw [mem_singleton.mp hx]
      exact h2
  · intro x hx y hy hxy
    have hxlt : x.1 < x.2 := (mem_filter.mp hx).2
    have hylt : y.1 < y.2 := (mem_filter.mp hy).2
    have h1 : x.1 ∈ ({y.1, y.2} : Finset ℕ) := by rw [← hxy]; simp
    have h2 : x.2 ∈ ({y.1, y.2} : Finset ℕ) := by rw [← hxy]; simp
    simp only [mem_insert, mem_singleton] at h1 h2
    exact Prod.ext (by omega) (by omega)
  · intro s hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hcard
    have hu : u ∈ interval N m a b := hsub (mem_insert_self u {v})
    have hv : v ∈ interval N m a b := hsub (mem_insert_of_mem (mem_singleton_self v))
    rcases lt_or_gt_of_ne huv with hlt | hlt
    · exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hlt⟩, rfl⟩
    · exact ⟨(v, u), mem_filter.mpr ⟨mem_product.mpr ⟨hv, hu⟩, hlt⟩, pair_comm v u⟩

theorem card_sep (N m : ℕ) (a b c : ℝ) :
    (ordered N m a b b c).card = (interval N m b c ×ˢ interval N m a b).card := by
  have h : ordered N m a b b c = interval N m a b ×ˢ interval N m b c := by
    refine filter_true_of_mem fun z hz => ?_
    obtain ⟨h1, h2⟩ := mem_product.mp hz
    have hlt : (z.1 : ℝ) < (N : ℝ) ^ b := (mem_filter.mp h1).2.2
    have hle : (N : ℝ) ^ b ≤ (z.2 : ℝ) := (mem_filter.mp h2).2.1
    exact Nat.cast_lt.mp (lt_of_lt_of_le hlt hle)
  rw [h, card_product, card_product, Nat.mul_comm]

end PM.Grid
