import Conjectures.Erdos.P838.PosetProduct

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α β : Type*}

private def precedingMass (s : Finset α) (k a : α → ℝ) (i : α) : ℝ :=
  ∑ j ∈ s.filter (fun j => k j < k i), a j

private theorem prefix_characterized {s : Finset α} {k a l : α → ℝ}
    (hk : Set.InjOn k (s : Set α)) (ha : ∀ i ∈ s, 0 < a i)
    (hl : ∀ i ∈ s, 0 ≤ l i ∧ l i + a i ≤ 1)
    (hord : ∀ i ∈ s, ∀ j ∈ s, k i < k j → l i + a i ≤ l j)
    {i : α} (hi : i ∈ s) :
    precedingMass s k a i ≤ l i ∧ l i ≤ precedingMass s k a i + (1 - ∑ j ∈ s, a j) := by
  let L := s.filter (fun j => k j < k i)
  let U := s.filter (fun j => k i < k j)
  have hpack (C : Finset α) (hC : C ⊆ s) {b e : ℝ} (hbe : b ≤ e)
      (hb : ∀ j ∈ C, b ≤ l j ∧ l j + a j ≤ e) : ∑ j ∈ C, a j ≤ e - b := by
    have hsep : (C : Set α).Pairwise (fun i j => l i + a i ≤ l j ∨ l j + a j ≤ l i) := by
      intro x hx y hy hxy
      rcases lt_or_gt_of_ne (fun hn => hxy (hk (hC hx) (hC hy) hn)) with hlt | hgt
      · exact Or.inl (hord x (hC hx) y (hC hy) hlt)
      · exact Or.inr (hord y (hC hy) x (hC hx) hgt)
    exact (packed_intervals (fun x hx => ha x (hC hx)) hsep hbe hb).1
  have hL := hpack L (Finset.filter_subset _ _) (hl i hi).1 (fun j hj =>
    ⟨(hl j (Finset.mem_filter.mp hj).1).1, hord j (Finset.mem_filter.mp hj).1 i hi (Finset.mem_filter.mp hj).2⟩)
  have hU := hpack U (Finset.filter_subset _ _) (hl i hi).2 (fun j hj =>
    ⟨hord i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2, (hl j (Finset.mem_filter.mp hj).1).2⟩)
  have hsplit : s.erase i = L ∪ U := by
    ext j
    simp only [L, U, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      rcases lt_or_gt_of_ne (fun he => hj.1 (hk hj.2 hi he)) with hlt | hgt
      · exact Or.inl ⟨hj.2, hlt⟩
      · exact Or.inr ⟨hj.2, hgt⟩
    · rintro (⟨hs, hlt⟩ | ⟨hs, hlt⟩)
      · exact ⟨fun he => lt_irrefl _ (he ▸ hlt), hs⟩
      · exact ⟨fun he => lt_irrefl _ (he ▸ hlt), hs⟩
  have hdis : Disjoint L U := Finset.disjoint_left.mpr fun j hj hj' =>
    lt_asymm (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj').2
  have hsum := Finset.sum_erase_add s a hi
  rw [hsplit, Finset.sum_union hdis] at hsum
  change (∑ j ∈ L, a j) ≤ l i ∧ l i ≤ (∑ j ∈ L, a j) + (1 - ∑ j ∈ s, a j)
  exact ⟨by linarith, by linarith⟩

theorem interval_discrepancy {s : Finset α} {k p q l r : α → ℝ}
    (hk : Set.InjOn k (s : Set α)) (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hl : ∀ i ∈ s, 0 ≤ l i ∧ l i + p i ≤ 1) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i + q i ≤ 1)
    (hlord : ∀ i ∈ s, ∀ j ∈ s, k i < k j → l i + p i ≤ l j)
    (hrord : ∀ i ∈ s, ∀ j ∈ s, k i < k j → r i + q i ≤ r j)
    (hpt : ∑ i ∈ s, p i = 1) {i : α} (hi : i ∈ s) :
    |l i - r i| ≤ (∑ j ∈ s, |p j - q j|) + (1 - ∑ j ∈ s, q j) ∧
    |(l i + p i) - (r i + q i)| ≤ (∑ j ∈ s, |p j - q j|) + (1 - ∑ j ∈ s, q j) := by
  obtain ⟨h₁, h₂⟩ := prefix_characterized hk hp hl hlord hi
  obtain ⟨h₃, h₄⟩ := prefix_characterized hk hq hr hrord hi
  rw [hpt] at h₂
  have he : l i = precedingMass s k p i := le_antisymm (by linarith) h₁
  have hδ : 0 ≤ 1 - ∑ j ∈ s, q j := by linarith
  have hbound (C : Finset α) (hC : C ⊆ s) : |(∑ j ∈ C, p j) - (∑ j ∈ C, q j)| ≤ ∑ j ∈ s, |p j - q j| := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hC (fun j _ _ => abs_nonneg _))
  have hleft := hbound (s.filter (fun j => k j < k i)) (Finset.filter_subset _ _)
  change |precedingMass s k p i - precedingMass s k q i| ≤ _ at hleft
  have hn : i ∉ s.filter (fun j => k j < k i) := by simp
  have hright := hbound (insert i (s.filter (fun j => k j < k i)))
    (Finset.insert_subset hi (Finset.filter_subset _ _))
  rw [Finset.sum_insert hn, Finset.sum_insert hn] at hright
  change |(p i + precedingMass s k p i) - (q i + precedingMass s k q i)| ≤ _ at hright
  rw [he]
  constructor
  · rw [abs_le]
    obtain ⟨hleft₁, hleft₂⟩ := abs_le.mp hleft
    constructor <;> linarith
  · rw [abs_le]
    obtain ⟨hright₁, hright₂⟩ := abs_le.mp hright
    constructor <;> linarith

end Erdos838.Poset
