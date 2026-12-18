import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Bound

open Filter Finset
open scoped Classical
noncomputable section
namespace Wedge717

def ordinary (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun p => p.Prime ∧
    ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r*q

def good (N : ℕ) : Finset ℕ :=
  (Ico 2 N).filter fun p => p.Prime ∧
    ∃ r q : ℕ, q.Prime ∧ (r = 1 ∨ r.Prime) ∧
      (r : ℝ) ≤ (q : ℝ) ^ ((1717 / 1000 : ℝ) - 1) ∧ N - p = r * q

theorem partition (N : ℕ) :
    (ordinary N).card ≤ (good N).card + (excluded N).card := by
  suffices ordinary N ⊆ good N ∪ (excluded N).image Prod.fst from
    (card_le_card this).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  intro p hp
  obtain ⟨_,hp,r,q,hr,hq,hrq,he⟩ := mem_filter.mp hp
  have hp₂ := hp.two_le
  have hq₁ := hq.pos
  have hr₁ : 1 ≤ r := hr.elim (fun h => h.ge) Nat.Prime.pos
  have hmul : q ≤ r*q := Nat.le_mul_of_pos_left _ hr₁
  have hpN : p < N := by omega
  rcases le_or_gt (r:ℝ) ((q:ℝ)^β) with h | h
  · refine mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hp₂,hpN⟩,hp,r,q,hq,hr,?_,by omega⟩)
    rwa [show (1717 / 1000 : ℝ) - 1 = β by norm_num [β]]
  have hr' : r.Prime := hr.resolve_left (by
    intro hh
    subst r
    rw [Nat.cast_one] at h
    exact h.not_ge (Real.one_le_rpow (Nat.one_le_cast.mpr hq₁) (by norm_num [β])))
  refine mem_union_right _ (mem_image.mpr ⟨(p,r,q),?_,rfl⟩)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hpN,
    mem_product.mpr ⟨mem_range.mpr (show r < N by omega),mem_range.mpr (show q < N by omega)⟩⟩,
    hp,hr',hq,he.symm,h,hrq⟩

theorem lower_from_ordinary
    (h : ∀ᶠ N : ℕ in atTop, Even N →
      (2257547 / 1000000 : ℝ) * theta N ≤ ((ordinary N).card : ℝ)) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (1071 / 1000000 : ℝ) * theta N ≤ ((good N).card : ℝ) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (h.and upper)
  refine ⟨max 4 n,le_max_left ..,fun N hN he => ?_⟩
  obtain ⟨h₁,h₂⟩ := hn N ((le_max_right ..).trans hN)
  have hc : ((ordinary N).card:ℝ) ≤ ((good N).card:ℝ) + ((excluded N).card:ℝ) := by
    exact_mod_cast partition N
  have ht : 0 < theta N := by rw [← scale_eq]; exact scale_pos (by omega)
  linarith only [h₁ he,h₂ he,hc,ht]

end Wedge717
end
