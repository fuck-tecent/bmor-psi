import Conjectures.Goldbach.Ogp14FirstUnion13.Part5Geometry

open Finset Real Filter
open scoped Classical
noncomputable section
namespace FirstUnion.Seventeen

variable {G : Type} [AddCommGroup G]

/-- Restricting the parameter set can only remove losses at any given prime. -/
lemma safe_subset {T U : Finset ℤ} (hu : U ⊆ T) {Q : ℤ → G} {z : ℕ}
    (hl : safe T Q z) : safe U Q z := by
  have h (l : ℕ) : (losses U Q l).card ≤ (losses T Q l).card :=
    card_le_card (filter_subset_filter _ hu)
  refine ⟨hl.1, fun l h₁ => (h l).trans (hl.2.1 l h₁), ?_⟩
  intro i hi j hj hn
  exact (Nat.add_le_add (h i) (h j)).trans (hl.2.2 i hi j hj hn)

/-- The subset that passed the small-prime tests may depend on the reduction.
    The exceptional event throughout refers only to the original set. -/
theorem survivor [Finite G] (T S : Finset ℤ) (hsub : S ⊆ T) (hS : 13 ≤ S.card)
    (Q : ℤ → G) (z : ℕ) (hs : ∀ l : ℕ, l.Prime → l ≤ z → ∀ t ∈ S, localGen (Q t) l)
    (hl : safe T Q z) : ∃ t ∈ T, ∀ x : G, ∃ a : ℤ, a • Q t = x := by
  obtain ⟨U, hu, hcard⟩ := Finset.exists_subset_card_eq hS
  have hi : U ⊆ T := hu.trans hsub
  obtain ⟨t, ht, gen⟩ := FirstUnion.survivor U hcard Q z
    (fun l hp hle t ht => hs l hp hle t (hu ht)) (safe_subset hi hl)
  exact ⟨t, hi ht, gen⟩

open FirstUnion.Geometry

-- Adapted from Ogp14FirstUnion13.Part5Overlap (overlap_bound).
-- The family of all pairs of subsets is finite for any fixed original T.
theorem overlap_small (P : Fin 6 → E.Point) (hi : Independent P)
    (T : Finset ℤ) (H δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, mass H X (overlap P T X) ≤ δ := by
  let s := T.powerset ×ˢ T.powerset
  have hn : 0 < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show s.Nonempty from ⟨(T,T),by simp [s]⟩)
  let ε := δ / s.card
  have he : 0 < ε := by unfold ε; positivity
  have ht : ∀ᶠ X : ℕ in atTop, ∀ u ∈ s, mass H X (doubleLoss P u.1 u.2 X) ≤ ε :=
    (s.eventually_all).mpr fun u _ => fixed_cost P hi u.1 u.2 H ε he
  filter_upwards [ht] with X hx
  refine le_trans ?_ ((sum_le_card_nsmul _ _ _ hx).trans_eq ?_)
  · simp only [mass,sum_filter]
    rw [sum_comm (s := s)]
    refine sum_le_sum fun p hp => ?_
    have hw := wpos hp
    have hw' (u : Finset ℤ × Finset ℤ) (_ : u ∈ s) :
        0 ≤ if doubleLoss P u.1 u.2 X p then w p else 0 := by split <;> simp [hw]
    split
    · rename_i ho
      obtain ⟨pr,hd,V,hV,l,hl,m,hm,hne,A,hA,B,hB,hr,hv⟩ := ho
      have hu : (A,B) ∈ s := mem_product.mpr ⟨mem_powerset.mpr hA,mem_powerset.mpr hB⟩
      have hb : doubleLoss P A B X p := ⟨pr,hd,V,hV,l,hl,m,hm,hne,hr,hv⟩
      simpa only [ite_eq_left hb] using single_le_sum hw' hu
    · exact sum_nonneg hw'
  · rw [nsmul_eq_mul]
    unfold ε; field_simp

-- Adapted from Ogp14FirstUnion13.Part5Geometry (geometric_bound).
theorem geometric_bound (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (T : Finset ℤ) (H : ℝ) (hH : 0 < H) :
    ∀ᶠ X : ℕ in atTop, mass H X (exceptional P T X) ≤ 0.0011 * H + mass H X (whole P X) := by
  filter_upwards [many_bound H hH,torsion_bound H hH,
    overlap_small P hi T H (0.0001 * H) (by positivity), Geometry.cover P hP T H] with X hm ht ho hc
  have bound : mass H X (exceptional P T X) ≤ mass H X (many X) + mass H X (torsion X) +
      mass H X (overlap P T X) + mass H X (whole P X) := by
    simp only [mass,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have := wpos hp
    specialize hc p hp
    split_ifs <;> first | linarith | tauto
  linarith only [hm,ht,ho,bound]

end FirstUnion.Seventeen
end
