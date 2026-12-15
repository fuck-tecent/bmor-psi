import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card

theorem Conjectures.ListEdgeColouring.ReverseBfsListColouring : (by
  classical
  exact ∀ (W : Type) [Fintype W] (G : W → W → Prop),
    (∀ x, ¬ G x x) →
    (∀ x y, G x y → G y x) →
    let Reach : Finset W → W → W → Prop := fun U =>
      Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ G x y)
    let Conn : Finset W → Prop := fun U => ∀ x ∈ U, ∀ y ∈ U, Reach U x y
    let Deg : Finset W → W → ℕ := fun U x => (U.filter (G x)).card
    ∀ (S : Finset W) (L : W → Finset ℕ),
      Conn S →
      (∀ x ∈ S, Deg S x ≤ (L x).card) →
      (∃ r ∈ S, Deg S r < (L r).card) →
      ∃ c : W → ℕ, (∀ x ∈ S, ∀ y ∈ S, G x y → c x ≠ c y) ∧ ∀ x ∈ S, c x ∈ L x) := by
  classical
  intro W _ G hir hs Reach Conn Deg S L hconn hdeg hroot
  obtain ⟨r,hr,hrd⟩ := hroot
  -- In a subset with no slack every original neighbour would remain inside.
  have slack : ∀ T : Finset W, T ⊆ S → T.Nonempty → ∃ v ∈ T, Deg T v < (L v).card := by
    intro T hT hne
    by_contra hn
    have closed : ∀ x ∈ T, ∀ y ∈ S, G x y → y ∈ T := by
      intro x hx y hy he
      by_contra hny
      have hlt : T.filter (G x) ⊂ S.filter (G x) := by
        refine ⟨Finset.filter_subset_filter _ hT, ?_⟩
        exact fun h => hny (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hy,he⟩))).1
      exact hn ⟨x,hx,Nat.lt_of_lt_of_le (Finset.card_lt_card hlt) (hdeg x (hT hx))⟩
    obtain ⟨x,hx⟩ := hne
    have inside : ∀ y, Reach S x y → y ∈ T := by
      intro y h
      induction h with
      | refl => exact hx
      | tail _ e ih => exact closed _ ih _ e.2.1 e.2.2
    exact hn ⟨r,inside r (hconn x (hT hx) r hr),
      Nat.lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter (G r) hT)) hrd⟩
  have aux : ∀ T : Finset W, T ⊆ S →
      ∃ c : W → ℕ, (∀ x ∈ T, ∀ y ∈ T, G x y → c x ≠ c y) ∧ ∀ x ∈ T, c x ∈ L x := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hT
      by_cases ht : T.Nonempty
      · obtain ⟨v,hv,hlt⟩ := slack T hT ht
        obtain ⟨c,hc,hf⟩ := ih _ (Finset.erase_ssubset hv) ((Finset.erase_subset v T).trans hT)
        obtain ⟨a,ha,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show ((T.filter (G v)).image c).card < (L v).card from
            Nat.lt_of_le_of_lt Finset.card_image_le hlt)
        have diff : ∀ u ∈ T, G v u → a ≠ c u := by
          intro u hu he h
          exact hm (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,he⟩,h.symm⟩)
        refine ⟨fun u => if u = v then a else c u, ?_, ?_⟩
        · intro x hx y hy e
          dsimp only
          by_cases h : x = v
          · subst x
            have hn : y ≠ v := by rintro rfl; exact hir _ e
            rw [ite_eq_left rfl,ite_eq_right hn]
            exact diff y hy e
          · rw [ite_eq_right h]
            by_cases h' : y = v
            · subst y
              rw [ite_eq_left rfl]
              exact (diff x hx (hs x v e)).symm
            · rw [ite_eq_right h']
              exact hc x (Finset.mem_erase.mpr ⟨h,hx⟩) y (Finset.mem_erase.mpr ⟨h',hy⟩) e
        · intro x hx
          dsimp only
          by_cases h : x = v
          · subst x
            rw [ite_eq_left rfl]
            exact ha
          · rw [ite_eq_right h]
            exact hf x (Finset.mem_erase.mpr ⟨h,hx⟩)
      · exact ⟨fun _ => 0,fun x hx => (ht ⟨x,hx⟩).elim,fun x hx => (ht ⟨x,hx⟩).elim⟩
  exact aux S (fun _ h => h)
