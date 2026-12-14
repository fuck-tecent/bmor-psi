import Mathlib

theorem Conjectures.ListEdgeColouring.ClassOmissions : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Ord : SetE → ℕ → Color → Prop := fun S k c => Proper S c ∧ (S.image c).card = k
    let Cut : SetE → ℕ → Lists → Prop := fun S k L => ∀ T ⊆ S, ∀ j, 0 < j → j ≤ k → Plain (S \ T) (k-j) → ∀ c, Fits T L c → j < (T.image c).card
    let Omit : SetE → ℕ → Lists → Prop := fun S k L => ∀ c, Ord S k c → ∀ i ∈ S.image c, ∀ a : ℕ, ∃ e ∈ Class S c i, a ∉ L e
    (∀ S k L, Cut S k L → Omit S k L)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Plain Class Ord Cut Omit S k L cut c ord i hi a
  have residual (c : Color) (hp : Proper S c) (hc : (S.image c).card ≤ k)
      (i : ℕ) (hi : i ∈ S.image c) :
      Plain (S \ S.filter (fun x => c x = i)) (k-1) := by
    let D := S.filter (fun x => c x = i)
    have sub : (S \ D).image c ⊆ (S.image c).erase i := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hxs,hxD⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hxD (Finset.mem_filter.mpr ⟨hxs,h⟩),
        Finset.mem_image.mpr ⟨x,hxs,rfl⟩⟩
    refine ⟨c, fun x hx y hy => hp x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1, ?_⟩
    exact le_trans (Finset.card_le_card sub)
      (by rw [Finset.card_erase_of_mem hi]; exact Nat.sub_le_sub_right hc 1)
  by_contra! hall
  have kpos : 1 ≤ k := by rw [← ord.2]; exact Finset.card_pos.mpr ⟨i,hi⟩
  have fit : Fits (Class S c i) L (fun _ => a) := by
    refine ⟨?_, hall⟩
    intro x hx y hy hxy
    obtain ⟨hxs,hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys,hyi⟩ := Finset.mem_filter.mp hy
    exact (ord.1 x hxs y hys hxy (hxi.trans hyi.symm)).elim
  have gap := cut (Class S c i) (Finset.filter_subset _ _) 1 (by decide) kpos
    (residual c ord.1 ord.2.le i hi) _ fit
  have sub : (Class S c i).image (fun _ => a) ⊆ {a} := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_singleton_self _
  exact (Nat.not_le_of_lt gap) (by simpa only [Finset.card_singleton] using Finset.card_le_card sub)

