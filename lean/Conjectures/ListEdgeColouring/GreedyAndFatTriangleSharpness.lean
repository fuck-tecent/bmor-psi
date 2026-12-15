import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

open Finset

theorem Conjectures.ListEdgeColouring.GreedyAndFatTriangleSharpness : (by
  classical
  exact
    (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
      let SetE : Type := Finset E
      let Lists : Type := E → Finset ℕ
      let Color : Type := E → ℕ
      let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
      let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
      let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
      let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
      let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
      let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
      let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
      let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
      (Loop → ∀ (S : SetE) (L : Lists), (∀ e ∈ S, (Link S e).card + 1 ≤ (L e).card) → Sol S L) ∧
      (Loop → ∀ (S : SetE) (d : ℕ) (L : Lists), DegBound S d → (∀ e ∈ S, 2 * d ≤ (L e).card + 1) → Sol S L)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ ends : Fin (3 * m) → Sym2 (Fin 3),
        (∀ e, ¬ (ends e).IsDiag) ∧
        (∀ v : Fin 3, (Finset.univ.filter (fun e => v ∈ ends e)).card ≤ 2 * m) ∧
        ¬ ∃ c : Fin (3 * m) → ℕ,
          (∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) ∧
          (Finset.univ.image c).card ≤ 3 * m - 1)) := by
  classical
  constructor
  · intro V E _ ends
    let adj := fun e f : E => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    have greedy (S : Finset E) (L : E → Finset ℕ)
        (h : ∀ e ∈ S, (S.filter (adj e)).card + 1 ≤ (L e).card) :
        ∃ c : E → ℕ, (∀ e ∈ S, ∀ f ∈ S, adj e f → c e ≠ c f) ∧ ∀ e ∈ S, c e ∈ L e := by
      induction S using Finset.induction_on with
      | empty => exact ⟨fun _ => 0, by simp, by simp⟩
      | @insert e S he ih =>
        obtain ⟨c, hc, hL⟩ := ih fun f hf =>
          le_trans (Nat.add_le_add_right (card_le_card
            (filter_subset_filter (adj f) (subset_insert e S))) 1)
            (h f (mem_insert_of_mem hf))
        have small : ((S.filter (adj e)).image c).card < (L e).card :=
          lt_of_le_of_lt (card_image_le.trans (card_le_card
            (filter_subset_filter (adj e) (subset_insert e S)))) (h e (mem_insert_self e S))
        obtain ⟨k, hk, hfree⟩ := exists_mem_notMem_of_card_lt_card small
        have avoid (f : E) (hf : f ∈ S) (ha : adj e f) : k ≠ c f := by
          intro heq
          exact hfree (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, ha⟩, heq.symm⟩)
        have old (f : E) (hf : f ∈ S) : Function.update c e k f = c f :=
          Function.update_of_ne (show f ≠ e from fun hfe => he (hfe ▸ hf)) k c
        refine ⟨Function.update c e k, ?_, ?_⟩
        · intro f hf0 g hg0 hfg
          rcases mem_insert.mp hf0 with rfl | hf
          · rcases mem_insert.mp hg0 with rfl | hg
            · exact (hfg.1 rfl).elim
            · rw [Function.update_self, old _ hg]
              exact avoid _ hg hfg
          · rcases mem_insert.mp hg0 with rfl | hg
            · rw [old _ hf, Function.update_self]
              obtain ⟨hn, v, hv, hw⟩ := hfg
              exact (avoid _ hf ⟨hn.symm, v, hw, hv⟩).symm
            · rw [old _ hf, old _ hg]
              exact hc f hf g hg hfg
        · intro f hf0
          rcases mem_insert.mp hf0 with rfl | hf
          · rw [Function.update_self]
            exact hk
          · rw [old _ hf]
            exact hL _ hf
    constructor
    · intro _
      exact greedy
    · intro _ S d L hd hL
      apply greedy S L
      intro e he
      obtain ⟨u, v, huv⟩ : ∃ u v, ends e = s(u,v) :=
        Sym2.ind (f := fun z : Sym2 V => ∃ u v, z = s(u,v)) (fun u v => ⟨u,v,rfl⟩) (ends e)
      let star := fun w : V => S.filter (fun f => w ∈ ends f)
      have hu : e ∈ star u := mem_filter.mpr ⟨he, by rw [huv]; exact Sym2.mem_iff.mpr (.inl rfl)⟩
      have hv : e ∈ star v := mem_filter.mpr ⟨he, by rw [huv]; exact Sym2.mem_iff.mpr (.inr rfl)⟩
      have sub : S.filter (adj e) ⊆ (star u).erase e ∪ (star v).erase e := by
        intro f hf
        obtain ⟨hfS, hne, w, hwe, hwf⟩ := mem_filter.mp hf
        rw [huv] at hwe
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact mem_union.mpr (.inl (mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨hfS, hwf⟩⟩))
        · exact mem_union.mpr (.inr (mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨hfS, hwf⟩⟩))
      have h1 := (card_le_card sub).trans (card_union_le _ _)
      have h2 : ((star u).erase e).card + 1 ≤ d := (card_erase_add_one hu).le.trans (hd u)
      have h3 : ((star v).erase e).card + 1 ≤ d := (card_erase_add_one hv).le.trans (hd v)
      have h4 := hL e he
      omega
  · intro m _
    let idx : Fin (3 * m) ≃ Fin 3 × Fin m := finProdFinEquiv.symm
    let pair : Fin 3 → Sym2 (Fin 3) := fun i =>
      if i = 0 then s(1,2) else if i = 1 then s(0,2) else s(0,1)
    have noLoop : ∀ i, ¬ (pair i).IsDiag := by decide
    have isOmitted : ∀ i v, v ∈ pair i → i ≠ v := by decide
    have hit : ∀ i j, ∃ v, v ∈ pair i ∧ v ∈ pair j := by decide
    refine ⟨fun e => pair (idx e).1, fun e => noLoop _, ?_, ?_⟩
    · intro v
      let T := univ.filter (fun e : Fin (3 * m) => v ∈ pair (idx e).1)
      have h : T.image idx ⊆ (univ.erase v) ×ˢ (univ : Finset (Fin m)) := by
        intro y hy
        obtain ⟨e, he, rfl⟩ := mem_image.mp hy
        exact mem_product.mpr ⟨mem_erase.mpr ⟨isOmitted _ _ (mem_filter.mp he).2, mem_univ _⟩,
          mem_univ _⟩
      have hcard := card_le_card h
      rw [card_image_of_injective T idx.injective, card_product, card_erase_of_mem (mem_univ v),
          card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at hcard
      exact hcard
    · rintro ⟨c, hc, hsize⟩
      have inj : Function.Injective c := by
        intro e f hef
        by_contra hne
        exact hc e f hne (hit _ _) hef
      rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at hsize
      omega
