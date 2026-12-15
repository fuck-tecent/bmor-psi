import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

open Finset

theorem Conjectures.ListEdgeColouring.GaleShapleyLineKernel : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Match : SetE → Prop := fun D => ∀ e ∈ D, ∀ f ∈ D, ¬ Adj e f
    (Loop → ∀ (S : SetE) (p : V → Bool) (c : Color),
      (∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v) →
      Proper S c →
      let Dir : E → E → Prop := fun e f =>
        e ≠ f ∧
        ((∃ u, u ∈ ends e ∧ u ∈ ends f ∧ p u = true ∧ c e < c f) ∨
         (∃ v, v ∈ ends e ∧ v ∈ ends f ∧ p v = false ∧ c f < c e))
      (∀ U ⊆ S, U.Nonempty → ∃ K ⊆ U, Match K ∧ ∀ e ∈ U \ K, ∃ f ∈ K, Dir e f) ∧
      (∀ e ∈ S, (S.filter (fun f => Dir e f)).card + 1 ≤ (S.image c).card))) := by
  classical
  intro V E _ ends SetE Color Loop Adj Proper Match _ S p c hbi hpr Dir
  have uniqueSide {e : E} (he : e ∈ S) {u v : V}
      (hu : u ∈ ends e) (hv : v ∈ ends e) (h : p u = p v) : u = v := by
    by_contra hne
    exact hbi e he u hu v hv hne h
  let left : E → E → Prop := fun e f =>
    ∃ u, u ∈ ends e ∧ u ∈ ends f ∧ p u = true ∧ c e < c f
  let right : E → E → Prop := fun e f =>
    ∃ v, v ∈ ends e ∧ v ∈ ends f ∧ p v = false ∧ c f < c e
  have orient {e f : E} (h : left e f ∨ right e f) : Dir e f := by
    refine ⟨?_,h⟩
    intro he
    subst f
    rcases h with ⟨_,_,_,_,hlt⟩|⟨_,_,_,_,hlt⟩ <;> exact (lt_irrefl _) hlt
  constructor
  · intro U hUS _
    let beaten : Finset E → E → Prop := fun X f => ∃ g ∈ X, right f g
    let valid : Finset E → Prop := fun X => ∀ e ∈ X, ∀ f ∈ U, left e f → beaten X f
    let candidates := U.powerset.filter valid
    have hn : candidates.Nonempty := by
      refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
      intro e he
      exact (notMem_empty e he).elim
    obtain ⟨X,hX,hmax⟩ := candidates.exists_max_image card hn
    obtain ⟨hx,hval⟩ := mem_filter.mp hX
    have hxu : X ⊆ U := mem_powerset.mp hx
    have addProposal {e : E} (he : e ∈ U) (h : ∀ f ∈ U, left e f → beaten X f) :
        e ∈ X := by
      by_contra hne
      have hi : insert e X ∈ candidates := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hxu),?_⟩
        intro i hi f hf hif
        have hb : beaten X f := by
          rcases mem_insert.mp hi with rfl|hx'
          · exact h f hf hif
          · exact hval i hx' f hf hif
        obtain ⟨g,hg,hfg⟩ := hb
        exact ⟨g,mem_insert_of_mem hg,hfg⟩
      have hh := hmax _ hi
      rw [card_insert_of_notMem hne] at hh
      omega
    let K := X.filter fun e => ¬beaten X e
    have hku : K ⊆ U := fun e he => hxu (mem_filter.mp he).1
    refine ⟨K,hku,?_,?_⟩
    · intro e he f hf hadj
      obtain ⟨hex,hbe⟩ := mem_filter.mp he
      obtain ⟨hfx,hbf⟩ := mem_filter.mp hf
      have heu := hku he
      have hfu := hku hf
      have hne := hpr e (hUS heu) f (hUS hfu) hadj
      obtain ⟨_,u,hue,huf⟩ := hadj
      cases hu : p u with
      | false =>
        rcases lt_or_gt_of_ne hne with hlt|hlt
        · exact hbf ⟨e,hex,u,huf,hue,hu,hlt⟩
        · exact hbe ⟨f,hfx,u,hue,huf,hu,hlt⟩
      | true =>
        rcases lt_or_gt_of_ne hne with hlt|hlt
        · exact hbf (hval e hex f hfu ⟨u,hue,huf,hu,hlt⟩)
        · exact hbe (hval f hfx e heu ⟨u,huf,hue,hu,hlt⟩)
    · intro e he
      obtain ⟨heu,hne⟩ := mem_sdiff.mp he
      by_cases hb : beaten X e
      · let better := X.filter (right e)
        obtain ⟨f,hf,hmin⟩ := better.exists_min_image c (by
          obtain ⟨g,hg,heg⟩ := hb
          exact ⟨g,mem_filter.mpr ⟨hg,heg⟩⟩)
        obtain ⟨hfx,hef⟩ := mem_filter.mp hf
        refine ⟨f,mem_filter.mpr ⟨hfx,?_⟩,orient (Or.inr hef)⟩
        obtain ⟨u,hue,huf,hu,hlt⟩ := hef
        rintro ⟨g,hg,v,hvf,hvg,hv,hlt'⟩
        have huv := uniqueSide (hUS (hxu hfx)) huf hvf (hu.trans hv.symm)
        subst v
        exact hlt'.not_ge (hmin g (mem_filter.mpr ⟨hg,u,hue,hvg,hu,lt_trans hlt' hlt⟩))
      · let available := U.filter fun f => left e f ∧ ¬beaten X f
        have hne' : available.Nonempty := by
          by_contra hem
          refine hne (mem_filter.mpr ⟨addProposal heu ?_,hb⟩)
          intro f hf hef
          by_contra hbf
          exact hem ⟨f,mem_filter.mpr ⟨hf,hef,hbf⟩⟩
        obtain ⟨f,hf,hmax'⟩ := available.exists_max_image c hne'
        obtain ⟨hfu,hef,hbf⟩ := mem_filter.mp hf
        refine ⟨f,mem_filter.mpr ⟨addProposal hfu ?_,hbf⟩,orient (Or.inl hef)⟩
        obtain ⟨u,hue,huf,hu,hlt⟩ := hef
        rintro g hg ⟨v,hvf,hvg,hv,hlt'⟩
        have huv := uniqueSide (hUS hfu) huf hvf (hu.trans hv.symm)
        subst v
        by_contra hbg
        exact hlt'.not_ge (hmax' g (mem_filter.mpr ⟨hg,⟨u,hue,hvg,hu,lt_trans hlt hlt'⟩,hbg⟩))
  · intro e he
    let out := S.filter (fun f => Dir e f)
    have hno : e ∉ out := fun h => (mem_filter.mp h).2.1 rfl
    have hs : insert e out ⊆ S := insert_subset he (filter_subset _ _)
    have diff {f : E} (hf : f ∈ out) : c e ≠ c f := by
      obtain ⟨_,_,hd⟩ := mem_filter.mp hf
      rcases hd with ⟨_,_,_,_,hl⟩|⟨_,_,_,_,hl⟩
      · exact hl.ne
      · exact hl.ne'
    have hinj : Set.InjOn c ↑(insert e out) := by
      intro f hf g hg heq
      rcases mem_insert.mp hf with rfl|hf
      · rcases mem_insert.mp hg with rfl|hg
        · rfl
        · exact (diff hg heq).elim
      rcases mem_insert.mp hg with rfl|hg
      · exact (diff hf heq.symm).elim
      obtain ⟨hfs,_,hdf⟩ := mem_filter.mp hf
      obtain ⟨hgs,_,hdg⟩ := mem_filter.mp hg
      by_contra hfg
      refine hpr f hfs g hgs ⟨hfg,?_⟩ heq
      rcases hdf with ⟨u,hue,huf,hu,hlt⟩|⟨u,hue,huf,hu,hlt⟩ <;>
        rcases hdg with ⟨v,hve,hvg,hv,hlt'⟩|⟨v,hve,hvg,hv,hlt'⟩
      · have huv := uniqueSide he hue hve (hu.trans hv.symm)
        subst v
        exact ⟨u,huf,hvg⟩
      · exact (hlt.not_ge (heq ▸ hlt'.le)).elim
      · exact (hlt'.not_ge (heq ▸ hlt.le)).elim
      · have huv := uniqueSide he hue hve (hu.trans hv.symm)
        subst v
        exact ⟨u,huf,hvg⟩
    rw [← card_insert_of_notMem hno]
    exact card_le_card_of_injOn c (fun f hf => mem_image_of_mem _ (hs hf)) hinj
