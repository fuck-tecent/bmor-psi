import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

theorem Conjectures.ListEdgeColouring.KernelPerfectListLemma : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Match : SetE → Prop := fun D => ∀ e ∈ D, ∀ f ∈ D, ¬ Adj e f
    ∀ (S : SetE) (Dir : E → E → Prop) (L : Lists),
      (∀ U ⊆ S, U.Nonempty → ∃ K ⊆ U, Match K ∧ ∀ e ∈ U \ K, ∃ f ∈ K, Dir e f) →
      (∀ e ∈ S, (S.filter (fun f => Dir e f)).card + 1 ≤ (L e).card) →
      Sol S L) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Match S Dir L hker hdeg
  have aux : ∀ T : Finset E, T ⊆ S → ∀ R : E → Finset ℕ,
      (∀ e ∈ T, (T.filter (fun f => Dir e f)).card + 1 ≤ (R e).card) → Sol T R := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hT R h
      by_cases ht : T.Nonempty
      · obtain ⟨a,ha⟩ := ht
        obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (R a).card from
          Nat.lt_of_succ_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (h a ha)))
        let U := T.filter (fun e => x ∈ R e)
        have hu : U ⊆ T := Finset.filter_subset _ _
        obtain ⟨K,hku,hmatch,hdom⟩ := hker U (hu.trans hT)
          ⟨a,Finset.mem_filter.mpr ⟨ha,hx⟩⟩
        have hk : K.Nonempty := by
          by_cases hak : a ∈ K
          · exact ⟨a,hak⟩
          · obtain ⟨f,hf,_⟩ := hdom a (Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨ha,hx⟩,hak⟩)
            exact ⟨f,hf⟩
        have hlt : T \ K ⊂ T := by
          refine ⟨Finset.sdiff_subset, ?_⟩
          obtain ⟨f,hf⟩ := hk
          exact fun hsub => (Finset.mem_sdiff.mp (hsub (hu (hku hf)))).2 hf
        have hrest : ∀ e ∈ T \ K, ((T \ K).filter (fun f => Dir e f)).card + 1 ≤
            ((R e).erase x).card := by
          intro e he
          obtain ⟨het,hek⟩ := Finset.mem_sdiff.mp he
          have hs : ((T \ K).filter (fun f => Dir e f)) ⊆ T.filter (fun f => Dir e f) :=
            Finset.filter_subset_filter _ Finset.sdiff_subset
          have hd := h e het
          by_cases hxe : x ∈ R e
          · obtain ⟨f,hf,hdir⟩ := hdom e (Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨het,hxe⟩,hek⟩)
            have hss : ((T \ K).filter (fun f => Dir e f)) ⊂ T.filter (fun f => Dir e f) := by
              refine ⟨hs,fun hsub => ?_⟩
              have hm := hsub (Finset.mem_filter.mpr ⟨hu (hku hf),hdir⟩)
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 hf
            have := Finset.card_lt_card hss
            rw [Finset.card_erase_of_mem hxe]
            omega
          · rw [Finset.erase_eq_of_notMem hxe]
            exact Nat.le_trans (Nat.succ_le_succ (Finset.card_le_card hs)) hd
        obtain ⟨c,hc,hfit⟩ := ih _ hlt (Finset.sdiff_subset.trans hT)
          (fun e => (R e).erase x) hrest
        refine ⟨fun e => if e ∈ K then x else c e, ?_, ?_⟩
        · intro e he f hf hadj
          dsimp only
          by_cases hek : e ∈ K
          · rw [ite_eq_left hek]
            by_cases hfk : f ∈ K
            · exact (hmatch e hek f hfk hadj).elim
            · rw [ite_eq_right hfk]
              exact (Finset.mem_erase.mp (hfit f (Finset.mem_sdiff.mpr ⟨hf,hfk⟩))).1.symm
          · rw [ite_eq_right hek]
            by_cases hfk : f ∈ K
            · rw [ite_eq_left hfk]
              exact (Finset.mem_erase.mp (hfit e (Finset.mem_sdiff.mpr ⟨he,hek⟩))).1
            · rw [ite_eq_right hfk]
              exact hc e (Finset.mem_sdiff.mpr ⟨he,hek⟩) f (Finset.mem_sdiff.mpr ⟨hf,hfk⟩) hadj
        · intro e he
          dsimp only
          by_cases hek : e ∈ K
          · rw [ite_eq_left hek]
            exact (Finset.mem_filter.mp (hku hek)).2
          · rw [ite_eq_right hek]
            exact (Finset.mem_erase.mp (hfit e (Finset.mem_sdiff.mpr ⟨he,hek⟩))).2
      · have hn : ∀ e, e ∈ T → False := fun e he => ht ⟨e,he⟩
        exact ⟨fun _ => 0, fun e he => (hn e he).elim, fun e he => (hn e he).elim⟩
  exact aux S (fun _ h => h) L hdeg
