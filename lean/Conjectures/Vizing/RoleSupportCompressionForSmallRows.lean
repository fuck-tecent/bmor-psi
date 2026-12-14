import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Choose

open Finset

theorem Conjectures.Vizing.RoleSupportCompressionForSmallRows : (by
  classical
  exact
    ∀ M : ℕ, 0 < M →
    let Λ := Fin (4*M)
    let Node := Finset Λ × Finset Λ
    let Arc := Λ × Λ
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ G.Adj u v
    let covers (X T : Finset V) := ∀ v ∈ T, covered X v
    let hit (X T : Finset V) := ∃ v ∈ T, v ∈ X
    let recv (X T : Finset V) := hit X T ∨ covers X T
    let agrees (R O R' O' : Finset Λ) :=
      (∃ i ∈ O, i ∈ R' ∧ ∃ j ∈ O', j ∈ R ∧ i ≠ j) ∧
      (∀ j ∈ O', ∃ i ∈ O, i ∈ R' ∧ i ≠ j) ∧
      (∀ i ∈ O, ∃ j ∈ O', j ∈ R ∧ i ≠ j)
    let fee (S : Finset Λ) (B : Finset (Finset Λ × Finset Λ)) :=
      S.card + ∑ b ∈ B, (b.1.card - 1)
    let valid (T : Λ → Finset V) (M : ℕ) (S : Finset V → Finset Λ)
        (B : Finset V → Finset (Finset Λ × Finset Λ)) (E : Finset V → Finset (Λ × Λ)) :=
      ∀ X : Finset V,
        (∀ b ∈ B X, b.2.Nonempty ∧ b.2 ⊆ b.1 ∧ 2 ≤ b.1.card ∧ Disjoint b.1 (S X) ∧
          (∀ a ∈ B X, a ≠ b → Disjoint a.1 b.1)) ∧
        (∀ e ∈ E X, e.2 ∉ S X ∧ ∀ b ∈ B X, e.2 ∉ b.1) ∧
        fee (S X) (B X) ≤ M * X.card ∧
        (∀ i, recv X (T i) → i ∈ S X ∨ (∃ b ∈ B X, i ∈ b.1) ∨ ∃ j, (j,i) ∈ E X) ∧
        (∀ i, hit X (T i) → i ∈ S X ∨ ∃ b ∈ B X, i ∈ b.1 ∧ i ∉ b.2) ∧
        (∀ b ∈ B X, ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          (∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2) ∧
        (∀ e ∈ E X, e.1 ∈ S X ∧ ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1) ∧
        (∀ b ∈ B X, ∃ rank : Λ → Fin (Fintype.card Λ),
          ∀ Y : Finset V, ∀ e ∈ E Y, e.1 ∈ b.2 → e.2 ∈ b.1 → rank e.1 < rank e.2)
    let feasible (T : Λ → Finset V) (w : Node → Finset V) (u : Arc → Finset V)
        (r : Node → Λ → Fin (Fintype.card Λ)) (X : Finset V)
        (s : Finset Λ) (bset : Finset Node) (eset : Finset Arc) :=
        (∀ b ∈ bset, b.2.Nonempty ∧ b.2 ⊆ b.1 ∧ 2 ≤ b.1.card ∧ Disjoint b.1 (s) ∧
          (∀ a ∈ bset, a ≠ b → Disjoint a.1 b.1)) ∧
        (∀ e ∈ eset, e.2 ∉ s ∧ ∀ b ∈ bset, e.2 ∉ b.1) ∧
        fee (s) (bset) ≤ M * X.card ∧
        (∀ i, recv X (T i) → i ∈ s ∨ (∃ b ∈ bset, i ∈ b.1) ∨ ∃ j, (j,i) ∈ eset) ∧
        (∀ i, hit X (T i) → i ∈ s ∨ ∃ b ∈ bset, i ∈ b.1 ∧ i ∉ b.2) ∧
        (∀ e ∈ eset, e.1 ∈ s ∧ ¬ covers X (u e)) ∧
        (∀ b ∈ bset, ¬ covers X (w b)) ∧
        (∀ b : Node, hit X (w b) →
          (∃ i ∈ b.2, i ∈ s) ∨ ∃ a ∈ bset, agrees b.1 b.2 a.1 a.2) ∧
        (∀ e : Arc, hit X (u e) → e.2 ∈ s ∨ ∃ a ∈ bset, e.1 ∈ a.2 ∧ e.2 ∈ a.1) ∧
        (∀ b : Node, (w b).Nonempty → ∀ e ∈ eset, e.1 ∈ b.2 → e.2 ∈ b.1 → r b e.1 < r b e.2)
    ∀ T : Λ → Finset V, (∀ i, (T i).Nonempty) →
    Iff
      (∃ S B E, valid T M S B E)
      (∃ (w : Node → Finset V) (u : Arc → Finset V) (r : Node → Λ → Fin (Fintype.card Λ)),
        let stronger (Y X : Finset V) := Y.card ≤ X.card ∧ ∀ A : Finset V,
          ((∃ i, T i = A) ∨ (∃ b, w b = A) ∨ (∃ e, u e = A)) →
            (hit X A → hit Y A) ∧ (covers X A → covers Y A)
        ∀ R : Finset (Finset V), (∀ Y ∈ R, Y.card ≤ 3) →
          (∀ X : Finset V, X.card ≤ 3 → ∃ Y ∈ R, stronger Y X) →
          (∀ Y ∈ R, ∃ s b e, feasible T w u r Y s b e) ∧
          (∀ X Y : Finset V, X.card ≤ 3 → stronger Y X → ∀ s b e,
            feasible T w u r Y s b e → feasible T w u r X s b e))) := by
  classical
  intro M hM Λ Node Arc V _ G covered covers hit recv agrees fee valid feasible T hT
  constructor
  · rintro ⟨S,B,E,h⟩
    let active (b : Node) := ∃ X : Finset V, b ∈ B X
    let w (b : Node) := univ.filter fun t : V => active b ∧ ∀ Y : Finset V, t ∈ Y →
      (∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2
    let u (e : Arc) := univ.filter fun t : V => ∀ Y : Finset V, t ∈ Y →
      e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1
    have ranking (b : Node) : ∃ rank : Λ → Fin (Fintype.card Λ), active b →
        ∀ Y : Finset V, ∀ e ∈ E Y, e.1 ∈ b.2 → e.2 ∈ b.1 → rank e.1 < rank e.2 := by
      by_cases hb : active b
      · obtain ⟨X,hb⟩ := hb
        obtain ⟨rank,hr⟩ := (h X).2.2.2.2.2.2.2 b hb
        exact ⟨rank,fun _ => hr⟩
      · exact ⟨Fintype.equivFin Λ, fun ha => (hb ha).elim⟩
    choose r hr using ranking
    refine ⟨w,u,r,?_⟩
    intro stronger R hR hrep
    constructor
    · intro X _
      obtain ⟨hB,hE,hpay,hrecv,hhit,hb,he,_⟩ := h X
      refine ⟨S X,B X,E X,hB,hE,hpay,hrecv,hhit,?_,?_,?_,?_,?_⟩
      · intro e hem
        obtain ⟨he1,t,hnt,ht⟩ := he e hem
        exact ⟨he1, fun hc => hnt (hc t (mem_filter.mpr ⟨mem_univ _,ht⟩))⟩
      · intro b hbm hc
        obtain ⟨t,hnt,ht⟩ := hb b hbm
        exact hnt (hc t (mem_filter.mpr ⟨mem_univ _,⟨X,hbm⟩,ht⟩))
      · rintro b ⟨t,ht,hX⟩
        exact (mem_filter.mp ht).2.2 X hX
      · rintro e ⟨t,ht,hX⟩
        exact (mem_filter.mp ht).2 X hX
      · rintro b ⟨t,ht⟩
        exact hr b (mem_filter.mp ht).2.1 X
    · intro X Y _ hy s b e hf
      obtain ⟨hB,hE,hpay,hrecv,hhit,he,hb,hw,hu,hrank⟩ := hf
      have ht (i : Λ) := hy.2 (T i) (Or.inl ⟨i,rfl⟩)
      have hbw (g : Node) := hy.2 (w g) (Or.inr (Or.inl ⟨g,rfl⟩))
      have heu (f : Arc) := hy.2 (u f) (Or.inr (Or.inr ⟨f,rfl⟩))
      exact ⟨hB, hE, hpay.trans (Nat.mul_le_mul_left M hy.1),
        fun i hi => hrecv i (Or.imp (ht i).1 (ht i).2 hi),
        fun i hi => hhit i ((ht i).1 hi),
        fun f hfe => ⟨(he f hfe).1, fun hc => (he f hfe).2 ((heu f).2 hc)⟩,
        fun g hgb hc => hb g hgb ((hbw g).2 hc),
        fun g hg => hw g ((hbw g).1 hg),
        fun f hf => hu f ((heu f).1 hf), hrank⟩
  · rintro ⟨w,u,r,h⟩
    let R := univ.filter fun X : Finset V => X.card ≤ 3
    have hsmall := (h R (fun _ hX => (mem_filter.mp hX).2)
      (fun X hX => ⟨X,mem_filter.mpr ⟨mem_univ _,hX⟩, le_rfl, fun _ _ => ⟨id,id⟩⟩)).1
    have allrows (X : Finset V) : ∃ s b e, feasible T w u r X s b e := by
      by_cases hx : X.card ≤ 3
      · exact hsmall X (mem_filter.mpr ⟨mem_univ _,hx⟩)
      have pay : fee univ ∅ ≤ M * X.card := by
        simpa [fee, Λ, Nat.mul_comm] using
          (Nat.mul_le_mul_left M (show 4 ≤ X.card by omega))
      refine ⟨univ,∅,∅,?_,?_,pay,?_,?_,?_,?_,?_,?_,?_⟩
      · simp
      · simp
      · exact fun i _ => Or.inl (mem_univ i)
      · exact fun i _ => Or.inl (mem_univ i)
      · simp
      · simp
      · intro b hh
        obtain ⟨t,ht,hxt⟩ := hh
        by_cases hn : b.2.Nonempty
        · obtain ⟨i,hi⟩ := hn
          exact Or.inl ⟨i,hi,mem_univ i⟩
        · have hsingle := hsmall {t} (mem_filter.mpr ⟨mem_univ _, by simp⟩)
          obtain ⟨s,bset,eset,hv⟩ := hsingle
          rcases hv.2.2.2.2.2.2.2.1 b ⟨t,ht,mem_singleton_self t⟩ with ⟨i,hi,_⟩ | ⟨a,_,ha⟩
          · exact (hn ⟨i,hi⟩).elim
          · obtain ⟨i,hi,_⟩ := ha.1
            exact (hn ⟨i,hi⟩).elim
      · exact fun e _ => Or.inl (mem_univ e.2)
      · simp
    choose S B E hfeas using allrows
    refine ⟨S,B,E,?_⟩
    intro X
    obtain ⟨hB,hE,hpay,hrecv,hhit,he,hb,hw,hu,hrank⟩ := hfeas X
    have miss (A : Finset V) (hn : ¬ covers X A) : ∃ t ∈ A, ¬ covered X t := by
      by_contra! ho
      exact hn ho
    refine ⟨hB,hE,hpay,hrecv,hhit,?_,?_,?_⟩
    · intro b hbx
      obtain ⟨t,ht,hnt⟩ := miss _ (hb b hbx)
      exact ⟨t,hnt,fun Y hY => (hfeas Y).2.2.2.2.2.2.2.1 b ⟨t,ht,hY⟩⟩
    · intro e hex
      obtain ⟨t,ht,hnt⟩ := miss _ (he e hex).2
      exact ⟨(he e hex).1,t,hnt,fun Y hY => (hfeas Y).2.2.2.2.2.2.2.2.1 e ⟨t,ht,hY⟩⟩
    · intro b hbx
      obtain ⟨t,ht,_⟩ := miss _ (hb b hbx)
      exact ⟨r b,fun Y => (hfeas Y).2.2.2.2.2.2.2.2.2 b ⟨t,ht⟩⟩
