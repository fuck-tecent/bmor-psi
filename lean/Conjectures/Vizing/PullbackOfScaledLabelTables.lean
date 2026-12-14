import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset

theorem Conjectures.Vizing.PullbackOfScaledLabelTables : (by
  classical
  exact
    let dom {A : Type} (K : SimpleGraph A) (X : Finset A) (z : A) :=
      ∃ u ∈ X, u = z ∨ K.Adj u z
    let minD {A : Type} (K : SimpleGraph A) (T : Finset A) (n : ℕ) :=
      IsLeast {l : ℕ | ∃ X : Finset A, X.card = l ∧ ∀ z ∈ T, dom K X z} n
    let projects {A B : Type} (K : SimpleGraph A) (F : SimpleGraph B) (f : A → B) (n : ℕ) :=
      Function.Surjective f ∧ ∀ X : Finset A, X.card < n → ∀ v : B,
        (∀ x, f x = v → dom K X x) → dom F (X.image f) v
    ∀ M : ℕ, 0 < M →
    let Λ := Fin (4*M)
    let Node := Finset Λ × Finset Λ
    let Arc := Λ × Λ
    let cert {V : Type} (G : SimpleGraph V) (T : Λ → Finset V) (S : Finset V → Finset Λ) (B : Finset V → Finset Node)
        (E : Finset V → Finset Arc) :=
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
      (∀ i, (T i).Nonempty) ∧ valid T M S B E
    ∀ (V U : Type) [Fintype V] [Fintype U] (G : SimpleGraph V) (F : SimpleGraph U)
        (f : V → U), projects G F f 4 →
    ∀ (T : Λ → Finset U) (S : Finset U → Finset Λ) (B : Finset U → Finset Node)
        (E : Finset U → Finset Arc), cert F T S B E →
      cert G (fun i => Finset.univ.filter fun x => f x ∈ T i)
        (fun X => if X.card < 4 then S (X.image f) else Finset.univ)
        (fun X => if X.card < 4 then B (X.image f) else ∅)
        (fun X => if X.card < 4 then E (X.image f) else ∅)) := by
  classical
  intro dom _minD projects M hm Λ Node Arc cert V U _ _ G F f hp T S B E hc
  obtain ⟨ht,hv⟩ := hc
  constructor
  · intro i
    obtain ⟨t,hit⟩ := ht i
    obtain ⟨x,hx⟩ := hp.1 t
    exact ⟨x, mem_filter.mpr ⟨mem_univ _,hx.symm ▸ hit⟩⟩
  intro X
  by_cases hx : X.card < 4
  · obtain ⟨hB,hE,hfee,hrecv,hhit,hb,he,hrank⟩ := hv (X.image f)
    have pull (t : U) (ht : ¬ dom F (X.image f) t) :
        ∃ x : V, f x = t ∧ ¬ dom G X x := by
      by_contra! hall
      exact ht (hp.2 X hx t hall)
    have pass (i : Λ) (h : ∃ x ∈ univ.filter (fun x => f x ∈ T i), x ∈ X) :
        ∃ t ∈ T i, t ∈ X.image f := by
      obtain ⟨x,htx,hx'⟩ := h
      exact ⟨f x,(mem_filter.mp htx).2,mem_image_of_mem _ hx'⟩
    simp only [ite_eq_left hx]
    refine ⟨hB,hE,hfee.trans (Nat.mul_le_mul_left M card_image_le),?_,?_,?_,?_,?_⟩
    · intro i h
      apply hrecv
      rcases h with ha|ha
      · exact Or.inl (pass i ha)
      · right
        intro t hti
        apply hp.2 X hx t
        intro x heq
        exact ha x (mem_filter.mpr ⟨mem_univ _,heq.symm ▸ hti⟩)
    · exact fun i hi => hhit i (pass i hi)
    · intro b hbx
      obtain ⟨t,hnt,hty⟩ := hb b hbx
      obtain ⟨x,rfl,hx'⟩ := pull t hnt
      refine ⟨x,hx',?_⟩
      intro Y hy
      by_cases hh : Y.card < 4
      · simpa only [ite_eq_left hh] using hty (Y.image f) (mem_image_of_mem _ hy)
      · obtain ⟨i,hi⟩ := (hB b hbx).1
        exact Or.inl ⟨i,hi,by simp [hh]⟩
    · intro e hex
      obtain ⟨he1,t,hnt,hty⟩ := he e hex
      obtain ⟨x,rfl,hx'⟩ := pull t hnt
      refine ⟨he1,x,hx',?_⟩
      intro Y hy
      by_cases hh : Y.card < 4
      · simpa only [ite_eq_left hh] using hty (Y.image f) (mem_image_of_mem _ hy)
      · exact Or.inl (by simp [hh])
    · intro b hbx
      obtain ⟨rank,hr⟩ := hrank b hbx
      refine ⟨rank,?_⟩
      intro Y e hey
      by_cases hh : Y.card < 4
      · rw [ite_eq_left hh] at hey
        exact hr (Y.image f) e hey
      · simp [hh] at hey
  · have pay : 4 * M ≤ M * X.card := by
      rw [Nat.mul_comm 4]
      exact Nat.mul_le_mul_left _ (Nat.le_of_not_gt hx)
    simp [hx, Λ, pay]
