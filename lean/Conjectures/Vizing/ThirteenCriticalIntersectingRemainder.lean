import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage411
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage507
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage606
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Isos

open Finset Vizing13Inter

theorem Conjectures.Vizing.ThirteenCriticalIntersectingRemainder : (by
  classical
  exact
    let dom {A : Type} (K : SimpleGraph A) (X : Finset A) (z : A) :=
      ∃ u ∈ X, u = z ∨ K.Adj u z
    let minD {A : Type} (K : SimpleGraph A) (T : Finset A) (n : ℕ) :=
      IsLeast {l : ℕ | ∃ X : Finset A, X.card = l ∧ ∀ z ∈ T, dom K X z} n
    let critical {A : Type} [Fintype A] (K : SimpleGraph A) (n : ℕ) :=
      ∀ u v : A, u ≠ v → ¬ K.Adj u v → minD (K ⊔ SimpleGraph.edge u v) Finset.univ (n-1)
    let prodBound {A : Type} (K : SimpleGraph A) (n : ℕ) :=
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (A × W)),
        minD H Finset.univ h → (∀ z, dom (K.boxProd H) D z) → n * h ≤ D.card
    let link {A : Type} (G : SimpleGraph A) (x y : A) :=
      ∃ w, (x = w ∨ G.Adj x w) ∧ (y = w ∨ G.Adj y w)
    let small {A : Type} (G : SimpleGraph A) :=
      ∀ x y z : A, link G x y ∨ link G y z ∨ link G x z
    let projects {A B : Type} (K : SimpleGraph A) (F : SimpleGraph B) (f : A → B) (n : ℕ) :=
      Function.Surjective f ∧ ∀ X : Finset A, X.card < n → ∀ v : B,
        (∀ x, f x = v → dom K X x) → dom F (X.image f) v
    let V := Fin 13
    let residual (G : SimpleGraph V) :=
      minD G Finset.univ 4 ∧ critical G 4 ∧ small G ∧
      ¬ ∃ (F : SimpleGraph (Fin 12)) (f : V → Fin 12),
        minD F Finset.univ 4 ∧ projects G F f 4
    ∀ G : SimpleGraph V, residual G →
      (∀ x y, link G x y) → prodBound G 4) := by
  classical
  have hgood : ∀ G : SimpleGraph V, Good G → Transfer G := by
    apply reduction_normal
    intro F m hl hu hg hn
    interval_cases m
    · exact terminal_won cov411 F hg hn
    · exact (emptyCov cov507 (by decide) F hg hn).elim
    · exact (emptyCov cov606 (by decide) F hg hn).elim
  intro dom minD criticalDef prodBound link small projects V residual G hres hpair W _ H h D hh hD
  have robust : Robust G := by
    intro x y z
    by_contra! ho
    have hd : ∀ a ∈ (univ : Finset V), ∃ i ∈ ({x,y,z} : Finset V), Cvr G i a := by
      intro a _
      by_cases hx : Cvr G x a
      · exact ⟨x,by simp,hx⟩
      by_cases hy : Cvr G y a
      · exact ⟨y,by simp,hy⟩
      exact ⟨z,by simp,ho a hx hy⟩
    have h4 := hres.1.2 ⟨_,rfl,hd⟩
    exact (show ¬4 ≤ (3 : ℕ) by decide) (h4.trans card_le_three)
  have critical : Saturated G := by
    intro x y hxy
    have hn : x ≠ y := fun he => hxy (.inl he)
    have ha : ¬ G.Adj x y := fun he => hxy (.inr he)
    obtain ⟨X,hX,hd⟩ := (hres.2.1 x y hn ha).1
    obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp hX
    refine ⟨a,b,c,fun v => ?_⟩
    obtain ⟨u,hu,he⟩ := hd v (mem_univ _)
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact .inl he
    · exact .inr (.inl he)
    · exact .inr (.inr he)
  let S (w : W) := univ.filter fun x : V => (x,w) ∈ D
  have hs : ∀ w x, (∀ y ∈ S w, ¬ Cvr G y x) → ∃ t, H.Adj w t ∧ x ∈ S t := by
    intro w x hn
    obtain ⟨⟨y,t⟩,hy,he⟩ := hD (x,w)
    rcases he with eq|he
    · cases eq
      exact (hn _ (mem_filter.mpr ⟨mem_univ _,hy⟩) (.inl rfl)).elim
    · rcases SimpleGraph.boxProd_adj.mp he with ⟨had,ew⟩|⟨had,ex⟩
      · change t = w at ew
        subst t
        exact (hn _ (mem_filter.mpr ⟨mem_univ _,hy⟩) (.inr had)).elim
      · change y = x at ex
        subst y
        exact ⟨t,had.symm,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have hsum : (∑ w, (S w).card) = D.card := by
    let embed (w : W) : V ↪ V × W := ⟨fun x => (x,w),fun _ _ e => congrArg Prod.fst e⟩
    have he (w : W) : (S w).map (embed w) = D.filter (fun u => u.2 = w) := by
      ext ⟨x,t⟩
      constructor
      · intro hm
        obtain ⟨y,hy,he⟩ := mem_map.mp hm
        change (y,w) = (x,t) at he
        cases he
        exact mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩
      · intro hm
        have ht : t = w := (mem_filter.mp hm).2
        subst t
        exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).1⟩,rfl⟩
    calc
      _ = ∑ w : W, (D.filter (fun u => u.2 = w)).card := by
        refine sum_congr rfl fun w _ => ?_
        rw [← he w,card_map]
      _ = _ := by simpa using sum_card_fiberwise_eq_card_filter D univ Prod.snd
  rw [← hsum]
  exact hgood G ⟨robust,critical,hpair⟩ W H S hs h (fun Q hq => hh.2 ⟨Q,rfl,fun v _ => hq v⟩)
