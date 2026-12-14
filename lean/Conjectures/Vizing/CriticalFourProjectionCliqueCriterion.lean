import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Choose

open Finset

theorem Conjectures.Vizing.CriticalFourProjectionCliqueCriterion : (by
  classical
  exact
    let dom {A : Type} (K : SimpleGraph A) (X : Finset A) (z : A) :=
      ∃ u ∈ X, u = z ∨ K.Adj u z
    let minD {A : Type} (K : SimpleGraph A) (T : Finset A) (n : ℕ) :=
      IsLeast {l : ℕ | ∃ X : Finset A, X.card = l ∧ ∀ z ∈ T, dom K X z} n
    let critical {A : Type} [Fintype A] (K : SimpleGraph A) (n : ℕ) :=
      ∀ u v : A, u ≠ v → ¬ K.Adj u v → minD (K ⊔ SimpleGraph.edge u v) Finset.univ (n-1)
    let projects {A B : Type} (K : SimpleGraph A) (F : SimpleGraph B) (f : A → B) (n : ℕ) :=
      Function.Surjective f ∧ ∀ X : Finset A, X.card < n → ∀ v : B,
        (∀ x, f x = v → dom K X x) → dom F (X.image f) v
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let see (u v : V) := u = v ∨ G.Adj u v
    let whole (u : V) (B : Finset V) := ∀ v ∈ B, see u v
    minD G Finset.univ 4 → critical G 4 →
    Iff
      (∃ m : ℕ, m < Fintype.card V ∧ ∃ (F : SimpleGraph (Fin m)) (f : V → Fin m),
        minD F Finset.univ 4 ∧ projects G F f 4)
      (∃ Q : Finset (Finset V),
        (∀ x : V, ∃! B : Finset V, B ∈ Q ∧ x ∈ B) ∧ (∃ B ∈ Q, 1 < B.card) ∧
        ∀ B ∈ Q, B.Nonempty ∧ (∀ x ∈ B, whole x B) ∧
          (∀ C ∈ Q, ∀ x ∈ C, ∀ y ∈ C, whole x B → whole y B) ∧
          (∀ X : Finset V, X.card ≤ 3 → (∀ x ∈ X, ¬ whole x B) →
            ∃ v ∈ B, ¬ dom G X v))) := by
  classical
  intro dom minD critical projects V _ G see whole hG hcrit
  have fail (X : Finset V) (hX : X.card < 4) : ∃ z, ¬ dom G X z := by
    by_contra! hg
    exact (Nat.not_le.mpr hX) (hG.2 (show X.card ∈ _ from ⟨X,rfl,fun z _ => hg z⟩))
  have essential (x y : V) (hxy : x ≠ y) (hne : ¬ G.Adj x y) :
      ∃ (X : Finset V) (z : V), X.card = 3 ∧
        ((x ∈ X ∧ z = y) ∨ (y ∈ X ∧ z = x)) ∧
        ∀ v, v ≠ z → dom G X v := by
    obtain ⟨X,hX,hcover⟩ := (hcrit x y hxy hne).1
    change X.card = 3 at hX
    have exception (v : V) (hv : ¬ dom G X v) :
        (x ∈ X ∧ v = y) ∨ (y ∈ X ∧ v = x) := by
      obtain ⟨u,hu,eu|eu⟩ := hcover v (mem_univ _)
      · exact (hv ⟨u,hu,Or.inl eu⟩).elim
      rcases (SimpleGraph.sup_adj _ _ _ _).mp eu with hadj|hedge
      · exact (hv ⟨u,hu,Or.inr hadj⟩).elim
      rcases ((SimpleGraph.edge_adj x y u v).mp hedge).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨hu,rfl⟩
      · exact Or.inr ⟨hu,rfl⟩
    obtain ⟨z,hz⟩ := fail X (by omega)
    have hn : z ∉ X := fun hw => hz ⟨z,hw,Or.inl rfl⟩
    refine ⟨X,z,hX,exception z hz,?_⟩
    intro v hv
    by_contra hh
    rcases exception z hz with ⟨hx,rfl⟩|⟨hy,rfl⟩ <;>
      rcases exception v hh with ⟨hx',hv'⟩|⟨hy',hv'⟩
    · exact hv hv'
    · exact hn hy'
    · exact hn hx'
    · exact hv hv'
  constructor
  · rintro ⟨m,hm,F,f,hF,hs,hp⟩
    letI : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a = b)
    have reflect (x y : V) (h : f x = f y ∨ F.Adj (f x) (f y)) : see x y := by
      by_contra hn
      obtain ⟨X,z,hX,he,hrest⟩ :=
        essential x y (fun hxy => hn (Or.inl hxy)) (fun hxy => hn (Or.inr hxy))
      have hf : ∀ i ∈ univ, dom F (X.image f) i := by
        intro i _
        by_cases hi : i = f z
        · subst i
          rcases he with ⟨hx,rfl⟩|⟨hy,rfl⟩
          · exact ⟨f x,mem_image_of_mem _ hx,h⟩
          · exact ⟨f y,mem_image_of_mem _ hy,h.imp Eq.symm SimpleGraph.Adj.symm⟩
        · exact hp X (by omega) i fun v hv => hrest v (fun e => hi (hv.symm.trans (congrArg f e)))
      have lb : 4 ≤ (X.image f).card := hF.2 ⟨_,rfl,hf⟩
      exact (show 4 ≤ 3 from lb.trans (card_image_le.trans hX.le)) |>.not_gt (by decide)
    let part (i : Fin m) := univ.filter fun x : V => f x = i
    have mem (x : V) (i : Fin m) : x ∈ part i ↔ f x = i := by simp [part]
    have send (i : Fin m) (x : V) (h : whole x (part i)) : f x = i ∨ F.Adj (f x) i := by
      obtain ⟨j,hj,e⟩ := hp {x} (by simp) i
        (fun y hy => ⟨x,mem_singleton_self _,h y ((mem y i).mpr hy)⟩)
      have hj' : j = f x := by simpa using hj
      exact hj' ▸ e
    refine ⟨univ.image part,?_,?_,?_⟩
    · intro x
      refine ⟨part (f x),⟨mem_image_of_mem _ (mem_univ _),(mem x _).mpr rfl⟩,?_⟩
      rintro C ⟨hc,hx⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact congrArg part ((mem x j).mp hx).symm
    · obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hm)
      exact ⟨part (f x),mem_image_of_mem _ (mem_univ _),one_lt_card.mpr
        ⟨x,(mem x _).mpr rfl,y,(mem y _).mpr he.symm,hne⟩⟩
    · intro B hB
      obtain ⟨i,_,rfl⟩ := mem_image.mp hB
      obtain ⟨x,hx⟩ := hs i
      refine ⟨⟨x,(mem x i).mpr hx⟩,?_,?_,?_⟩
      · intro u hu v hv
        exact reflect _ _ (Or.inl (((mem u i).mp hu).trans ((mem v i).mp hv).symm))
      · intro C hC u hu v hv huw y hy
        obtain ⟨j,_,rfl⟩ := mem_image.mp hC
        have eq : f v = f u := ((mem v _).mp hv).trans ((mem u _).mp hu).symm
        apply reflect
        rw [eq,(mem y _).mp hy]
        exact send i u huw
      · intro X hX hn
        by_contra! hall
        obtain ⟨j,hj,ha⟩ := hp X (by omega) i fun v hv => hall v ((mem v _).mpr hv)
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
        apply hn u hu
        intro v hv
        apply reflect
        rw [(mem v _).mp hv]
        exact ha
  · rintro ⟨Q,hunique,⟨D,hD,hbig⟩,laws⟩
    choose part hpart using fun x => (hunique x).exists
    letI : DecidableEq (Fin (Fintype.card (↥Q))) := fun a b => Classical.propDecidable (a = b)
    let idx := Fintype.equivFin (↥Q)
    let f (x : V) := idx ⟨part x,(hpart x).1⟩
    let A (i : Fin (Fintype.card (↥Q))) := (idx.symm i).val
    have inQ (i) : A i ∈ Q := (idx.symm i).property
    have mem (x : V) (i) : x ∈ A i ↔ f x = i := by
      constructor
      · intro hx
        apply (Equiv.eq_symm_apply idx).mp
        exact Subtype.ext ((hunique x).unique (hpart x) ⟨inQ i,hx⟩)
      · rintro rfl
        simpa [A,f] using (hpart x).2
    have hs : Function.Surjective f := by
      intro i
      obtain ⟨x,hx⟩ := (laws _ (inQ i)).1
      exact ⟨x,(mem x i).mp hx⟩
    have hn : ¬ Function.Injective f := by
      intro hi
      obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hbig
      let i := idx ⟨D,hD⟩
      have eq : A i = D := by simp [A,i]
      exact hne (hi (((mem x i).mp (eq.symm ▸ hx)).trans ((mem y i).mp (eq.symm ▸ hy)).symm))
    let F : SimpleGraph (Fin (Fintype.card (↥Q))) := {
      Adj := fun i j => i ≠ j ∧ ∀ x ∈ A i, whole x (A j)
      symm := ⟨fun _ _ h => ⟨Ne.symm h.1,fun x hx y hy =>
        (h.2 y hy x hx).imp Eq.symm SimpleGraph.Adj.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
    have proj (X : Finset V) (hX : X.card < 4) (i) (hc : ∀ x, f x = i → dom G X x) :
        dom F (X.image f) i := by
      have ex : ∃ x ∈ X, whole x (A i) := by
        by_contra! h
        obtain ⟨v,hv,hnv⟩ := (laws _ (inQ i)).2.2.2 X (by omega) h
        exact hnv (hc v ((mem v i).mp hv))
      obtain ⟨x,hx,hw⟩ := ex
      refine ⟨f x,mem_image_of_mem _ hx,?_⟩
      by_cases he : f x = i
      · exact Or.inl he
      exact Or.inr ⟨he, fun y hy =>
        (laws _ (inQ i)).2.2.1 _ (inQ (f x)) x ((mem x _).mpr rfl) y hy hw⟩
    have lower (Y) (hy : ∀ i ∈ univ, dom F Y i) : 4 ≤ Y.card := by
      choose g hg using hs
      have hd : ∀ v ∈ univ, dom G (Y.image g) v := by
        intro v _
        obtain ⟨i,hi,he|ha⟩ := hy (f v) (mem_univ _)
        · subst i
          exact ⟨_,mem_image_of_mem _ hi,(laws _ (inQ (f v))).2.1 _
            ((mem _ _).mpr (hg _)) _ ((mem v (f v)).mpr rfl)⟩
        · exact ⟨_,mem_image_of_mem _ hi,ha.2 _ ((mem _ _).mpr (hg i)) _ ((mem v _).mpr rfl)⟩
      have hl : 4 ≤ (Y.image g).card := hG.2 ⟨_,rfl,hd⟩
      exact hl.trans card_image_le
    refine ⟨_, (by simpa using Fintype.card_lt_of_surjective_not_injective f hs hn),F,f,?_,hs,proj⟩
    constructor
    · obtain ⟨x,hx⟩ := (laws D hD).1
      obtain ⟨y,hy⟩ := fail {x} (by simp)
      have hxy : ¬ see x y := fun h => hy ⟨x,mem_singleton_self _,h⟩
      obtain ⟨X,z,hX,_,hrest⟩ :=
        essential x y (fun h => hxy (Or.inl h)) (fun h => hxy (Or.inr h))
      let Y := insert (f z) (X.image f)
      have hd : ∀ i ∈ univ, dom F Y i := by
        intro i _
        by_cases he : i = f z
        · exact ⟨f z,mem_insert_self _ _,Or.inl he.symm⟩
        obtain ⟨j,hj,hji⟩ := proj X (by omega) i
          fun v hv => hrest v (fun ev => he (hv.symm.trans (congrArg f ev)))
        exact ⟨j,mem_insert_of_mem hj,hji⟩
      have ub : Y.card ≤ 4 := (card_insert_le _ _).trans
        (Nat.succ_le_succ (card_image_le.trans hX.le))
      exact ⟨Y,le_antisymm ub (lower Y hd),hd⟩
    · rintro _ ⟨Y,rfl,hd⟩
      exact lower Y hd
