import Conjectures.Vizing.LightColumnFibreProjectionTransfer
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Tauto

namespace CliqueInflationAux

open Finset
open scoped Classical

private def dom {A : Type} (K : SimpleGraph A) (X : Finset A) (z : A) : Prop :=
  ∃ u ∈ X, u = z ∨ K.Adj u z

private def minD {A : Type} (K : SimpleGraph A) (T : Finset A) (n : ℕ) : Prop :=
  IsLeast {l : ℕ | ∃ X : Finset A, X.card = l ∧ ∀ z ∈ T, dom K X z} n

private def prodBound {A : Type} (K : SimpleGraph A) (n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (A × W)),
    minD H Finset.univ h → (∀ z, dom (K.boxProd H) D z) → n * h ≤ D.card

private def critical {A : Type} [Fintype A] (K : SimpleGraph A) (n : ℕ) : Prop :=
  ∀ u v : A, u ≠ v → ¬ K.Adj u v → minD (K ⊔ SimpleGraph.edge u v) Finset.univ (n - 1)

private def projects {A B : Type} (K : SimpleGraph A) (F : SimpleGraph B) (f : A → B) (n : ℕ) : Prop :=
  Function.Surjective f ∧ ∀ X : Finset A, X.card < n → ∀ v : B,
    (∀ x, f x = v → dom K X x) → dom F (X.image f) v

private lemma projects_fst {V : Type} [Fintype V] (F : SimpleGraph V) (k : ℕ)
    (G : SimpleGraph (V × Fin k)) (hk : 2 ≤ k)
    (hmatch : ∀ u v, u ≠ v → ¬ F.Adj u v → ∀ i : Fin k, ∃! j : Fin k, G.Adj (u, i) (v, j)) :
    projects G F Prod.fst k := by
  refine ⟨fun u => ⟨(u, ⟨0, by omega⟩), rfl⟩, ?_⟩
  intro X hX v hcov
  by_contra hnot
  have hdisj : ∀ x ∈ X, x.1 ≠ v ∧ ¬ F.Adj x.1 v := fun x hx =>
    ⟨fun h => hnot ⟨x.1, mem_image.mpr ⟨x, hx, rfl⟩, Or.inl h⟩,
      fun h => hnot ⟨x.1, mem_image.mpr ⟨x, hx, rfl⟩, Or.inr h⟩⟩
  let hit : V × Fin k → Fin k := fun x =>
    if h : x.1 ≠ v ∧ ¬ F.Adj x.1 v then
      (hmatch x.1 v h.1 h.2 x.2).choose
    else ⟨0, by omega⟩
  have hcard_img : (X.image hit).card < Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le hX
  have hne_univ : X.image hit ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ] at hcard_img
    exact lt_irrefl _ hcard_img
  obtain ⟨j, hj_not⟩ : ∃ j : Fin k, j ∉ X.image hit := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨x, hxX, hx_dom⟩ := hcov (v, j) rfl
  have hx_disj := hdisj x hxX
  rcases hx_dom with hxeq | hadj
  · exact hx_disj.1 (congrArg Prod.fst hxeq)
  · have huniq := (hmatch x.1 v hx_disj.1 hx_disj.2 x.2).choose_spec.2 j hadj
    have hhit : hit x = j := by
      dsimp only [hit]
      split_ifs
      exact huniq.symm
    exact hj_not (mem_image.mpr ⟨x, hxX, hhit⟩)

private lemma minD_G {V : Type} [Fintype V] (F : SimpleGraph V) (k : ℕ)
    (G : SimpleGraph (V × Fin k)) (hk : 2 ≤ k) (hF : minD F Finset.univ k)
    (hjoin : ∀ u v, (u = v ∨ F.Adj u v) → ∀ i j : Fin k, (u, i) = (v, j) ∨ G.Adj (u, i) (v, j))
    (hmatch : ∀ u v, u ≠ v → ¬ F.Adj u v → ∀ i : Fin k, ∃! j : Fin k, G.Adj (u, i) (v, j)) :
    minD G Finset.univ k := by
  have hproj := projects_fst F k G hk hmatch
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hScard, hSdom⟩ := hF.1
    let lift : Finset (V × Fin k) := S.image (fun u => (u, ⟨0, by omega⟩))
    refine ⟨lift, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), hScard]
    · intro z _
      obtain ⟨u, huS, huz⟩ := hSdom z.1 (mem_univ _)
      exact ⟨(u, ⟨0, by omega⟩), mem_image.mpr ⟨u, huS, rfl⟩, hjoin u z.1 huz ⟨0, by omega⟩ z.2⟩
  · rintro l ⟨X, rfl, hXdom⟩
    by_contra hlt
    push Not at hlt
    have hdomF : ∀ v ∈ (Finset.univ : Finset V), dom F (X.image Prod.fst) v := fun v _ =>
      hproj.2 X hlt v (fun x _ => hXdom x (mem_univ _))
    have hle : k ≤ (X.image Prod.fst).card := hF.2 ⟨X.image Prod.fst, rfl, hdomF⟩
    exact absurd (hle.trans card_image_le) (not_le_of_gt hlt)

private lemma pairwise_link {V : Type} [Fintype V] (F : SimpleGraph V) (k : ℕ)
    (G : SimpleGraph (V × Fin k))
    (hjoin : ∀ u v, (u = v ∨ F.Adj u v) → ∀ i j : Fin k, (u, i) = (v, j) ∨ G.Adj (u, i) (v, j))
    (hmatch : ∀ u v, u ≠ v → ¬ F.Adj u v → ∀ i : Fin k, ∃! j : Fin k, G.Adj (u, i) (v, j)) :
    ∀ x y : V × Fin k, ∃ w, (x = w ∨ G.Adj x w) ∧ (y = w ∨ G.Adj y w) := by
  rintro ⟨u, i⟩ ⟨v, j⟩
  by_cases huv : u = v ∨ F.Adj u v
  · refine ⟨(u, i), Or.inl rfl, ?_⟩
    rcases hjoin u v huv i j with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr hadj.symm
  · push Not at huv
    obtain ⟨j', hj', _⟩ := hmatch u v huv.1 huv.2 i
    refine ⟨(v, j'), Or.inr hj', hjoin v v (Or.inl rfl) j j'⟩

private lemma edge_adj_iff {A : Type} (x y a b : A) :
    (SimpleGraph.edge x y).Adj a b ↔ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧ a ≠ b := by
  simp [SimpleGraph.edge_adj]

private lemma minD_edge_lower {A : Type} [Fintype A] (G : SimpleGraph A) (k : ℕ)
    (hG : minD G Finset.univ k) (x y : A) :
    ∀ l ∈ {l : ℕ | ∃ X : Finset A, X.card = l ∧ ∀ z ∈ Finset.univ, dom (G ⊔ SimpleGraph.edge x y) X z},
      k - 1 ≤ l := by
  rintro l ⟨X, rfl, hX⟩
  by_cases hx : x ∈ X
  · have hcov : ∀ z ∈ (Finset.univ : Finset A), dom G (insert y X) z := by
      intro z _
      obtain ⟨a, haX, haz⟩ := hX z (mem_univ _)
      rcases haz with rfl | hadj
      · exact ⟨a, mem_insert_of_mem haX, Or.inl rfl⟩
      · rcases hadj with hGadj | hedge
        · exact ⟨a, mem_insert_of_mem haX, Or.inr hGadj⟩
        · rw [edge_adj_iff] at hedge
          rcases hedge.1 with ⟨_, hzy⟩ | ⟨_, hzx⟩
          · exact ⟨y, mem_insert_self y X, Or.inl hzy.symm⟩
          · exact ⟨x, mem_insert_of_mem hx, Or.inl hzx.symm⟩
    have hle : k ≤ (insert y X).card := hG.2 ⟨insert y X, rfl, hcov⟩
    have hcard := Finset.card_insert_le y X
    omega
  · by_cases hy : y ∈ X
    · have hcov : ∀ z ∈ (Finset.univ : Finset A), dom G (insert x X) z := by
        intro z _
        obtain ⟨a, haX, haz⟩ := hX z (mem_univ _)
        rcases haz with rfl | hadj
        · exact ⟨a, mem_insert_of_mem haX, Or.inl rfl⟩
        · rcases hadj with hGadj | hedge
          · exact ⟨a, mem_insert_of_mem haX, Or.inr hGadj⟩
          · rw [edge_adj_iff] at hedge
            rcases hedge.1 with ⟨_, hzy⟩ | ⟨_, hzx⟩
            · exact ⟨y, mem_insert_of_mem hy, Or.inl hzy.symm⟩
            · exact ⟨x, mem_insert_self x X, Or.inl hzx.symm⟩
      have hle : k ≤ (insert x X).card := hG.2 ⟨insert x X, rfl, hcov⟩
      have hcard := Finset.card_insert_le x X
      omega
    · have hcov : ∀ z ∈ (Finset.univ : Finset A), dom G X z := by
        intro z _
        obtain ⟨a, haX, haz⟩ := hX z (mem_univ _)
        rcases haz with rfl | hadj
        · exact ⟨a, haX, Or.inl rfl⟩
        · rcases hadj with hGadj | hedge
          · exact ⟨a, haX, Or.inr hGadj⟩
          · rw [edge_adj_iff] at hedge
            rcases hedge.1 with ⟨hax, _⟩ | ⟨hay, _⟩
            · exact (hx (hax ▸ haX)).elim
            · exact (hy (hay ▸ haX)).elim
      have hle : k ≤ X.card := hG.2 ⟨X, rfl, hcov⟩
      omega

private lemma lift_critical_oriented {V : Type} [Fintype V] (F : SimpleGraph V) (k : ℕ)
    (G : SimpleGraph (V × Fin k)) (hk : 2 ≤ k)
    (hjoin : ∀ u v, (u = v ∨ F.Adj u v) → ∀ i j : Fin k, (u, i) = (v, j) ∨ G.Adj (u, i) (v, j))
    (hmatch : ∀ u v, u ≠ v → ¬ F.Adj u v → ∀ i : Fin k, ∃! j : Fin k, G.Adj (u, i) (v, j))
    (u v : V) (i j : Fin k) (huv : u ≠ v) (hFuv : ¬ F.Adj u v) (hGxy : ¬ G.Adj (u, i) (v, j))
    (S : Finset V) (hScard : S.card = k - 1)
    (hSdom : ∀ z ∈ (Finset.univ : Finset V), dom (F ⊔ SimpleGraph.edge u v) S z)
    (huS : u ∈ S) (hvNot : ¬ dom F S v) :
    ∃ X : Finset (V × Fin k), X.card = k - 1 ∧
      ∀ z ∈ (Finset.univ : Finset (V × Fin k)), dom (G ⊔ SimpleGraph.edge (u, i) (v, j)) X z := by
  obtain ⟨ju, hju_adj, _⟩ := hmatch u v huv hFuv i
  have hju_ne : ju ≠ j := fun h => hGxy (h ▸ hju_adj)
  let Rem : Finset (Fin k) := Finset.univ \ {j, ju}
  have hRem_card : Rem.card = k - 2 := by
    have hpair : ({j, ju} : Finset (Fin k)).card = 2 := Finset.card_pair hju_ne.symm
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpair]
  let S' : Finset V := S.erase u
  have hS'_card : S'.card = k - 2 := by
    rw [Finset.card_erase_of_mem huS, hScard]; omega
  have hcard_eq : Fintype.card S' = Fintype.card Rem := by
    rw [Fintype.card_coe, Fintype.card_coe, hS'_card, hRem_card]
  let e : S' ≃ Rem := Fintype.equivOfCardEq hcard_eq
  have hS'_disj : ∀ w : S', v ≠ w.1 ∧ ¬ F.Adj v w.1 := by
    intro w
    have hwS : w.1 ∈ S := mem_of_mem_erase w.2
    refine ⟨fun h => hvNot ⟨w.1, hwS, Or.inl h.symm⟩,
      fun h => hvNot ⟨w.1, hwS, Or.inr h.symm⟩⟩
  let pick : S' → V × Fin k := fun w =>
    (w.1, (hmatch v w.1 (hS'_disj w).1 (hS'_disj w).2 (e w).1).choose)
  have hpick_adj : ∀ w : S', G.Adj (pick w) (v, (e w).1) := by
    intro w
    exact ((hmatch v w.1 (hS'_disj w).1 (hS'_disj w).2 (e w).1).choose_spec.1).symm
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    exact Subtype.ext (congrArg Prod.fst hab)
  let Y : Finset (V × Fin k) := Finset.univ.image pick
  have hY_card : Y.card = k - 2 := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe, hS'_card]
  have hu_not_Y : (u, i) ∉ Y := by
    intro hmem
    obtain ⟨w, _, hw⟩ := mem_image.mp hmem
    have hwu : w.1 = u := congrArg Prod.fst hw
    have hw' : w.1 ∈ S.erase u := w.2
    rw [hwu] at hw'
    exact Finset.notMem_erase u S hw'
  refine ⟨insert (u, i) Y, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hu_not_Y, hY_card]; omega
  · rintro ⟨z, r⟩ _
    by_cases hzv : z = v
    · rw [hzv]
      by_cases hrj : r = j
      · rw [hrj]
        refine ⟨(u, i), mem_insert_self _ _, Or.inr (Or.inr ?_)⟩
        rw [edge_adj_iff]
        exact ⟨Or.inl ⟨rfl, rfl⟩, fun h => huv (congrArg Prod.fst h)⟩
      · by_cases hrju : r = ju
        · rw [hrju]
          exact ⟨(u, i), mem_insert_self _ _, Or.inr (Or.inl hju_adj)⟩
        · have hrRem : r ∈ Rem := by
            simp [Rem, hrj, hrju]
          let w : S' := e.symm ⟨r, hrRem⟩
          have hew : (e w).1 = r := by
            have := e.apply_symm_apply ⟨r, hrRem⟩
            exact congrArg Subtype.val this
          refine ⟨pick w, mem_insert_of_mem (mem_image.mpr ⟨w, mem_univ _, rfl⟩),
            Or.inr (Or.inl ?_)⟩
          have hadj := hpick_adj w
          rwa [hew] at hadj
    · by_cases hzu : z = u
      · rw [hzu]
        rcases hjoin u u (Or.inl rfl) i r with heq | hadj
        · exact ⟨(u, i), mem_insert_self _ _, Or.inl heq⟩
        · exact ⟨(u, i), mem_insert_self _ _, Or.inr (Or.inl hadj)⟩
      · obtain ⟨a, haS, haz⟩ := hSdom z (mem_univ _)
        have hazF : a = z ∨ F.Adj a z := by
          rcases haz with rfl | hadj
          · exact Or.inl rfl
          · rcases hadj with hFadj | hedge
            · exact Or.inr hFadj
            · rw [edge_adj_iff] at hedge
              rcases hedge.1 with ⟨_, hzv'⟩ | ⟨_, hzu'⟩
              · exact (hzv hzv').elim
              · exact (hzu hzu').elim
        by_cases hau : a = u
        · rw [hau] at hazF
          rcases hjoin u z hazF i r with heq | hadj
          · exact ⟨(u, i), mem_insert_self _ _, Or.inl heq⟩
          · exact ⟨(u, i), mem_insert_self _ _, Or.inr (Or.inl hadj)⟩
        · let w : S' := ⟨a, Finset.mem_erase.mpr ⟨hau, haS⟩⟩
          rcases hjoin w.1 z hazF (pick w).2 r with heq | hadj
          · exact ⟨pick w, mem_insert_of_mem (mem_image.mpr ⟨w, mem_univ _, rfl⟩), Or.inl heq⟩
          · exact ⟨pick w, mem_insert_of_mem (mem_image.mpr ⟨w, mem_univ _, rfl⟩), Or.inr (Or.inl hadj)⟩

private lemma critical_G {V : Type} [Fintype V] (F : SimpleGraph V) (k : ℕ)
    (G : SimpleGraph (V × Fin k)) (hk : 2 ≤ k) (hF : minD F Finset.univ k)
    (hG : minD G Finset.univ k)
    (hjoin : ∀ u v, (u = v ∨ F.Adj u v) → ∀ i j : Fin k, (u, i) = (v, j) ∨ G.Adj (u, i) (v, j))
    (hmatch : ∀ u v, u ≠ v → ¬ F.Adj u v → ∀ i : Fin k, ∃! j : Fin k, G.Adj (u, i) (v, j))
    (hcritF : critical F k) :
    critical G k := by
  rintro ⟨u, i⟩ ⟨v, j⟩ hxy hGxy
  have huv : u ≠ v ∧ ¬ F.Adj u v := by
    by_contra h
    push Not at h
    have hor : u = v ∨ F.Adj u v := by
      by_cases he : u = v
      · exact Or.inl he
      · exact Or.inr (h he)
    rcases hjoin u v hor i j with heq | hadj
    · exact hxy heq
    · exact hGxy hadj
  refine ⟨?_, minD_edge_lower G k hG (u, i) (v, j)⟩
  obtain ⟨S, hScard, hSdom⟩ := (hcritF u v huv.1 huv.2).1
  have hex_uncov : ∃ z : V, ¬ dom F S z := by
    by_contra hall
    push Not at hall
    have hle : k ≤ S.card := hF.2 ⟨S, rfl, fun z _ => hall z⟩
    omega
  obtain ⟨z, hzNot⟩ := hex_uncov
  obtain ⟨a, haS, haz⟩ := hSdom z (mem_univ _)
  have hedge : (SimpleGraph.edge u v).Adj a z := by
    rcases haz with rfl | hadj
    · exact (hzNot ⟨a, haS, Or.inl rfl⟩).elim
    · rcases hadj with hFadj | hedge
      · exact (hzNot ⟨a, haS, Or.inr hFadj⟩).elim
      · exact hedge
  rw [edge_adj_iff] at hedge
  rcases hedge.1 with ⟨hau, hzv⟩ | ⟨hav, hzu⟩
  · have huS : u ∈ S := hau ▸ haS
    have hvNot : ¬ dom F S v := hzv ▸ hzNot
    exact lift_critical_oriented F k G hk hjoin hmatch u v i j huv.1 huv.2 hGxy S hScard hSdom huS hvNot
  · have hvS : v ∈ S := hav ▸ haS
    have huNot : ¬ dom F S u := hzu ▸ hzNot
    have hcomm : G ⊔ SimpleGraph.edge (u, i) (v, j) = G ⊔ SimpleGraph.edge (v, j) (u, i) := by
      ext p q
      simp [SimpleGraph.sup_adj, edge_adj_iff]
      tauto
    rw [hcomm]
    have hSdom' : ∀ w ∈ (Finset.univ : Finset V), dom (F ⊔ SimpleGraph.edge v u) S w := by
      have hcommF : F ⊔ SimpleGraph.edge u v = F ⊔ SimpleGraph.edge v u := by
        ext p q; simp [SimpleGraph.sup_adj, edge_adj_iff]; tauto
      rwa [← hcommF]
    exact lift_critical_oriented F k G hk hjoin hmatch v u j i huv.1.symm
      (fun h => huv.2 h.symm) (fun h => hGxy h.symm) S hScard hSdom' hvS huNot

theorem main_of_transfer
    (htransfer : ∀ (V U : Type) [Fintype V] [Fintype U] (G : SimpleGraph V) (F : SimpleGraph U)
      (k : ℕ) (f : V → U), 0 < k → minD F Finset.univ k → prodBound F k →
      projects G F f k →
      (∀ X : Finset V, (∀ x, dom G X x) → k ≤ X.card) ∧ prodBound G k)
    (V : Type) [Fintype V] (F : SimpleGraph V) (k : ℕ) (G : SimpleGraph (V × Fin k))
    (hk : 2 ≤ k) (hF : minD F Finset.univ k)
    (hjoin : ∀ u v, (u = v ∨ F.Adj u v) → ∀ i j : Fin k, (u, i) = (v, j) ∨ G.Adj (u, i) (v, j))
    (hmatch : ∀ u v, u ≠ v → ¬ F.Adj u v → ∀ i : Fin k, ∃! j : Fin k, G.Adj (u, i) (v, j)) :
    minD G Finset.univ k ∧
    (∀ x y : V × Fin k, ∃ w, (x = w ∨ G.Adj x w) ∧ (y = w ∨ G.Adj y w)) ∧
    (critical F k → critical G k) ∧ (prodBound F k → prodBound G k) := by
  have hG := minD_G F k G hk hF hjoin hmatch
  refine ⟨hG, pairwise_link F k G hjoin hmatch, critical_G F k G hk hF hG hjoin hmatch, ?_⟩
  intro hprodF
  exact (htransfer (V × Fin k) V G F k Prod.fst (by omega) hF hprodF
    (projects_fst F k G hk hmatch)).2

end CliqueInflationAux

theorem Conjectures.Vizing.CliqueInflationWithComplementMatchings : (by
  classical
  exact
    let dom {A : Type} (K : SimpleGraph A) (X : Finset A) (z : A) :=
      ∃ u ∈ X, u = z ∨ K.Adj u z
    let minD {A : Type} (K : SimpleGraph A) (T : Finset A) (n : ℕ) :=
      IsLeast {l : ℕ | ∃ X : Finset A, X.card = l ∧ ∀ z ∈ T, dom K X z} n
    let prodBound {A : Type} (K : SimpleGraph A) (n : ℕ) :=
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (A × W)),
        minD H Finset.univ h → (∀ z, dom (K.boxProd H) D z) → n * h ≤ D.card
    let critical {A : Type} [Fintype A] (K : SimpleGraph A) (n : ℕ) :=
      ∀ u v : A, u ≠ v → ¬ K.Adj u v → minD (K ⊔ SimpleGraph.edge u v) Finset.univ (n-1)
    ∀ (V : Type) [Fintype V] (F : SimpleGraph V) (k : ℕ) (G : SimpleGraph (V × Fin k)),
      2 ≤ k → minD F Finset.univ k →
      (∀ u v, (u = v ∨ F.Adj u v) → ∀ i j : Fin k, (u,i) = (v,j) ∨ G.Adj (u,i) (v,j)) →
      (∀ u v, u ≠ v → ¬ F.Adj u v → ∀ i : Fin k, ∃! j : Fin k, G.Adj (u,i) (v,j)) →
      minD G Finset.univ k ∧
      (∀ x y : V × Fin k, ∃ w, (x = w ∨ G.Adj x w) ∧ (y = w ∨ G.Adj y w)) ∧
      (critical F k → critical G k) ∧ (prodBound F k → prodBound G k)) := by
  classical
  exact CliqueInflationAux.main_of_transfer Conjectures.Vizing.LightColumnFibreProjectionTransfer
