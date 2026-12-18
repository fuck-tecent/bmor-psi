import Conjectures.MathEncyclopedia.SumnerTournament.Part020

section
open SimpleGraph Digraph


open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
namespace SumnerCut

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma exists_orientedTree_of_acyclic {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (D : Digraph W) {H : SimpleGraph W} (hH : H.IsAcyclic) (hO : D.IsOrientation H) :
    ∃ D' : Digraph W, (∀ u v, D.Adj u v → D'.Adj u v) ∧ (∃ T : SimpleGraph W, T.IsTree ∧ D'.IsOrientation T) := by
  classical
  have htop : (⊤ : SimpleGraph W).Connected := SimpleGraph.connected_top
  obtain ⟨F, hHF, _, hFtree⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hH
  let e := Fintype.equivFin W
  let D' : Digraph W := ⟨fun u v =>
    if H.Adj u v then D.Adj u v
    else F.Adj u v ∧ (e u).val < (e v).val⟩
  refine ⟨D', ?_, F, hFtree, ?_, ?_⟩
  · intro u v huv
    have hHuv : H.Adj u v := hO.1 u v huv
    simp [D', hHuv, huv]
  · intro u v huv
    dsimp [D'] at huv
    split_ifs at huv with hHuv
    · exact hHF hHuv
    · exact huv.1
  · intro u v hFuv
    dsimp [D']
    by_cases hHuv : H.Adj u v
    · have hHvu : H.Adj v u := hHuv.symm
      simp only [hHuv, hHvu, ↓reduceIte]
      exact hO.2 u v hHuv
    · have hHvu : ¬ H.Adj v u := fun h => hHuv h.symm
      have hFvu : F.Adj v u := hFuv.symm
      have hne : u ≠ v := F.ne_of_adj hFuv
      have hne' : (e u).val ≠ (e v).val := fun h => hne (e.injective (Fin.ext h))
      simp only [hHuv, hHvu, ↓reduceIte, hFuv, hFvu, true_and]
      omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Previous (n : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → m < n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2*m-2 → G.IsTournament → Embeds D G

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem previous_forest {W V : Type} [DecidableEq V] [Nonempty V]
    {D : Digraph W} {R : V → V → Prop} {T : SimpleGraph W} {n : ℕ}
    (prev : Previous n) (tree : T.IsTree) (orient : D.IsOrientation T) :
    Smaller n D.Adj R := by
  classical
  let z : V := Classical.arbitrary V
  intro X E lt tour wide single
  by_cases big : 2 ≤ X.card
  · let I : Digraph ↥X := ⟨fun i j => D.Adj i.val j.val⟩
    have hi : I.IsOrientation (T.induce (↑X : Set W)) :=
      ⟨fun a b => orient.1 a b,fun a b => orient.2 a b⟩
    have : Nonempty ↥X := by
      obtain ⟨x,h⟩ := card_pos.mp (show 0 < X.card by omega)
      exact ⟨⟨x,h⟩⟩
    obtain ⟨Q,extend,ht⟩ := exists_orientedTree_of_acyclic I (tree.isAcyclic.induce _) hi
    obtain ⟨U,sub,sz⟩ := exists_subset_card_eq wide
    let H : Digraph ↥U := ⟨fun i j => R i.val j.val⟩
    have h : H.IsTournament :=
      ⟨fun x => tour.irrefl (sub x.property),fun x y ne =>
        tour.arc (sub x.property) (sub y.property) (fun e => ne (Subtype.ext e))⟩
    obtain ⟨g,inj⟩ := prev X.card big lt Q (Fintype.card_coe X) ht H
      ((Fintype.card_coe U).trans sz) h
    let f : W → V := fun i => if p : i ∈ X then (g ⟨i,p⟩).val else z
    have atX (i : W) (hi : i ∈ X) : f i = (g ⟨i,hi⟩).val := dif_pos hi
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro i hi j hj e
      rw [atX _ hi,atX _ hj] at e
      exact congrArg Subtype.val (inj (Subtype.ext e))
    · intro i j hi hj edge
      rw [atX _ hi,atX _ hj]
      exact g.map_adj' (extend ⟨i,hi⟩ ⟨j,hj⟩ edge)
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rw [atX _ hi]
      exact sub (g ⟨i,hi⟩).property
  · have sm : X.card ≤ E.card := by
      by_cases h : X.card = 1
      · have := card_pos.mpr (single h)
        omega
      · omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α:=↥X) (β:=↥E)
      (by simpa using sm)
    let f : W → V := fun i => if p : i ∈ X then (g ⟨i,p⟩).val else z
    have atX (i : W) (hi : i ∈ X) : f i = (g ⟨i,hi⟩).val := dif_pos hi
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro i hi j hj e
      rw [atX _ hi,atX _ hj] at e
      exact congrArg Subtype.val (g.injective (Subtype.ext e))
    · intro i j hi hj e
      have := one_lt_card.mpr ⟨i,hi,j,hj,T.ne_of_adj (orient.1 i j e)⟩
      omega
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rw [atX _ hi]
      exact (g ⟨i,hi⟩).property

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure First {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) (B : W → W → Finset W) (D : Digraph W)
    (R : V → V → Prop) (N : ℕ) : Prop where
  tree : T.IsTree
  orient : D.IsOrientation T
  branches : Branches T B
  tournament : Tournament R univ
  order : Fintype.card W = N+1
  host : Fintype.card V = 2*N
  bound : 1 ≤ N
  ih : Smaller (N+1) D.Adj R
  missing : ¬ Fits D.Adj R univ univ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem First.reverse {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {B : W → W → Finset W} {D : Digraph W}
    {R : V → V → Prop} {N : ℕ} (a : First T B D R N) :
    First T B (⟨flip D.Adj⟩ : Digraph W) (flip R) N := by
  refine ⟨a.tree,⟨fun _ _ e => (a.orient.1 _ _ e).symm,?_⟩,
    a.branches,a.tournament.reverse,a.order,a.host,a.bound,a.ih.reverse,?_⟩
  · intro x y e
    exact a.orient.2 y x e.symm
  · rintro ⟨f,h,k⟩
    exact a.missing ⟨f,h.reverse,k⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reduction
    (obstruction : ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
      (T : SimpleGraph W) (B : W → W → Finset W) (D : Digraph W)
      (R : V → V → Prop) (N : ℕ), First T B D R N →
        ∀ o, Centroid T B o → False) :
    Target := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn W _ _ D _ card tree V _ _ G _ sz tour
    obtain ⟨T,ht,orient⟩ := tree
    obtain ⟨B,b⟩ := exists_branches ht
    obtain ⟨o,c⟩ := centroid ht b
    have prev : Previous n := fun m ge lt => ih m lt ge
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have small : Smaller n D.Adj G.Adj := previous_forest prev ht orient
    by_cases he : Fits D.Adj G.Adj univ univ
    · obtain ⟨f,a,_⟩ := he
      refine ⟨⟨f,fun {i j} e => a.arcs (mem_univ i) (mem_univ j) e⟩,?_⟩
      intro i j e
      exact a.inj (mem_univ i) (mem_univ j) e
    · have tr : Tournament G.Adj univ := ⟨fun x _ => tour.1 x,fun x _ y _ => tour.2 x y⟩
      exact (obstruction T B D G.Adj (n-1)
        ⟨ht,orient,b,tr,by omega,by omega,by omega, by rwa [Nat.sub_add_cancel (by omega)],he⟩ o c).elim

end SumnerCut
end
