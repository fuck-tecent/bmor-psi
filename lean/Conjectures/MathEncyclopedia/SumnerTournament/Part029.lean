import Conjectures.MathEncyclopedia.SumnerTournament.Part028

section
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem chargeExact (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    {X : Finset W} {r : W} (rx : r ∈ X)
    (notLeaf : r ∉ outLeaves (flip D) (reach (flip D) X r)) :
    (outLeaves (flip D) (reach (flip D) X r)).card ≤
      (negativeLeaves D X r).card + (missed D X r).card := by
  classical
  let I := reach (flip D) X r
  let L := outLeaves (flip D) I
  let J := negativeLeaves D X r
  let M := missed D X r
  let F := L \ J
  have orient : ∀ ⦃x y⦄, flip D x y → T.Adj x y ∧ ¬flip D y x :=
    fun _ _ a => ⟨ori.reverse.edge a,ori.reverse.no a⟩
  obtain ⟨par,rank,_,arc⟩ := Outward.parent tree orient (reach_outward (D:=flip D) rx)
  have extra : ∀ z ∈ F, ∃ b ∈ M, D z b := by
    intro z hz
    obtain ⟨l,no⟩ := mem_sdiff.mp hz
    have nr : z ≠ r := by rintro rfl; exact notLeaf l
    have zi : z ∈ I := outLeaves_subset l
    have zx := reach_subset zi
    have src := (outLeaves_reach zi).mp l
    obtain ⟨b,bx,zb,bi⟩ : ∃ b ∈ X, D z b ∧ b ∉ I := by
      by_contra! all
      apply no
      obtain ⟨y,yi,d⟩ := (reach_outward (D:=flip D) rx).incoming z zi nr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨zx,nr,?_,?_⟩,y,reach_subset yi,d⟩
      · rintro ⟨b,hb,db⟩
        exact src ⟨b,hb,db⟩
      · intro a ha b hb da db
        have ai := all a ha da
        have bi := all b hb db
        exact ((arc a ai z zi).mp da).2.symm.trans ((arc b bi z zi).mp db).2
    have av : Disjoint I (B z b) := reach_away cut ori.reverse zb zi bi
    have bo : b ∉ reach D X r := by
      intro h
      have zo := cross_reach ori cut zb (disjoint_left.mp av (reach_root rx)) h
      have m := mem_inter.mpr ⟨zo,zi⟩
      rw [reaches_meet tree cut ori rx,mem_singleton] at m
      exact nr m
    have bm : b ∈ M := miss_iff.mpr ⟨bx,bo,bi⟩
    exact ⟨b,bm,zb⟩
  have bound : F.card ≤ (M).card := by
    let _ : Nonempty W := ⟨r⟩
    choose! f fm fd using extra
    have inj : Set.InjOn f (↑F : Set W) := by
      intro x hx y hy eq
      have xi : x ∈ I := outLeaves_subset (mem_sdiff.mp hx).1
      have yi : y ∈ I := outLeaves_subset (mem_sdiff.mp hy).1
      have no : f x ∉ I := (miss_iff.mp (show f x ∈ M from fm x hx)).2.2
      have av : Disjoint I (B x (f x)) := reach_away cut ori.reverse (fd x hx) xi no
      have d := fd y hy
      rw [←eq] at d
      have c := cut (ori.edge (fd x hx))
      exact (c.cross c.inside (disjoint_left.mp av yi) (ori.edge d).symm).2.symm
    have eq := card_image_of_injOn inj
    rw [←eq]
    exact card_le_card (image_subset_iff.mpr fm)
  have le := le_card_sdiff J L
  change L.card ≤ J.card + M.card
  unfold F at bound
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sourceNeighbour [DecidableRel R] (h : Bad T B D R U N)
    (src : ∀ z, ¬D z o) (e : D o u) (half : 2*(B o u).card ≤ N+1) (mixed : ∃ y, D u y)
    (comp : Quota (N+1) D R (B u o) {o} (reachQuota D (B u o) o)) :
    (B o u).card ≤ reachQuota D (B u o) o ∧
    (low (flip R) U N).card + reachQuota D (B u o) o + 6 ≤ 2*(B u o).card := by
  let X := B u o
  let J := negativeLeaves (flip D) X o
  let a := reachQuota D X o
  have ox : o ∈ X := (h.cut (h.ori.edge e).symm).inside
  have small : a ≤ X.card-2 := (quota_bound h.tree h.ori h.cut ox).trans (Nat.sub_le _ _)
  have pos := card_pos.mpr (show (B o u).Nonempty from ⟨_,(h.cut (h.ori.edge e)).inside⟩)
  have le : a=0 ∨ a<J.card := by
    have i := card_le_card (outLeaves_subset.trans
      (sink_single (D:=flip D) (S:=X) (top:=o) (fun z _ => src z)) :
      outLeaves (flip D) (reach (flip D) X o) ⊆ _)
    rw [card_singleton] at i
    by_cases m : o ∈ outLeaves D (reach D X o)
    · have sink := (outLeaves_reach (reach_root ox)).mp m
      have l := card_le_card (outLeaves_subset.trans
        (sink_single (D:=D) (S:=X) (top:=o) (fun z hz d => sink ⟨z,hz,d⟩)) :
        outLeaves D (reach D X o) ⊆ _)
      rw [card_singleton] at l
      left; unfold a reachQuota;omega
    have k := chargeExact h.tree h.ori.reverse h.cut ox m
    rw [missed_reverse] at k
    change (outLeaves D (reach D X o)).card ≤ J.card + (missed D X o).card at k
    unfold a reachQuota
    omega
  have aj : a ≤ J.card := by omega
  obtain ⟨lower,_,_,upper⟩ := neighbour h e half mixed comp small aj
  change (B o u).card ≤ a at lower
  exact ⟨lower,upper (show a < J.card by omega)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balancedSink (h : Bad T B D R U N) (src : ∀ z, ¬D z o) (e : D o u)
    (equal : 2*(B o u).card = N+1) : ∀ z, ¬D u z := by
  classical
  by_contra! child
  have b := opposite_card h.tree h.cut (h.ori.edge e)
  rw [h.order] at b
  have ox := (h.cut (h.ori.edge e).symm).inside
  obtain ⟨q,bound⟩ := reach_lemma h.tree h.ori h.ih ox (by omega)
  have le := (sourceNeighbour h src e equal.le child q).1
  omega
end SumnerCut.Mixed
end
