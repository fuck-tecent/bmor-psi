import Conjectures.MathEncyclopedia.SumnerTournament.Part039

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem listOrder (a : D o u) (ne : u ≠ v) (half : 2*(B o u).card ≤ N+1)
    (sm : (group B o (rest D o v u)).card ≤ (B o u).card) :
    ∃ q, Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v) q ∧
      q ≤ reachQuota D (B o u) u ∧
      q ≤ max (reachQuota D (B o u) u - (group B o (rest D o v u)).card)
        ((group B o (rest D o v u)).card-2) := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have more := fun x m => adj h x (sub m)
  have sep : Disjoint ({u} : Finset W) (rest D o v u) := by simp [rest]
  have link := group_unlinked h.tree h.cut one h.ori more sep
  rw [group_single] at link
  have ds := (split_rest h a ne).2
  have base := (h.cut (h.ori.edge a)).inside
  have l := marked_root_quota h.tree h.ori h.ih base half
  have r := tailQ h sub
  have q1 := l.append r (singleton_subset_iff.mpr base) (group_roots h.cut more) ds link
  have q2 := r.append l (group_roots h.cut more) (singleton_subset_iff.mpr base) ds.symm
    (fun _ _ i j => (link j i).symm)
  rw [union_comm,union_comm _ ({u} : Finset W)] at q2
  have m := mem_erase.mpr ⟨ne,kid.mpr a⟩
  rw [singleton_union,←group_insert,rest,insert_erase m] at q1 q2
  by_cases le : (group B o (rest D o v u)).card-2 ≤ reachQuota D (B o u) u
  · exact ⟨_,q1, max_le (Nat.sub_le _ _) le,le_rfl⟩
  refine ⟨_,q2,?_,?_⟩ <;> unfold rest at * <;> omega

end SumnerCut.Mixed
end
