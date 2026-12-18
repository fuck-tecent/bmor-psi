import Conjectures.MathEncyclopedia.SumnerTournament.Part027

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem neighbour [DecidableRel R] (h : Bad T B D R U N)
    (e : D o u) (half : 2*(B o u).card ≤ N+1) (mixed : ∃ y, D u y)
    (comp : Quota (N+1) D R (B u o) {o} A) (small : A ≤ (B u o).card-2)
    (leaves : A ≤ (negativeLeaves (flip D) (B u o) o).card) :
    (B o u).card ≤ A ∧
    (low (flip R) U N).card + 2*(negativeLeaves (flip D) (B u o) o).card <
      2*(side (flip D) B u).card ∧
    (low (flip R) U N).card+A+4 ≤ 2*(B u o).card ∧
    (A < (negativeLeaves (flip D) (B u o) o).card →
      (low (flip R) U N).card+A+6 ≤ 2*(B u o).card) := by
  obtain ⟨y,d⟩ := mixed
  have pos := card_pos.mpr (show (side D B u).Nonempty from
    ⟨y,group_roots h.cut (adj h) (kid.mpr d)⟩)
  have b := opposite_card h.tree h.cut (h.ori.edge e)
  rw [h.order] at b
  have ord := sizes h u
  let K := (kids (flip D) u).erase o
  let s := (group B u K).card
  have split : (side (flip D) B u).card = (B u o).card+s := sizeBranch h.rev e
  have bound (x) (m : x ∈ kids D u) : 2*(B u x).card ≤ N+1 := by
    have ne : x ≠ o := by rintro rfl;exact h.ori.no e (kid.mp m)
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) (adj h x m) ne)
    omega
  have maxi : ∀ x, T.Adj u x → (B u x).card ≤ (B u o).card := by
    intro x hx
    by_cases ne : x=o
    · rw [ne]
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) hx ne)
    omega
  let a := max (A-s) (s-2)
  have qi : Quota (N+1) D R (side (flip D) B u) (kids (flip D) u) a :=
    (appendQ h.rev (o:=u) (u:=o) e comp.reverse (tailQ h.rev (erase_subset _ _))).reverse
  have qo : Quota (N+1) D R (side D B u) (kids D u) ((side D B u).card-2) :=
    tailQ h (Subset.refl _)
  have ai : a < (side (flip D) B u).card := by unfold a;omega
  have jump' := twoLists h qi qo ai (by omega) maxi
  have aa : a+s=A ∧ 2*s+3 ≤ A := by unfold a at *;omega
  let H := low (flip R) U N
  let J := negativeLeaves (flip D) (B u o) o
  have cap : H.card + 2*J.card < 2*(side (flip D) B u).card := by
    by_contra! hi
    have mx : ∀ x ∈ kids (flip D) u, (B u x).card ≤ (B u o).card :=
      fun x m => maxi x (adj h.rev x m)
    have sub : H ⊆ low (flip R) U ((side D B u).card+((side D B u).card-2)) := by
      intro z hz
      obtain ⟨zu,c⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨zu,le_trans (by omega) c⟩
    have j := jumpOn h.rev (o:=u) (u:=o) e mx qo.reverse (by
      change (side D B u).card-2 < (side D B u).card;omega) qi.reverse sub hi
      (trimNeg h.rev (o:=u) (u:=o) e) (fun _ _ hz => (mem_filter.mp hz).2)
    unfold J at *
    omega
  have lower : (B o u).card ≤ A := by
    by_contra! lt
    have cover : U ⊆ H ∪ low R U ((side (flip D) B u).card+a) := by
      intro z hz
      have deg := h.tour.degrees hz
      rw [h.host] at deg
      by_cases c : N ≤ (wins R U z).card
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,c⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,by omega⟩)
    have count := (card_le_card cover).trans (card_union_le _ _)
    rw [h.host] at count
    have desc := descent h pos bound qi ai
    omega
  change A ≤ J.card at leaves
  exact ⟨lower,cap,by change H.card+_+_ ≤ _;omega,fun (l : A < J.card) => by change H.card+_+_ ≤ _;omega⟩
end SumnerCut.Mixed
end
