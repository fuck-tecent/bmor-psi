import Conjectures.MathEncyclopedia.SumnerTournament.Part048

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
theorem mixedCap [DecidableRel R] (h : Bad T B D R U N)
    (e : D o u) (half : 2*(B o u).card ≤ N+1) (mixed : ∃ y, D u y)
    (cap : ∀ x ∈ U, (wins R U x).card+A+2 ≤ N+(B o u).card)
    (comp : Quota (N+1) D R (B u o) {o} A) (small : A ≤ (B u o).card-2)
    : False := by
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
  obtain ⟨x,m,dx⟩ := largeScore h
  have deg := h.tour.degrees m
  rw [h.host] at deg
  have c := cap x m
  have l := gap h m qi qo (by omega)
  omega
end SumnerCut.Mixed
end
