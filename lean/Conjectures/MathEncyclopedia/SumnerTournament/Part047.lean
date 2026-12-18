import Conjectures.MathEncyclopedia.SumnerTournament.Part046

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
omit [DecidableEq V] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sinkSide (sink : ∀ z, ¬D u z) : side D B u = ∅ := by
  have l : kids D u = ∅ := eq_empty_iff_forall_notMem.mpr fun z j => sink z (kid.mp j)
  rw [side,l,group_zero]

variable (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sinkRest [DecidableRel R] (a : D o u) (sink : ∀ z, ¬D u z)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (small : S.card < N+1) (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    {L : Finset V} (lu : L ⊆ U) (la : L ⊆ A)
    (many : 2*s+2 ≤ L.card) (pred : ∀ y ∈ L, S.card+e ≤ (wins (flip R) U y).card+1) :
    Roots D R S {o} U A := by
  let Z := insert u (S \ B o u)
  have c := h.cut (h.ori.edge a)
  have zo : o ∈ Z := mem_insert_of_mem (mem_sdiff.mpr ⟨os,c.outside⟩)
  have zu : u ∈ Z := mem_insert_self _ _
  have only (z) (m : z ∈ Z) (j : z ∈ B o u) : z=u :=
    (mem_insert.mp m).resolve_right fun k => (mem_sdiff.mp k).2 j
  have eq : B o u ∪ Z = S := by
    ext x
    simp only [Z,mem_union,mem_insert,mem_sdiff]
    by_cases i : x ∈ B o u
    · simp [i,sx i]
    have ne : x ≠ u := by rintro rfl;exact i c.inside
    simp [i,ne]
  have zc : Z.card ≤ s+2 := by
    have l := card_sdiff_of_subset sx
    have p := card_pos.mpr (show (B o u).Nonempty from ⟨_,c.inside⟩)
    exact (card_insert_le _ _).trans (by omega)
  have p := card_pos.mpr (show (B o u).Nonempty from ⟨_,c.inside⟩)
  obtain ⟨g,cg,gl⟩ := h.ih Z L (by omega) (t.restrict lu) (by omega) (fun _ => card_pos.mp (by omega))
  have sp := spare t (lu (gl (mem_image_of_mem _ zu))) (mem_image_of_mem g zu)
  rw [cg.size] at sp
  have d := pred _ (gl (mem_image_of_mem _ zu))
  have si := dims h a
  rw [sinkSide sink,card_empty] at si
  obtain ⟨l,cl,ll,m,_⟩ := fork h a t zo zu cg (gl.trans lu) only qi
    (by omega) (by omega) (by rw [sinkSide sink,card_empty];omega) (la (gl (mem_image_of_mem _ zo)))
  rw [eq] at cl ll
  exact ⟨l,cl,ll,by simpa using m⟩

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem largeScore [DecidableRel R] : ∃ x ∈ H, N ≤ (wins R H x).card := by
  by_contra! low
  have sum := SumnerSinkPairs.internal H (wins R H) (winsArc h.tour Subset.rfl)
    (fun x hx m => h.tour.irrefl hx (mem_filter.mp m).2)
  have l : (∑ x ∈ H, ((wins R H x ∩ H).card:ℤ)) ≤ ∑ _ ∈ H, ((N:ℤ)-1) := by
    apply sum_le_sum
    intro x hx
    have le := card_le_card (show wins R H x ∩ H ⊆ wins R H x from inter_subset_left)
    have := low x hx
    omega
  rw [sum_const,nsmul_eq_mul] at l
  have c : (H.card:ℤ) = 2*(N:ℤ) := by have := h.host;omega
  have p : 0 < (N:ℤ) := by have := h.positive;omega
  rw [c] at sum l
  nlinarith
end SumnerCut.Mixed
end
