import Conjectures.MathEncyclopedia.SumnerTournament.Part043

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem plantSource [DecidableRel R] (src : ∀ z, ¬D z o)
    (os : o ∈ S) (a : D o u) (us : u ∈ S) (t : Tournament R A)
    (many : S.card+reachQuota D S o ≤ A.card) :
    ∃ f, CopyOn D R (reach D S o) f ∧ (reach D S o).image f ⊆ A ∧
      A.card-2 ≤ 2*(wins R A (f u)).card := by
  have pos := card_pos.mpr (show S.Nonempty from ⟨_,os⟩)
  have r := reach_step (reach_root os) us a
  have i : reach (flip D) S o ⊆ reach D S o :=
    (sink_single (D:=flip D) (fun z _ => src z)).trans (singleton_subset_iff.mpr (reach_root os))
  have cd : (missed D S o).card = S.card-(reach D S o).card := by
    unfold missed
    have eq := card_sdiff_of_subset (union_subset (show reach D S o ⊆ S from reach_subset) (show reach (flip D) S o ⊆ S from reach_subset))
    conv_rhs at eq => rw [union_eq_left.mpr i]
    convert eq using 1
    congr!
  have l := terminal_pos h.ori.reverse h.tree h.cut os
  have ss := card_le_card (show reach D S o ⊆ S from reach_subset)
  have d : ∀ ⦃x y⦄, D x y → T.Adj x y ∧ ¬D y x := fun _ _ b => ⟨h.ori.edge b,h.ori.no b⟩
  unfold reachQuota at many
  obtain ⟨g,cg,gu,fw⟩ := Outward.plant h.tree d (reach_outward os) t u r
    (card_pos.mp (by omega)) (by omega)
  exact ⟨g,cg,gu,fw a⟩

variable [DecidableRel R]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem simpleFan (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (t : Tournament R U) (big : N+1+(B v o).card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (rs : s = (group B o (rest D o v u)).card)
    {x y : V} (xa : x ∈ A) (xu : x ∈ U) (yx : y ∈ wins R U x)
    (deg : 2*s+1 ≤ (wins R U x).card) {δ : ℕ} (ds : δ ≤ s)
    (share : δ=0 ∨ s+δ ≤ (wins R U x ∩ wins R U y).card)
    (out : 2*(side D B u).card+s ≤ (wins R U y).card)
    (pred : (group B u (ins D o u)).card+e+s+1 ≤ (wins (flip R) U y).card+δ) :
    Roots D R (B v o) {o} U A := by
  subst s
  have cg : CopyOn D R (insert u ∅) (fun _ => y) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_insert, notMem_empty, or_false] at r l
      subst i;subst j;exact (h.ori.irr u d).elim
  exact fan h src av a ne t big qi rfl rfl xa xu (empty_subset _) cg
    (by simpa using yx) (by simpa using deg) ds (by simpa using share) (Or.inr ⟨out,pred⟩)

end SumnerCut.Mixed
end
