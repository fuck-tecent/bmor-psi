import Conjectures.MathEncyclopedia.SumnerTournament.Part061

section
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
variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sinkCheap (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (sink : ∀ z, ¬D u z)
    (lo : 3 ≤ (B o u).card) (half : 2*(B o u).card ≤ N+1)
    (mid : (group B o (rest D o v u)).card < (B o u).card)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v) q)
    (cheap : q+(B o u).card ≤ (B o v).card+3) :
    Quota (N+1) D R (B v o) {o} 0 := by
  intro U A t sub big many
  let s := (group B o (rest D o v u)).card
  have n : N=(B o v).card+(B o u).card+s := one_drop h src av a ne
  have c := opposite_card h.tree h.cut (h.ori.edge av)
  rw [h.order] at c
  have sc : (B v o).card = (B o u).card+s+1 := by omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have os := (h.cut (h.ori.edge av).symm).inside
  obtain ⟨e,qe,_,cap,_,_⟩ := innerLeaves h a sx os half
  have d := dims h a
  rw [sinkSide sink,card_empty] at d
  by_cases high : ∃ x ∈ A, (B v o).card+q ≤ (wins R U x).card+1
  · obtain ⟨x,j,l⟩ := high
    exact sourceQ h src av t big qi (sub j) j l
  push Not at high
  have pos := card_pos.mpr (show (B o v).Nonempty from ⟨_,(h.cut (h.ori.edge av)).inside⟩)
  apply sinkRest h a sink os sx sc (by omega) t big qe sub Subset.rfl (by change s < _ at mid;omega)
  intro x j
  have := high x j
  have g := t.degrees (sub j)
  omega

set_option maxHeartbeats 4000000 in
theorem twoSinks (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (sink : ∀ z, ¬D u z) (sv : ∀ z, ¬D v z)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (upper : (B o u).card ≤ 2*(group B o (rest D o v u)).card)
    (mid : (group B o (rest D o v u)).card < (B o u).card) : False := by
  let s := (group B o (rest D o v u)).card
  let M := (B o v).card
  let K := (B o u).card
  let X := reachQuota D (B o v) v
  let Y := reachQuota D (B o u) u
  have n : N=M+K+s := one_drop h src av a ne
  have half' : 2*(B o u).card ≤ N+1 := by omega
  obtain ⟨q,qi,le,lt⟩ := listOrder h a ne half' mid.le
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  obtain ⟨b,bi,be,bt⟩ := listOrder h av ne.symm half (by rw [eqr];omega)
  rw [eqr] at bt
  have high : (B o v).card+3 < q+(B o u).card := by
    by_contra! c
    obtain ⟨z,zz⟩ := mixedOfZero h av half (sinkCheap h src av a ne sink lo half' mid qi c)
    exact sv z zz
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have lq := quotaFloor h src av half xh dx qi
  have lb := quotaFloor h src a half' xh dx bi
  have lx := sinkLimit h src av sv half xh dx du qi (by omega)
  have ly := sinkLimit h src a sink half' xh dx du bi (by omega)
  have cy := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change q ≤ Y at le
  change q ≤ max (Y-s) (s-2) at lt
  change b ≤ X at be
  change b ≤ max (X-s) (s-2) at bt
  change Y ≤ K-2 at cy
  change 2*M ≤ _ at half
  change 3 ≤ K at lo
  change K ≤ M at major
  change K ≤ 2*s at upper
  change M+3 < q+K at high
  change q > X+r+1 ∨ N+2*X+1 < 2*M+r+2*q at lx
  change b > Y+r+1 ∨ N+2*Y+1 < 2*K+r+2*b at ly
  have c : q ≤ s-2 := by omega
  have d : X < q ∨ N+1 < 2*M+r := by omega
  omega
end SumnerCut.Mixed
end
