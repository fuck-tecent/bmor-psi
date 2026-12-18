import Conjectures.MathEncyclopedia.SumnerTournament.Part040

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem leafTotal (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (a : T.Adj u w) (sx : B u w ⊆ S) (no : o ∉ B u w) :
    reachQuota D (B u w) w ≤ (neg D S o).card+(negativeLeaves (flip D) S o).card := by
  let X := B u w
  let M := missed D X w
  let I := reach (flip D) X w
  let K := M.filter (fun b => ∃ z ∈ I, z ≠ w ∧ D z b)
  have km : K ⊆ M := filter_subset _ _
  have d := cut a
  have wx : w ∈ X := d.inside
  have closed : ∀ z ∈ X, z ≠ w → ∀ b ∈ S, T.Adj z b → b ∈ X := by
    intro z hz ne b _ e
    by_contra n
    exact ne (d.cross hz n e).1
  have l := count_inward tree ori cut wx sx (Or.inl no) closed
    (show M \ K ⊆ missed D X w from sdiff_subset) (t:=w) (by
      intro z zi ne b hb e
      exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,z,zi,ne,e⟩))
  have r := count_inward tree ori.reverse cut wx sx (Or.inl no) closed
    (show K ⊆ missed (flip D) X w by rw [missed_reverse];exact km) (t:=w) (by
      intro x xo _ b hb bx
      obtain ⟨bm,z,zi,nz,zb⟩ := mem_filter.mp hb
      have av := reach_away cut ori.reverse zb zi (miss_iff.mp bm).2.2
      have c := cut (ori.edge zb)
      have out : x ∉ B z b := by
        apply reach_induction (D:=D) (S:=X) (top:=w) (P:=fun y => y ∉ B z b)
          (disjoint_left.mp av (reach_root wx)) _ xo
        intro i j _ hj ij ih m
        exact (miss_iff.mp bm).2.1 (by
          by_cases e : j=b
          · exact e ▸ hj
          exact (e (c.cross m ih (ori.edge ij).symm).1).elim)
      have e := (c.cross c.inside out (ori.edge bx)).2
      have k := mem_inter.mpr ⟨show z ∈ reach D X w from e ▸ xo,zi⟩
      rw [reaches_meet tree cut ori wx,mem_singleton] at k
      exact nz k)
  rw [if_pos rfl,card_sdiff_of_subset km] at l
  rw [if_pos rfl,missed_reverse] at r
  have ll := card_le_card (show negativeLeaves D S o ⊆ neg D S o from filter_subset _ _)
  change (outLeaves D (reach D X w)).card + K.card ≤ (negativeLeaves (flip D) S o).card+M.card+1 at r
  change (outLeaves (flip D) I).card + (M.card-K.card) ≤ (negativeLeaves D S o).card+M.card+1 at l
  change (outLeaves D (reach D X w)).card + (outLeaves (flip D) I).card-M.card-2 ≤ _
  omega

variable (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sinkLeaves (a : D o u) (sink : ∀ z, ¬D u z)
    (sx : B o u ⊆ S) :
    reachQuota D (B o u) u ≤ (neg D S o).card := by
  have c := h.cut (h.ori.edge a)
  have i := count_inward h.tree h.ori h.cut c.inside sx (Or.inl c.outside)
    (by
      intro z hz ne b _ e
      by_contra no
      exact ne (c.cross hz no e).1) (empty_subset _) (t:=u) (by simp)
  rw [if_pos rfl,card_empty] at i
  have l := card_le_card (show outLeaves D (reach D (B o u) u) ⊆ ({u} : Finset W) from
    outLeaves_subset.trans (sink_single (fun z _ => sink z)))
  rw [card_singleton] at l
  have j := card_le_card (show negativeLeaves D S o ⊆ neg D S o from filter_subset _ _)
  unfold reachQuota
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem innerLeaves (a : D o u) (sx : B o u ⊆ S)
    (os : o ∈ S) (half : 2*(B o u).card ≤ N+1) :
    ∃ e, Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e ∧
      (∀ w ∈ ins D o u, reachQuota D (B u w) w ≤ e) ∧
      e ≤ (group B u (ins D o u)).card-2 ∧
      e ≤ (neg D S o).card+(negativeLeaves (flip D) S o).card ∧
      ∀ {p}, p=reachQuota D (B o u) u → 0<p → 0<e →
        p+e ≤ (side D B u).card+2*(neg D S o).card+2 := by
  let l (x : W) := reachQuota D (B u x) x
  let I := ins D o u
  let e := I.sup l
  have le : ∀ x ∈ I, l x ≤ e := fun _ m => le_sup m
  have d : ∀ w ∈ I, D w u := fun _ m => (kid (D:=flip D)).mp (mem_erase.mp m).2
  have sm := fun x m => child_smaller h.tree h.cut (h.ori.edge a)
    (h.ori.edge (d x m)).symm (mem_erase.mp m).1
  have b := fun x m => (h.cut (h.ori.edge (d x m)).symm).inside
  refine ⟨e,?_,le,?_,?_,?_⟩
  · obtain ⟨v,_⟩ := card_pos.mp (show 0 < H.card by rw [h.host];exact Nat.mul_pos (by decide) h.positive)
    let _ : Nonempty V := ⟨v⟩
    apply group_quota h.tree h.cut (fun x m => (h.ori.edge (d x m)).symm) h.ori
    intro w m U A t sub big many
    have sl := card_lt_card (sm w m)
    have en : (B u w).card+l w ≤ A.card := le_trans (Nat.add_le_add_left (le w m) _) many
    exact marked_root_quota h.tree h.ori h.ih (b w m) (by omega) _ _ t sub big en
  · apply Finset.sup_le
    intro w m
    have c := card_le_card (subset_branch (B:=B) (o:=u) m)
    exact (quota_bound h.tree h.ori h.cut (b w m)).trans
      ((Nat.sub_le _ _).trans (Nat.sub_le_sub_right c 2))
  · apply Finset.sup_le
    intro x m
    exact leafTotal h.tree h.ori h.cut (h.ori.edge (d x m)).symm ((sm x m).1.trans sx)
      (fun j => (h.cut (h.ori.edge a)).outside ((sm x m).1 j))
  intro p ep pp pe
  subst p
  have ne : I.Nonempty := by
    by_contra! no
    simp [e,no] at pe
  obtain ⟨w,m,eq⟩ := exists_mem_eq_sup I ne l
  have x := (sm w m).1.trans sx
  have j : down D B S u ⊆ side D B u :=
    inter_subset_right.trans (monoG (fun _ hz => kid.mpr (mem_filter.mp hz).2))
  have t := twoCharge h.tree h.ori h.cut os a (sx (h.cut (h.ori.edge a)).inside)
    (d w m) (x (b w m)) (mem_erase.mp m).1.symm
    (by rw [inter_eq_right.mpr sx]) (by rw [inter_eq_right.mpr x];exact eq) pp pe rfl
  have bound := card_le_card j
  omega
end SumnerCut.Mixed
end
