import Conjectures.MathEncyclopedia.SumnerTournament.Part035

section
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def ins (D : W → W → Prop) (o u : W) := (kids (flip D) u).erase o
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def rest (D : W → W → Prop) (o v u : W) := ((kids D o).erase v).erase u

variable (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem branch_split (a : D o u) :
    B o u = insert u (side D B u ∪ group B u (ins D o u)) := by
  have dis := apart h u
  have sp := splitBranch h.rev (o:=u) (u:=o) a
  rw [sp.1] at dis
  have all := whole h u
  rw [sp.1] at all
  rw [opposite h.tree h.cut (h.ori.edge a).symm]
  ext z
  have t : z ∈ insert u (side D B u ∪ (B u o ∪ group B u (ins D o u))) := by
    unfold ins; rw [all];exact mem_univ _
  rw [mem_sdiff,and_iff_right (mem_univ _),mem_insert,mem_union]
  constructor
  · intro no
    simp only [mem_insert,mem_union] at t
    tauto
  · intro i j
    rcases i with rfl|i|i
    · exact (h.cut (h.ori.edge a).symm).outside j
    · exact disjoint_left.mp dis i (mem_union_left _ j)
    exact disjoint_left.mp sp.2 j i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem source_split (src : ∀ z, ¬D z o) (a : D o v) :
    B v o = insert o (group B o ((kids D o).erase v)) := by
  have sp := splitBranch h a
  have zero : side (flip D) B o = ∅ := by
    have z : kids (flip D) o = ∅ := eq_empty_iff_forall_notMem.mpr
      fun y hy => src y ((kid (D:=flip D)).mp hy)
    rw [side,z,group_zero]
  have all := whole h o
  rw [zero,union_empty,sp.1] at all
  rw [opposite h.tree h.cut (h.ori.edge a)]
  ext z
  have t := mem_univ z (α:=W)
  rw [←all,mem_insert,mem_union] at t
  rw [mem_sdiff,and_iff_right (mem_univ _),mem_insert]
  constructor
  · tauto
  · rintro (rfl|i) j
    · exact (h.cut (h.ori.edge a)).outside j
    exact disjoint_left.mp sp.2 j i

omit h [Fintype W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem monoG {a b : Finset W} (le : a ⊆ b) : group B o a ⊆ group B o b := by
  intro z hz
  obtain ⟨x,i,j⟩ := mem_group.mp hz
  exact mem_group.mpr ⟨x,le i,j⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem subOut (a : D o u) : side D B u ⊆ B o u :=
  (branch_split h a).symm ▸ (show side D B u ⊆ insert u (side D B u ∪ group B u (ins D o u))
    from subset_union_left.trans (subset_insert _ _))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem split_rest (a : D o u) (ne : u ≠ v) :
    group B o ((kids D o).erase v) = B o u ∪ group B o (rest D o v u) ∧
    Disjoint (B o u) (group B o (rest D o v u)) := by
  have m := mem_erase.mpr ⟨ne,kid.mpr a⟩
  constructor
  · rw [rest,←group_insert,insert_erase m]
  exact (splitBranch h a).2.mono_right (monoG (erase_subset_erase u (erase_subset _ _)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem dims (a : D o u) :
    (B o u).card = (side D B u).card+(group B u (ins D o u)).card+1 := by
  have l := sizes h u
  have t := sizeBranch h.rev (o:=u) (u:=o) a
  have b := opposite_card h.tree h.cut (h.ori.edge a)
  rw [h.order] at b
  unfold ins;omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem one_drop (src : ∀ z, ¬D z o) (a : D o v) (b : D o u) (ne : u ≠ v) :
    N = (B o v).card+(B o u).card+(group B o (rest D o v u)).card := by
  have g := opposite_card h.tree h.cut (h.ori.edge a)
  rw [h.order,source_split h src a,card_insert_of_notMem (fun z => out h o
    (monoG (erase_subset _ _) z)),(split_rest h b ne).1,card_union_of_disjoint (split_rest h b ne).2] at g
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem put [DecidableRel R] (sub : E ⊆ kids D o) (direct : CopyOn D R C f)
    (sep : Disjoint C (group B o E)) {g : W → V} (other : CopyOn D R (group B o E) g)
    (free : Disjoint (C.image f) ((group B o E).image g))
    (ok : E.image g ⊆ wins R U (f o)) :
    ∃ l, CopyOn D R (C ∪ group B o E) l ∧ (∀ z ∈ C, l z=f z) ∧
      ∀ z ∈ group B o E, l z=g z := by
  apply direct.glue other sep free
  intro z hz x hx
  have c := fun (d : T.Adj x z) => group_cross h.cut (fun y m => adj h y (sub m))
    hx (disjoint_left.mp sep hz) d
  constructor
  · intro d
    obtain ⟨m,rfl⟩ := c (h.ori.edge d).symm
    exact (mem_filter.mp (ok (mem_image_of_mem g m))).2
  · intro d
    obtain ⟨m,rfl⟩ := c (h.ori.edge d)
    exact h.ori.no (kid.mp (sub m)) d |>.elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem plantGroup [DecidableRel R] (inc : E ⊆ kids D o)
    (_co : o ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (dis : Disjoint C (group B o E)) (tour : Tournament R U)
    (qi : Quota (N+1) D R (group B o E) E p)
    (big : N+1+C.card+(group B o E).card ≤ U.card+2)
    (marks : (group B o E).card+p ≤ (wins R U (f o) \ C.image f).card) :
    ∃ l, CopyOn D R (C ∪ group B o E) l ∧ (C ∪ group B o E).image l ⊆ U ∧ ∀ z ∈ C, l z=f z := by
  have le := le_card_sdiff (C.image f) U
  rw [cf.size] at le
  obtain ⟨g,cg,gu,gr⟩ := qi (U \ C.image f) _ (tour.restrict sdiff_subset)
    (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)) (by omega) marks
  obtain ⟨l,cl,lf,lg⟩ := put h inc cf dis cg
    (Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (gu j)).2 i) (gr.trans sdiff_subset)
  refine ⟨l,cl,?_,lf⟩
  rw [image_union,image_congr lf,image_congr lg]
  exact union_subset fu (gu.trans sdiff_subset)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sourceQ [DecidableRel R] (src : ∀ z, ¬D z o) (a : D o v) (tour : Tournament R U)
    (big : N+1+(B v o).card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v) q)
    {x : V} (xu : x ∈ U) (xa : x ∈ A)
    (many : (B v o).card+q ≤ (wins R U x).card+1) : Roots D R (B v o) {o} U A := by
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r t d
      simp only [mem_singleton] at r t
      subst i;subst j;exact (h.ori.irr o d).elim
  have away : o ∉ group B o ((kids D o).erase v) := fun z => out h o (monoG (erase_subset _ _) z)
  rw [source_split h src a,card_insert_of_notMem away] at big many
  obtain ⟨l,cl,lu,eq⟩ := plantGroup h (erase_subset v _) (mem_singleton_self o) one
    (by simpa using xu) (by simpa using away) tour qi (by rw [card_singleton];omega) (by
      rw [image_singleton,sdiff_singleton_eq_erase,erase_eq_of_notMem
        (show x ∉ wins R U x from fun z => tour.irrefl xu (mem_filter.mp z).2)]
      omega)
  rw [singleton_union,←source_split h src a] at cl lu
  refine ⟨l,cl,lu,?_⟩
  rw [image_singleton,eq o (mem_singleton_self _)]
  exact singleton_subset_iff.mpr xa
end SumnerCut.Mixed
end
