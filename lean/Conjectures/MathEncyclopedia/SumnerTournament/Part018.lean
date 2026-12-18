import Conjectures.MathEncyclopedia.SumnerTournament.Part017

section
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Hard.count (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    {P : Finset W} (ep : P = down D B S u) :
    p + q ≤ P.card + 2*(neg D C top).card + 2 := by
  classical
  let X := S ∩ B top u
  let Y := S ∩ B u w
  let K := (outLeaves D (reach D Y w)).erase w
  obtain ⟨_,uo,_,cs⟩ := a.core ori cut base
  rw [←ec] at cs
  have c := cut (ori.edge a.first.edge)
  have us := a.first.mem
  have ws := a.second.mem
  have wu : D w u := a.second.edge
  have d := cut (ori.edge wu).symm
  have ux : u ∈ X := mem_inter.mpr ⟨us,c.inside⟩
  have wy : w ∈ Y := mem_inter.mpr ⟨ws,d.inside⟩
  have nx : top ∉ X := fun h => c.outside (mem_inter.mp h).2
  have xc : X ⊆ C := by rw [ec];exact subset_union_left
  have yx : Y ⊆ X := by
    intro t ht
    refine mem_inter.mpr ⟨(mem_inter.mp ht).1,?_⟩
    by_contra out
    have wo : top ≠ w := by rintro rfl;exact a.second.outside (reach_root base)
    have dis := separate tree cut (ori.edge a.first.edge).symm (ori.edge wu).symm wo
    rw [opposite tree cut (ori.edge a.first.edge)] at dis
    exact disjoint_left.mp dis (mem_sdiff.mpr ⟨mem_univ _,out⟩) (mem_inter.mp ht).2
  have wx := yx wy
  have wi : w ∈ reach (flip D) X u := reach_step (reach_root ux) wx wu
  have no : w ∉ reach D X u := by
    intro wo
    have e := mem_inter.mpr ⟨wo,wi⟩
    rw [reaches_meet tree cut ori ux,mem_singleton] at e
    exact (ori.edge wu).ne e
  have gate : Gate (flip D) X u u w := ⟨reach_root ux,wx,no,wu⟩
  have inter : X ∩ B u w = Y := by
    exact Subset.antisymm (fun t ht => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp ht).1).1,(mem_inter.mp ht).2⟩)
      (fun t ht => mem_inter.mpr ⟨yx ht,(mem_inter.mp ht).2⟩)
  have meet (t) (ti : t ∈ reach (flip D) X u) (to' : t ∈ reach D Y w) : t=w := by
    have m := (gate.enter tree ori.reverse cut ux ti (mem_inter.mp (reach_subset to')).2).2
    rw [inter] at m
    have e := mem_inter.mpr ⟨to',m⟩
    rw [reaches_meet tree cut ori wy,mem_singleton] at e
    exact e
  have km : K ⊆ missed D X u := by
    intro b hb
    obtain ⟨ne,l⟩ := mem_erase.mp hb
    have o : b ∈ reach D Y w := outLeaves_subset l
    have by' := reach_subset o
    exact miss_iff.mpr ⟨yx by',fun bo => disjoint_left.mp (gate.avoid ori.reverse cut) bo
      (mem_inter.mp by').2,fun bi => ne (meet b bi o)⟩
  have avoid : ∀ z ∈ reach (flip D) X u, z ≠ w → ∀ b ∈ K, D z b → False := by
    intro z zi ne b bk zb
    have bi := (miss_iff.mp (km bk)).2.2
    have av := reach_away cut ori.reverse zb zi bi
    have bo : b ∈ reach D Y w := outLeaves_subset (mem_erase.mp bk).2
    exact ne (meet z zi (cross_reach ori cut zb (disjoint_left.mp av wi) bo))
  have ax := count_inward tree ori cut ux xc (Or.inl nx) (by
    intro z hz ne b bc adj
    refine mem_inter.mpr ⟨cs bc,?_⟩
    by_contra nb
    exact ne (c.cross (mem_inter.mp hz).2 nb adj).1) km avoid
  have ay := count_inward tree ori cut wy (yx.trans xc) (Or.inl (fun h => nx (yx h))) (t:=w) (by
    intro z hz ne b bc adj
    refine mem_inter.mpr ⟨cs bc,?_⟩
    by_contra nb
    exact ne (d.cross (mem_inter.mp hz).2 nb adj).1)
    (empty_subset _) (by simp)
  rw [card_empty,if_pos rfl] at ay
  rw [if_neg (ori.edge wu).ne] at ax
  obtain ⟨px,nu,child,cross,_⟩ := down_info tree ori cut a.first.edge ep
  have ox : reach D X u ⊆ insert u P := by
    intro z hz
    apply reach_induction (P := fun t => t ∈ insert u P) (mem_insert_self _ _) _ hz
    intro i j _ hj ij m
    have js := (mem_inter.mp (reach_subset hj)).1
    rcases mem_insert.mp m with eq|ip
    · subst i;exact mem_insert_of_mem (child j js ij)
    by_cases jp : j ∈ P
    · exact mem_insert_of_mem jp
    exact mem_insert.mpr (Or.inl (cross i ip j js jp (ori.edge ij)).1)
  have ol := (card_le_card (show outLeaves D (reach D X u) ⊆ insert u P from
    outLeaves_subset.trans ox)).trans (card_insert_le _ _)
  have kl : (outLeaves D (reach D Y w)).card ≤ K.card+1 := by
    unfold K
    by_cases l : w ∈ outLeaves D (reach D Y w)
    · rw [card_erase_add_one l]
    rw [erase_eq_of_notMem l]
    omega
  have xle := (span_bound tree ori cut ux).trans (card_le_card (span_sub.trans (xc.trans cs)))
  have yle := (span_bound tree ori cut wy).trans (card_le_card (span_sub.trans (yx.trans (xc.trans cs))))
  have eqp : p = reachQuota D X u := a.eqp
  have eqq : q = reachQuota D Y w := a.eqq.trans reachQuota_reverse
  have excessBound := a.excessBound
  have jj := card_le_card (show negativeLeaves D C top ⊆ neg D C top from filter_subset _ _)
  unfold reachQuota at eqp eqq xle yle
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem finish_quota (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) : Finish n D R B := by
  intro X v r t i j base half prior a
  let C := X ∩ B v r ∪ (reach D X v \ B v r)
  let P := down D B X r
  by_cases budget : C.card+i+j ≤ n+P.card
  · exact a.swap tree ori cut base half ih prior (C:=C) rfl (P:=P) rfl budget
  have h := a.count tree ori cut base half (C:=C) rfl (P:=P) rfl
  have s := card_le_card (show C ⊆ X from (a.core ori cut base).2.2.2)
  exact a.manyLeaves tree ori cut base half ih prior (C:=C) rfl (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem marked_root_quota (tree : T.IsTree) (ori : Arcs T D)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n) :
    Quota n D R S {top} (reachQuota D S top) := by
  obtain ⟨B,cut⟩ := exists_branches tree
  exact reduce_quota tree ori cut ih (finish_quota tree ori cut ih)
    (finish_quota tree ori.reverse cut ih.reverse) base half

end SumnerCut
end
