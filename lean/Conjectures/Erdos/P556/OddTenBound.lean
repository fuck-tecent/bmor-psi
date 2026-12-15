import Conjectures.Erdos.P556.NineEmpty
import Conjectures.Erdos.P556.OddEarlyPathFinite
import Conjectures.Erdos.P556.OddSmallRange
import Conjectures.Erdos.P556.OddTeenGrowth
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- NineLargeOrder
section
namespace Erdos556.Nine.Large
open Core Repair Detour Finset
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P : List (Vertex 33)} {x a d u w z : Vertex 33} {b : Bool}

def rich (c : Coloring 33) (g : Color) (x : Vertex 33) (v : Fin 6 → Vertex 33) :=
  extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
  extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
  extra c g x (v 3) + extra c g x (v 4)

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem corner {i : Fin P.length} (side : L (P.get i) = !b)
    (one : (∑ j ∈ P.toFinset, arc c g L (P.get i) j) ≤ 1) :
    4 ≤ #(hot c g B L x P b) := by
  have e := t.seed.degreeSplit (t.seed.sub (P.get_mem i))
  suffices (∑ j ∈ exterior B P, arc c g L (P.get i) j) ≤ #(hot c g B L x P b) by omega
  simp only [arc,sum_boole,Nat.cast_id]
  apply card_le_card
  intro y my
  obtain ⟨m,n,h⟩ := mem_filter.mp my
  apply active_hot
  have hit : i ∈ labels c g P y :=
    mem_filter.mpr ⟨mem_univ _,(c.symmetric _ _).trans h⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨m,card_pos.mpr ⟨i,hit⟩⟩,?_⟩
  rw [side] at n
  revert n
  cases b <;> cases L y <;> simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem chord (v : Fin 6 → Vertex 33) (eq : P = [v 0,v 1,v 2,v 3,v 4,v 5])
    (low : 12 ≤ e c g (restrict P.toFinset)+contacts c x g P)
    (high : 4 ≤ #(hot c g B L x P true) → 4 ≤ #(hot c g B L x P false) →
      13 ≤ e c g (restrict P.toFinset)+contacts c x g P) :
    5 ≤ rich c g x v ∧ (c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨
      c.color (v 5) (v 2)=g) := by
  subst P
  let Q := [v 0,v 1,v 2,v 3,v 4,v 5]
  have l0 : L (v 0)=true := (t.seed.atLabel ⟨0,by simp⟩).mpr (by simp)
  have l2 : L (v 2)=true := (t.seed.atLabel ⟨2,by simp⟩).mpr (by simp)
  have l4 : L (v 4)=true := (t.seed.atLabel ⟨4,by simp⟩).mpr (by simp)
  have l1 : L (v 1)=false := Bool.eq_false_iff.mpr fun h =>
    (by decide : ¬(1:Nat) % 2=0) ((t.seed.atLabel ⟨1,by simp⟩).mp h)
  have l3 : L (v 3)=false := Bool.eq_false_iff.mpr fun h =>
    (by decide : ¬(3:Nat) % 2=0) ((t.seed.atLabel ⟨3,by simp⟩).mp h)
  have l5 : L (v 5)=false := Bool.eq_false_iff.mpr fun h =>
    (by decide : ¬(5:Nat) % 2=0) ((t.seed.atLabel ⟨5,by simp⟩).mp h)
  have sub : Q.toFinset ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (t.seed.sub (List.mem_toFinset.mp m))
  have ed : e c g (restrict Q.toFinset) =
      5+extra c g (v 0) (v 3)+extra c g (v 0) (v 5)+extra c g (v 2) (v 5)+extra c g (v 4) (v 1) := by
    have ch := t.seed.chain
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at ch
    obtain ⟨a,b,p,d,f⟩ := ch
    rw [t.seed.induced sub]
    unfold links shore
    simp only [sum_filter,Q,List.sum_toFinset _ t.seed.nd,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,arc,extra,l0,l1,l2,l3,l4,l5,a,p,f,c.symmetric (v 2) (v 1),b,
      c.symmetric (v 4) (v 3),d,c.symmetric (v 0) (v 3),c.symmetric (v 0) (v 5),
      c.symmetric (v 2) (v 5),c.symmetric (v 4) (v 1)]
    simp
    omega
  have cnt : contacts c x g Q =
      2+extra c g x (v 1)+extra c g x (v 2)+extra c g x (v 3)+extra c g x (v 4) := by
    have hd : c.color x (v 0)=g := by rw [show v 0=a from Option.some.inj t.seed.head];exact t.first
    have tl : c.color x (v 5)=g := by
      rw [c.symmetric,show v 5=d from Option.some.inj t.seed.last];exact t.last
    simp [contacts,Q,List.countP_cons,extra,hd,tl,c.symmetric (v 1) x,c.symmetric (v 2) x,
      c.symmetric (v 3) x,c.symmetric (v 4) x]
    omega
  change 12 ≤ e c g (restrict Q.toFinset)+contacts c x g Q at low
  rw [ed,cnt] at low
  refine ⟨by unfold rich;omega,?_⟩
  by_contra! bad
  obtain ⟨a,b,p⟩ := bad
  have left : 4 ≤ #(hot c g B L x Q false) := by
    apply t.corner (b:=false) (i:=⟨0,by simp⟩) l0
    change (∑ j ∈ Q.toFinset, arc c g L (v 0) j) ≤ 1
    unfold Q
    rw [List.sum_toFinset _ t.seed.nd]
    simp [arc,l0,l1,l2,l3,l4,l5,c.symmetric (v 0) (v 3),c.symmetric (v 0) (v 5),a,b]
    split <;> omega
  have right : 4 ≤ #(hot c g B L x Q true) := by
    apply t.corner (b:=true) (i:=⟨5,by simp⟩) l5
    change (∑ j ∈ Q.toFinset, arc c g L (v 5) j) ≤ 1
    unfold Q
    rw [List.sum_toFinset _ t.seed.nd]
    simp [arc,l0,l1,l2,l3,l4,l5,b,p]
    split <;> omega
  have q : 13 ≤ e c g (restrict Q.toFinset)+contacts c x g Q := high right left
  have bd (u w) : extra c g u w ≤ 1 := by unfold extra;split <;> omega
  rw [ed] at q
  have top : contacts c x g Q ≤ 6 := List.countP_le_length
  have tail := bd (v 4) (v 1)
  simp only [extra,if_neg a,if_neg b,if_neg p] at q tail
  omega
end Trial

def zone (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) (i : Vertex 33) :=
  U.filter fun j => L i ≠ L j ∧ c.color i j = g

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem zone_card (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) (i : Vertex 33) :
    #(zone c g L U i) = deg c g L U i := by
  simp only [zone,deg,arc,sum_boole,Nat.cast_id]

def hv (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (U : Group) :=
  U.filter fun i => 2 ≤ count c g P i

structure Locked (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (x a d : Vertex 33) (P : List (Vertex 33)) : Prop where
  trial : Trial c g B L R x a d P
  len : P.length=6
  independent : ∀ u ∈ positive c g P (exterior B P),
    ∀ z ∈ zone c g L (exterior B P) u, z ∉ positive c g P (exterior B P)
  shared : ∀ u ∈ positive c g P (exterior B P),
    ∀ w ∈ positive c g P (exterior B P), u ≠ w →
    ∀ z ∈ zone c g L (exterior B P) u, z ∈ zone c g L (exterior B P) w →
    count c g P u = 1 ∧ count c g P w = 1 ∧ labels c g P u = labels c g P w

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem representatives {α : Type} (S : Group)
    (f : Vertex 33 → α) :
    ∃ D ⊆ S, Set.InjOn f D ∧ ∀ y ∈ S, ∃ z ∈ D, f z=f y := by
  classical
  let A := S.powerset.filter fun U : Group => Set.InjOn f U
  have h : ∅ ∈ A := by simp [A]
  obtain ⟨D,m,top⟩ := exists_max_image A Finset.card ⟨_,h⟩
  obtain ⟨s,i⟩ := mem_filter.mp m
  have sub := mem_powerset.mp s
  refine ⟨D,sub,i,?_⟩
  intro y my
  by_contra! bad
  have no : y ∉ D := fun p => bad y p rfl
  have u : insert y D ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset my sub),?_⟩
    intro p hp q hq e
    rcases mem_insert.mp hp with rfl|h <;> rcases mem_insert.mp hq with rfl|k
    · rfl
    · exact False.elim (bad q k e.symm)
    · exact False.elim (bad p h e)
    exact i h k e
  have a := top _ u
  rw [card_insert_of_notMem no] at a
  omega

namespace Locked
variable (k : Locked c g B L R x a d P)
include k

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rooms {D : Group} (sub : D ⊆ positive c g P (exterior B P))
    (inj : Set.InjOn (labels c g P) D)
    (h : ∀ i ∈ D, count c g P i=1) :
    let U := exterior B P
    let T := positive c g P U
    let H := hv c g P U
    let Z := U \ T
    let f := deg c g L U
    (∑ i ∈ H, f i) + 4*#D ≤ #Z ∧
      (∀ b, 2*#(shore H L (!b)) ≤ #(shore Z L b)) := by
  intro U T H Z f
  let N := zone c g L U
  have ht : H ⊆ T := fun i hi => by
    obtain ⟨m,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,show 0 < count c g P i by omega⟩
  have sep : Disjoint H D := by
    apply disjoint_left.mpr
    intro i hi di
    have u := (mem_filter.mp hi).2
    have v := h _ di;omega
  have ts : H ∪ D ⊆ T := union_subset ht sub
  have dis : ((H ∪ D : Group) : Set (Vertex 33)).PairwiseDisjoint N := by
    intro i mi j mj ne
    apply disjoint_left.mpr
    intro z zi zj
    obtain ⟨a,b,e⟩ := k.shared i (ts mi) j (ts mj) ne z zi zj
    have only {i} (m : i ∈ H ∪ D) (e : count c g P i=1) : i ∈ D := by
      refine (mem_union.mp m).resolve_left ?_
      intro l;have := (mem_filter.mp l).2;omega
    exact ne (inj (only mi a) (only mj b) e)
  have counting (A : Group) (p : A ⊆ H ∪ D) :
      (∑ i ∈ A, f i) = #(A.biUnion N) := by
    rw [card_biUnion (show (A : Set (Vertex 33)).PairwiseDisjoint N from
      fun _ mi _ mj => dis (p mi) (p mj))]
    exact sum_congr rfl fun i _ => (zone_card _ _ _ _ _).symm
  have into {i j} (mi : i ∈ T) (mj : j ∈ N i) : j ∈ Z :=
    mem_sdiff.mpr ⟨(mem_filter.mp mj).1,k.independent i mi j mj⟩
  constructor
  · have cap : (∑ i ∈ H ∪ D, f i) ≤ #Z := by
      rw [counting _ (Subset.refl _)]
      apply card_le_card
      intro j mj
      obtain ⟨i,mi,r⟩ := mem_biUnion.mp mj
      exact into (ts mi) r
    rw [sum_union sep] at cap
    have floor : 4*#D ≤ ∑ i ∈ D, f i := by
      rw [Nat.mul_comm,← Nat.nsmul_eq_mul,←sum_const]
      apply sum_le_sum
      intro i mi
      have m := (mem_filter.mp (sub mi)).1
      have a := k.trial.seed.degreeSplit (List.mem_toFinset.mp (mem_sdiff.mp m).1)
      have b : (∑ j ∈ P.toFinset, arc c g L i j) ≤ count c g P i := by
        rw [pathCount c g i k.trial.seed.nd]
        simp only [arc,sum_boole,Nat.cast_id]
        exact card_le_card fun j mj => mem_filter.mpr
          ⟨(mem_filter.mp mj).1,(mem_filter.mp mj).2.2⟩
      change 5 ≤ f i + _ at a
      have := h _ mi
      omega
    omega
  intro b
  have su : shore H L (!b) ⊆ H := filter_subset ..
  have bound : 2*#(shore H L (!b)) ≤ ∑ i ∈ shore H L (!b), f i := by
    rw [Nat.mul_comm,← Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i mi => k.trial.seed.exteriorDegree (mem_filter.mp (su mi)).1
  rw [counting _ (su.trans subset_union_left)] at bound
  apply bound.trans (card_le_card ?_)
  intro j mj
  obtain ⟨i,mi,r⟩ := mem_biUnion.mp mj
  refine mem_filter.mpr ⟨into (ht (su mi)) r,?_⟩
  have e := (mem_filter.mp r).2.1
  rw [(mem_filter.mp mi).2] at e
  revert e;cases b <;> cases L j <;> simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem margin :
    let U := exterior B P
    let T := positive c g P U
    let H := hv c g P U
    let S := T \ H
    let f := deg c g L U
    2*#H ≤ (∑ i ∈ H, f i) ∧ 16 ≤ 3*#H + #S ∧
      64 ≤ 3*(∑ i ∈ H, f i) + 4*#S := by
  intro U T H S f
  have ht : H ⊆ T := fun i hi => by
    obtain ⟨m,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,show 0 < count c g P i by omega⟩
  have hu : H ⊆ U := filter_subset ..
  have tt : T ⊆ U := filter_subset ..
  have singleton (i) (mi : i ∈ S) : count c g P i=1 := by
    obtain ⟨p,n⟩ := mem_sdiff.mp mi
    obtain ⟨u,l⟩ := mem_filter.mp p
    have : ¬2 ≤ count c g P i := fun a => n (mem_filter.mpr ⟨u,a⟩)
    omega
  have total : (∑ i ∈ U, count c g P i) = (∑ i ∈ H, count c g P i) + #S := by
    have a : (∑ i ∈ T, count c g P i) = (∑ i ∈ U, count c g P i) := by
      apply sum_subset tt
      intro i mi e
      exact Nat.eq_zero_of_not_pos fun h => e (mem_filter.mpr ⟨mi,h⟩)
    rw [←a,←union_sdiff_of_subset ht,sum_union disjoint_sdiff]
    have eq : (∑ i ∈ S, count c g P i)=∑ _i ∈ S, (1:Nat) := sum_congr rfl singleton
    rw [eq,sum_const];simp
  have cap (i) (mi : i ∈ H) : count c g P i ≤ 3 := by
    have a := k.trial.seed.countBound (hu mi)
    unfold Seed.threshold at a
    rw [k.len] at a
    split at a <;> exact a
  have m : 16+loss c g L U ≤ (∑ i ∈ H, count c g P i) + #S := by
    have a := k.trial.totals.2.2.1
    change 4*P.length+1+loss c g L U ≤ _+(∑ i ∈ U, count c g P i) at a
    have b := k.trial.cap
    rw [k.len,total] at a
    rw [k.len] at b
    omega
  refine ⟨?_,?_,?_⟩
  · rw [Nat.mul_comm,←Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i mi => k.trial.seed.exteriorDegree (hu mi)
  · have q : (∑ i ∈ H, count c g P i) ≤ ∑ _i ∈ H, (3:Nat) := sum_le_sum cap
    rw [sum_const,Nat.nsmul_eq_mul] at q
    omega
  · have q : (∑ i ∈ H, 4*count c g P i) ≤ (∑ i ∈ H, (3*f i + 4*(4-f i))) := by
      apply sum_le_sum
      intro i mi
      have := cap _ mi
      omega
    rw [←Finset.mul_sum,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at q
    have r : (∑ i ∈ H, (4-f i)) ≤ loss c g L U := sum_le_sum_of_subset hu
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sizes (avoid : ¬HasMonoCycle c 9) (b : Bool) :
    3 ≤ #(shore P.toFinset L b) ∧ #(shore (exterior B P) L b) ≤ 13 := by
  have three : 3 ≤ #(shore P.toFinset L b) := by
    obtain ⟨d,e⟩ := splitShore P.toFinset L
    have q := card_union_of_disjoint d
    rw [e,List.toFinset_card_of_nodup k.trial.seed.nd,k.len] at q
    have l := k.trial.seed.shoreBound true
    have r := k.trial.seed.shoreBound false
    rw [k.len] at l r
    change _ ≤ 3 at l
    change _ ≤ 3 at r
    cases b <;> omega
  let T := if b then L else R
  have inside : shore P.toFinset L b ∪ shore (exterior B P) L b ⊆ (verts T).toFinset := by
    intro i mi
    have p : i ∈ (verts B).toFinset ∧ L i=b := by
      rcases mem_union.mp mi with m|m
      · obtain ⟨q,e⟩ := mem_filter.mp m
        exact ⟨List.mem_toFinset.mpr (k.trial.seed.sub (List.mem_toFinset.mp q)),e⟩
      obtain ⟨q,e⟩ := mem_filter.mp m
      exact ⟨(mem_sdiff.mp q).1,e⟩
    have v := mem_verts.mp (List.mem_toFinset.mp p.1)
    rw [← k.trial.seed.core.union] at v
    apply List.mem_toFinset.mpr
    apply mem_verts.mpr
    cases b <;> simp_all only [T,join,Bool.or_eq_true,Bool.false_eq_true,false_or,if_false,if_true]
  have sep : Disjoint (shore P.toFinset L b) (shore (exterior B P) L b) := by
    apply disjoint_left.mpr
    intro i m n
    exact (mem_sdiff.mp (mem_filter.mp n).1).2 (mem_filter.mp m).1
  have bd := card_le_card inside
  rw [card_union_of_disjoint sep,List.toFinset_card_of_nodup (distinctVerts _),verts_length] at bd
  obtain ⟨l,r,_⟩ := k.trial.seed.core.sizeBounds avoid (even14OfAvoid avoid)
  refine ⟨three,?_⟩
  unfold T at bd;split at bd <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem force (avoid : ¬HasMonoCycle c 9)
    {D : Group} (small : #D ≤ 2) (one : ∀ i ∈ D, count c g P i=1)
    (cover : ∀ y ∈ positive c g P (exterior B P) \ hv c g P (exterior B P),
       ∃ z ∈ D, labels c g P z = labels c g P y) (b : Bool) :
    2 ≤ #(shore (hv c g P (exterior B P)) L b) := by
  let M := D.biUnion (labels c g P)
  have few : #(M.image P.get) ≤ 2 := by
    apply card_image_le.trans
    have e : (∑ i ∈ D, #(labels c g P i)) = ∑ _i ∈ D, (1:Nat) := sum_congr rfl one
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at e
    exact card_biUnion_le.trans (e.le.trans small)
  have miss : ¬ shore P.toFinset L (!b) ⊆ M.image P.get := by
    intro e
    have a := (k.sizes avoid (!b)).1.trans (card_le_card e)
    omega
  obtain ⟨y,my,ny⟩ := not_subset.mp miss
  obtain ⟨r,h⟩ := mem_filter.mp my
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp r)
  have lower : 2 ≤ need P.length b := by
    rw [k.len];cases b <;> decide
  apply (lower.trans (k.trial.seed.labelFloor j h)).trans
  apply card_le_card
  intro w mw
  obtain ⟨a,e⟩ := mem_filter.mp mw
  obtain ⟨m,l⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨?_,l⟩
  by_contra bad
  obtain ⟨z,mz,f⟩ := cover w (mem_sdiff.mpr ⟨m,bad⟩)
  exact ny (mem_image.mpr ⟨j,mem_biUnion.mpr ⟨z,mz,by rwa [f]⟩,rfl⟩)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem singleSide {u w : Vertex 33} (mu : u ∈ positive c g P (exterior B P))
    (mw : w ∈ positive c g P (exterior B P))
    (e : labels c g P u=labels c g P w) : L u=L w := by
  obtain ⟨p,h⟩ := mem_filter.mp mu
  obtain ⟨j,mj⟩ := card_pos.mp h
  have n : j ∈ labels c g P w := by rwa [←e]
  have side {z} (mz : z ∈ exterior B P) (hit : j ∈ labels c g P z) :
      L z ≠ L (P.get j) := by
    obtain ⟨a,s⟩ := mem_sdiff.mp mz
    exact k.trial.seed.acrossCore (List.mem_toFinset.mp a) (k.trial.seed.sub (P.get_mem j))
      (fun eq => s (List.mem_toFinset.mpr (eq.symm ▸ P.get_mem j))) (mem_filter.mp hit).2
  have a := side p mj
  have b := side (mem_filter.mp mw).1 n
  revert a b;cases L u <;> cases L w <;> cases L (P.get j) <;> simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem impossible (avoid : ¬HasMonoCycle c 9) : False := by
  let U := exterior B P
  let T := positive c g P U
  let H := hv c g P U
  let S := T \ H
  let Z := U \ T
  let E := ∑ i ∈ H, deg c g L U i
  have ht : H ⊆ T := fun i hi => by
    obtain ⟨m,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,show 0 < count c g P i by omega⟩
  have tt : T ⊆ U := filter_subset ..
  have st : S ⊆ T := sdiff_subset
  have total : #H+#S+#Z ≤ 26 := by
    have a : #S+#H=#T := card_sdiff_add_card_eq_card ht
    have b : #Z+#T=#U := card_sdiff_add_card_eq_card tt
    have l : P.length+#U=size B := k.trial.totals.1
    have r := (k.trial.seed.core.sizeBounds avoid (even14OfAvoid avoid)).2.2
    rw [k.len] at l;omega
  obtain ⟨D,sub,inj,cover⟩ := representatives S (labels c g P)
  have one (i) (mi : i ∈ D) : count c g P i=1 := by
    obtain ⟨p,n⟩ := mem_sdiff.mp (sub mi)
    obtain ⟨u,l⟩ := mem_filter.mp p
    have : ¬2 ≤ count c g P i := fun a => n (mem_filter.mpr ⟨u,a⟩)
    omega
  obtain ⟨cap,side⟩ := k.rooms (sub.trans st) inj one
  obtain ⟨minD,minA,minW⟩ := k.margin
  change E+4*#D ≤ #Z at cap
  change 2*#H ≤ E at minD
  change 16 ≤ 3*#H+#S at minA
  change 64 ≤ 3*E+4*#S at minW
  have small : #D ≤ 2 := by omega
  have both (b) : 2 ≤ #(shore H L b) := k.force avoid small one cover b
  have heavy : 4 ≤ #H := by
    obtain ⟨d,e⟩ := splitShore H L
    have q := card_union_of_disjoint d
    rw [e] at q
    have a := both true
    have b := both false
    omega
  have nonempty : 0 < #S := by omega
  obtain ⟨w,mw⟩ := card_pos.mp nonempty
  obtain ⟨u,mu,hu⟩ := cover w mw
  have unique : #D ≤ 1 := by omega
  have few : #S ≤ 9 := by
    let b := L w
    have inS : S ⊆ shore U L b := by
      intro y my
      obtain ⟨z,mz,e⟩ := cover y my
      have eq := card_le_one.mp unique _ mz _ mu
      subst z
      exact mem_filter.mpr ⟨tt (st my),k.singleSide (st my) (st mw) (e.symm.trans hu)⟩
    have jt : S ∪ shore Z L b ⊆ shore U L b :=
      union_subset inS fun _ m => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp m).1).1,
        (mem_filter.mp m).2⟩
    have sep : Disjoint S (shore Z L b) :=
      disjoint_left.mpr fun _ m n => (mem_sdiff.mp (mem_filter.mp n).1).2 (st m)
    have bd := (card_le_card jt).trans (k.sizes avoid b).2
    rw [card_union_of_disjoint sep] at bd
    have two := both (!b)
    have rooms : 2*#(shore H L (!b)) ≤ #(shore Z L b) := side b
    omega
  have pos : 0 < #D := card_pos.mpr ⟨u,mu⟩
  omega

end Locked

def arch (c : Coloring 33) (g : Color) (B : Mask 33) (x : Vertex 33) (q : Nat) :=
  ∃ a d, c.color x a=g ∧ c.color d x=g ∧ PathOn c g B a d q

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem longest (avoid : ¬ HasMonoCycle c 9) (out : B x=false)
    (start : ∃ q : Nat, (q=4 ∨ q=6) ∧ arch c g B x q) :
    ∃ q : Nat, (q=4 ∨ q=6) ∧ arch c g B x q ∧ ¬ arch c g B x (q+2) := by
  by_cases h : arch c g B x 6
  · refine ⟨6,Or.inr rfl,h,?_⟩
    rintro ⟨a,d,e,f,p⟩
    exact avoid (closeEar (W:=[x]) p (by simp) (by simpa) rfl rfl rfl (by simp) f e)
  obtain ⟨q,r|r,p⟩ := start
  · subst q;exact ⟨4,Or.inl rfl,p,h⟩
  subst q;exact False.elim (h p)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem trialOfArch (s : Setup c g B L R) (out : B x=false)
    {q : Nat} (len : q=4 ∨ q=6) (h : L a=true)
    (f : c.color x a=g) (l : c.color d x=g) (p : PathOn c g B a d q)
    (block : ¬ arch c g B x (q+2)) :
    ∃ P, Trial c g B L R x a d P := by
  obtain ⟨P,nd,sub,rfl,hd,tl,ch⟩ := p
  refine ⟨P,⟨s,h,nd,sub,hd,tl,ch,by omega,by omega,fun r => block ⟨a,d,f,l,r⟩⟩,
    len,out,f,l,?_⟩
  intro Q n m e chain
  have nz : Q ≠ [] := by intro w;rw [w,List.length_nil] at e;omega
  obtain ⟨beg,rest⟩ := List.isChain_cons.mp chain
  obtain ⟨mid,_,fin⟩ := List.isChain_append.mp rest
  refine block ⟨Q.head nz,Q.getLast nz,beg _ ?_,fin _ ?_ x rfl,
    Q,n,m,e,List.head?_eq_some_head nz,List.getLast?_eq_some_getLast nz,mid⟩
  · rw [List.head?_append,List.head?_eq_some_head nz];rfl
  exact List.getLast?_eq_some_getLast nz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem select (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9) (out : B x=false)
    (start : ∃ q : Nat, (q=4 ∨ q=6) ∧ arch c g B x q) :
    ∃ a d P, Trial c g B L R x a d P ∨ Trial c g B R L x a d P := by
  obtain ⟨q,len,⟨a,d,f,l,p⟩,block⟩ := longest avoid out start
  have part : L a=true ∨ R a=true := by
    obtain ⟨P,_,sub,_,hd,_⟩ := p
    have m := mem_verts.mp (sub (List.mem_of_mem_head? hd))
    rwa [←s.union,join,Bool.or_eq_true] at m
  rcases part with h|h
  · obtain ⟨P,t⟩ := trialOfArch s out len h f l p block
    exact ⟨a,d,P,Or.inl t⟩
  obtain ⟨P,t⟩ := trialOfArch (Ear.flipSetup s) out len h f l p block
  exact ⟨a,d,P,Or.inr t⟩

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lock (len : P.length=6)
    (low : 12 ≤ e c g (restrict P.toFinset)+contacts c x g P)
    (high : 4 ≤ #(hot c g B L x P true) → 4 ≤ #(hot c g B L x P false) →
      13 ≤ e c g (restrict P.toFinset)+contacts c x g P) :
    Locked c g B L R x a d P := by
  let v := fun i : Fin 6 => P.get (i.cast len.symm)
  have eq : P = [v 0,v 1,v 2,v 3,v 4,v 5] := by
    apply List.ext_get len
    intro n hn _
    have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨bd,good⟩ := t.chord v eq low high
  have forbid {u w} (mu : u ∈ exterior B P) (mw : w ∈ exterior B P)
      (ne : u ≠ w) {i j : Fin P.length}
      (hit : i ∈ labels c g P u) (hit' : j ∈ labels c g P w) (ij : i ≠ j) :
      ¬ ((i.val % 2 ≠ j.val % 2 ∧ c.color u w=g) ∨
          (i.val % 2 = j.val % 2 ∧ ∃ z ∈ exterior B P, z ≠ u ∧ z ≠ w ∧
            c.color u z=g ∧ c.color z w=g)) := by
    intro h
    exact t.detour v eq bd good mu mw ne (i.cast len) (j.cast len)
      (fun p => ij (Fin.cast_injective len p)) (mem_filter.mp hit).2 (mem_filter.mp hit').2 h
  have side {u} (mu : u ∈ exterior B P) {i : Fin P.length} (hit : i ∈ labels c g P u) :
      L u=true ↔ (i.val+1) % 2=0 := (t.label mu (oldHit hit)).2.1
  refine ⟨t,len,?_,?_⟩
  · intro u mu w mw pos
    obtain ⟨m,s,e⟩ := mem_filter.mp mw
    obtain ⟨n,h⟩ := mem_filter.mp mu
    obtain ⟨i,hi⟩ := card_pos.mp h
    obtain ⟨j,hj⟩ := card_pos.mp (mem_filter.mp pos).2
    have diff : i.val % 2 ≠ j.val % 2 := by
      have a := side n hi
      have b := side m hj
      revert s a b
      cases L u <;> cases L w <;> simp <;> omega
    exact forbid n m (fun e => s (congrArg L e)) hi hj (fun p => diff (by rw [p]))
      (Or.inl ⟨diff,e⟩)
  · intro u mu w mw ne z zu zw
    obtain ⟨m,s,e⟩ := mem_filter.mp zu
    obtain ⟨_,s',e'⟩ := mem_filter.mp zw
    obtain ⟨a,h⟩ := mem_filter.mp mu
    obtain ⟨b,h'⟩ := mem_filter.mp mw
    have same (i) (hi : i ∈ labels c g P u) (j) (hj : j ∈ labels c g P w) : i=j := by
      have p : i.val % 2=j.val % 2 := by
        have r := side a hi
        have q := side b hj
        revert s s' r q
        cases L u <;> cases L w <;> cases L z <;> simp <;> omega
      by_contra ij
      exact forbid a b ne hi hj ij (Or.inr ⟨p,z,m,fun e => s (congrArg L e.symm),
        fun e => s' (congrArg L e.symm),e,(c.symmetric _ _).trans e'⟩)
    obtain ⟨i,hi⟩ := card_pos.mp h
    obtain ⟨j,hj⟩ := card_pos.mp h'
    have eq := same i hi j hj
    subst j
    have au : labels c g P u={i} := eq_singleton_iff_unique_mem.mpr
      ⟨hi,fun l ml => same _ ml _ hj⟩
    have aw : labels c g P w={i} := eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun l ml => (same _ hi _ ml).symm⟩
    exact ⟨card_eq_one.mpr ⟨_,au⟩,card_eq_one.mpr ⟨_,aw⟩,au.trans aw.symm⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem impossible (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ size B)
    (five : 5 ≤ contacts c x g (verts B))
    (twelve : size B=32 → 12 ≤ contacts c x g (verts B))
    (mass : 352 ≤ 2*e c g B + 2*size (Nine.outside B)*contacts c x g (verts B) +
      size (Nine.outside B)*(size (Nine.outside B)-1)) : False := by
  obtain ⟨len,low,high⟩ := t.residual avoid big five twelve mass
  exact (t.lock len low high).impossible avoid

end Trial
end Erdos556.Nine.Large

namespace Erdos556.Nine
open Core Repair

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem largeImpossible {c : Coloring 33} {g : Color} {B L R : Mask 33}
    (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ size B) : False := by
  obtain ⟨x,out,five,twelve,mass,q,len,a,_,d,_,f,l,p⟩ := largeSeed s avoid big
  obtain ⟨_,_,_,t|t⟩ := Large.select s avoid out ⟨q,len,a,d,f,l,p⟩
  · exact t.impossible avoid big five twelve mass
  exact t.impossible avoid big five twelve mass
end Erdos556.Nine
end

-- OddLowRound
section
namespace Erdos556.OddLowRound
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddTeenGrowth OddBlock

variable {m k : ℕ} {c : Coloring m}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem under {x y t : ℕ} (a : x ≤ t) (b : y ≤ t) :
    t*(x+y) ≤ x*y + t*t := by
  have p := Nat.mul_le_mul_right (t-y) a
  rw [Nat.mul_sub,Nat.mul_sub] at p
  have q := Nat.mul_le_mul_left x b
  have z := Nat.mul_le_mul_left t b
  rw [Nat.mul_comm x t] at p q
  rw [Nat.mul_add]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem wide {x y : ℕ} (hk : 1 ≤ k) (a : x ≤ 2*k) (b : y ≤ 2*k) :
    (k+1)*(x+y) ≤ x*y + (k+1)*(2*k) := by
  by_cases h : x ≤ k+1 ∧ y ≤ k+1
  · exact (under h.1 h.2).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by omega : k+1 ≤ 2*k)) _)
  rw [Nat.mul_add]
  rcases show k+1 ≤ x ∨ k+1 ≤ y by omega with l|l
  · have p := Nat.mul_le_mul_right y l
    have q := Nat.mul_le_mul_left (k+1) a
    omega
  have p := Nat.mul_le_mul_right x l
  rw [Nat.mul_comm y x] at p
  have q := Nat.mul_le_mul_left (k+1) b
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem minimum {x y : ℕ} (h : ¬(x ≤ k+1 ∧ y ≤ k+1)) :
    (k+1)*min x y ≤ x*y := by
  rcases le_total x y with p|p
  · rw [min_eq_left p,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [min_eq_right p]
  exact Nat.mul_le_mul_right _ (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem array {a b c d : ℕ} (hk : 1 ≤ k)
    (ca : a ≤ 2*k) (cb : b ≤ 2*k) (cc : c ≤ 2*k) (cd : d ≤ 2*k)
    (r : a+b ≤ 3*k+1) (s : c+d ≤ 3*k+1) (u : a+c ≤ 3*k+1) (v : b+d ≤ 3*k+1) :
    (k+1)*(a+b+c+d-(3*k+1)) ≤ a*d + b*c := by
  have together {x y z w : ℕ} (j : x+y+z+w = a+b+c+d)
      (p : x ≤ k+1 ∧ y ≤ k+1) (q : z ≤ 2*k) (l : w ≤ 2*k) :
      (k+1)*(a+b+c+d-(3*k+1)) ≤ x*y+z*w := by
    have h := Nat.add_le_add (under p.1 p.2) (wide hk q l)
    rw [←Nat.mul_add, show x+y+(z+w) = a+b+c+d by omega] at h
    have e : (k+1)*(3*k+1) = (k+1)*(k+1)+(k+1)*(2*k) := by
      rw [←Nat.mul_add,show k+1+2*k = 3*k+1 by omega]
    rw [Nat.mul_sub]
    omega
  by_cases t : a ≤ k+1 ∧ d ≤ k+1
  · exact together (by omega) t cb cc
  by_cases f : b ≤ k+1 ∧ c ≤ k+1
  · rw [Nat.add_comm (a*d)]
    exact together (by omega) f ca cd
  have sz : a+b+c+d-(3*k+1) ≤ min a d + min b c := by omega
  have h := Nat.add_le_add (minimum t) (minimum f)
  rw [←Nat.mul_add] at h
  exact (Nat.mul_le_mul_left _ sz).trans h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shore (hk : 4 ≤ k) (ord : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) {g : Color}
    {A : Finset (Vertex m)} {s : Vertex m → Bool}
    (b : Low.Bip (c.colourGraph g) A s)
    (paths : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      route c g A x y (if s x = s y then 2*k-1 else 2*k))
    (w : Bool) : #(A.filter fun x => s x = w) ≤ 3*k+1 := by
  let L := A.filter fun x => s x = w
  let R := A.filter fun x => s x ≠ w
  let U := univ \ A
  have left : Blank c g L := by
    intro x hx y hy ne e
    obtain ⟨xA,h⟩ := mem_filter.mp hx
    obtain ⟨yA,q⟩ := mem_filter.mp hy
    exact b x xA y yA ⟨ne,e⟩ (h.trans q.symm)
  have right : Blank c g R := by
    intro x hx y hy ne e
    obtain ⟨xA,h⟩ := mem_filter.mp hx
    obtain ⟨yA,q⟩ := mem_filter.mp hy
    apply b x xA y yA ⟨ne,e⟩
    cases w <;> simp_all
  have sep : Disjoint L R := disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have outside (x) (hx : x ∈ U) : x ∉ A := (mem_sdiff.mp hx).2
  have dis {S : Finset (Vertex m)} (sub : S ⊆ A) : Disjoint U S :=
    disjoint_left.mpr fun _ hx hy => outside _ hx (sub hy)
  have size : #L + #R + #U = m := by
    have h : #L + #R = #A := card_filter_add_card_filter_not (s:=A) (fun x => s x = w)
    have y : #U + #A = m := (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
    omega
  have guards : Guards c g L R U := by
    refine ⟨left,right,sep,dis (filter_subset ..),dis (filter_subset ..),size,?_,?_⟩
    · intro x hx a ha y hy xa xy
      obtain ⟨aA,e⟩ := mem_filter.mp ha
      obtain ⟨yA,n⟩ := mem_filter.mp hy
      have dif : s a ≠ s y := fun h => n (h.symm.trans e)
      have p := paths _ aA _ yA (fun h => dif (congrArg s h))
      rw [if_neg dif] at p
      exact avoid (p.one (outside _ hx) xa xy)
    intro x hx y hy ne edge a ha z hz xa yz
    by_contra dif
    obtain ⟨aA,e⟩ := mem_filter.mp ha
    obtain ⟨zA,f⟩ := mem_filter.mp hz
    have p := paths _ aA _ zA dif
    rw [if_pos (e.trans f.symm)] at p
    exact avoid (p.two (by omega) (outside _ hx) (outside _ hy) ne xa yz edge)
  exact guards.small hk ord avoid

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sumBoth {A B : Finset (Vertex m)} {s t : Vertex m → Bool}
    (hk : 1 ≤ k)
    (left : ∀ a, #(A.filter fun x => s x = a) ≤ 3*k+1)
    (right : ∀ b, #(B.filter fun x => t x = b) ≤ 3*k+1)
    (cap : ∀ a b, #(Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece (A ∩ B) s a) t b) ≤ 2*k) :
    2*((k+1)*(#(A ∩ B)-(3*k+1))) ≤ Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both (A ∩ B) s t) := by
  let U := A ∩ B
  let F := fun a b => Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece U s a) t b
  have eq : Erdos556.OddSmallRound.both U s t = fun x y => (Erdos556.OddSmallRound.box (F true true) (F false false) x y +
      Erdos556.OddSmallRound.box (F false false) (F true true) x y) + (Erdos556.OddSmallRound.box (F true false) (F false true) x y +
      Erdos556.OddSmallRound.box (F false true) (F true false) x y) := by
    funext x y
    cases a : s x <;> cases b : s y <;> cases p : t x <;> cases q : t y <;>
      simp [Erdos556.OddSmallRound.both,Erdos556.OddSmallRound.box,F,Erdos556.OddSmallRound.piece,a,b,p,q]
  have rows (a) : #(F a true) + #(F a false) ≤ 3*k+1 := by
    rw [show #(F a true)+#(F a false)=#(Erdos556.OddSmallRound.piece U s a) from Erdos556.OddSmallRound.split (Erdos556.OddSmallRound.piece U s a) t]
    exact (card_le_card (filter_subset_filter _ inter_subset_left)).trans (left a)
  have cols (b) : #(F true b) + #(F false b) ≤ 3*k+1 := by
    have e (a) : F a b = Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece U t b) s a := by
      ext x
      simp [F,Erdos556.OddSmallRound.piece,and_left_comm,and_comm]
    rw [e,e,Erdos556.OddSmallRound.split]
    exact (card_le_card (filter_subset_filter _ inter_subset_right)).trans (right b)
  have loss := array hk (cap true true) (cap true false) (cap false true) (cap false false)
    (rows true) (rows false) (cols true) (cols false)
  rw [Nat.add_assoc _ #(Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece (A ∩ B) s false) t true),
    Erdos556.OddSmallRound.split,Erdos556.OddSmallRound.split,Erdos556.OddSmallRound.split] at loss
  change 2*((k+1)*(#U-(3*k+1))) ≤ Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both U s t)
  rw [eq,Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,
    Nat.mul_comm #(F false false),Nat.mul_comm #(F false true)]
  change (k+1)*(#U-(3*k+1)) ≤ #(F true true)*#(F false false)+#(F true false)*#(F false true) at loss
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem loss (hk : 4 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    {A B : Finset (Vertex m)} {s t : Vertex m → Bool}
    (sa : Low.Bip (c.colourGraph i) A s) (tb : Low.Bip (c.colourGraph j) B t)
    (left : ∀ a, #(A.filter fun x => s x = a) ≤ 3*k+1)
    (right : ∀ b, #(B.filter fun x => t x = b) ≤ 3*k+1) :
    2*((k+1)*(#(A ∩ B)-(3*k+1))) ≤ Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both (A ∩ B) s t) := by
  apply sumBoth (by omega) left right
  intro a b
  let L := Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece (A ∩ B) s a) t b
  have cl : Repair.Clique c g L.toList := by
    intro x hx y hy ne
    obtain ⟨o,p⟩ := mem_filter.mp (mem_toList.mp hx)
    obtain ⟨v,w⟩ := mem_filter.mp (mem_toList.mp hy)
    obtain ⟨xu,f⟩ := mem_filter.mp o
    obtain ⟨yu,h⟩ := mem_filter.mp v
    obtain ⟨xa,xb⟩ := mem_inter.mp xu
    obtain ⟨ya,yb⟩ := mem_inter.mp yu
    rcases Erdos556.OddSmallRound.allThree i j g ij ig jg (c.color x y) with e|e|e
    · exact False.elim (sa x xa y ya ⟨ne,e⟩ (f.trans h.symm))
    · exact False.elim (tb x xb y yb ⟨ne,e⟩ (p.trans w.symm))
    exact e
  change #L ≤ 2*k
  by_contra! big
  exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList];omega))

def budget (k s : ℕ) : ℕ :=
  if s=0 then (if k=10 then 248 else 301) else lowBudget k s

private def score (k x : ℕ) := Erdos556.OddSmallRound.value k x +
  4*budget k (if x=0 then 0 else 4*k+x)

private def best (k : ℕ) : ℕ → ℕ
  | 0 => score k 0
  | n+1 => max (score k (n+1)) (best k n)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem le_best {n z : ℕ} (le : z ≤ n) : score k z ≤ best k n := by
  induction n with
  | zero => simp [show z=0 by omega,best]
  | succ n ih =>
    rw [best]
    by_cases eq : z = n+1
    · rw [eq];exact le_max_left ..
    exact (ih (by omega)).trans (le_max_right ..)

private def check (k : ℕ) : Bool :=
  (List.range (2*k+1)).all fun x => (List.range (x+1)).all fun y =>
    decide (score k x + score k y + best k (min y (4*k+10-(x+y))) + 4 ≤
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem checked : check 10 = true ∧ check 11 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem arithmetic {x y z : ℕ} (hk : 10 ≤ k) (up : k ≤ 11)
    (a : x ≤ 2*k) (b : y ≤ x) (d : z ≤ y) (sz : x+y+z ≤ 4*k+10) :
    score k x + score k y + score k z <
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))) := by
  have h : check k = true := by
    rcases show k=10 ∨ k=11 by omega with rfl|rfl
    · exact checked.1
    exact checked.2
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := of_decide_eq_true (List.all_eq_true.mp p y (List.mem_range.mpr (by omega)))
  have v : score k z ≤ best k (min y (4*k+10-(x+y))) := le_best (by omega)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem finish (hk : 4 ≤ k) (eq : m = 8*k+1) (avoid : ¬HasMonoCycle c (2*k+1))
    (f : ℕ → ℕ)
    (numeric : ∀ x y z : ℕ, x ≤ 2*k → y ≤ x → z ≤ y → x+y+z ≤ 4*k+10 →
      let v := fun a => a*a+4*k*a+4*f (if a=0 then 0 else 4*k+a)
      v x + v y + v z < 4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))))
    (cores : ∀ g : Color, ∃ B : Finset (Vertex m), ∃ s : Vertex m → Bool,
      Low.Bip (c.colourGraph g) B s ∧ #B ≤ 6*k ∧ (B = ∅ ∨ 4*k < #B) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        route c g B x y (if s x = s y then 2*k-1 else 2*k)) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        k * #(univ \ B) + f #B) : False := by
  choose B s side upper order paths pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := Erdos556.OddSmallRound.arrange fun a => #(B a)
  have edgesAll := Erdos556.OddSmallRound.edgeTotal c ij ig jg eq
  have sum := Erdos556.OddTeenRound.size c ij ig jg (side i) (side j) (side g)
  let v := fun a => Erdos556.OddSmallRound.value k a + 4*f (if a=0 then 0 else 4*k+a)
  have left (a : Color) :
      4*edges (c.colourGraph a) univ + #(B a)*#(B a) ≤
        4*edges (c.colourGraph a) (B a) + v (#(B a)-4*k) + 4*k*m := by
    have q := Erdos556.OddSmallRound.balance (order a)
    have h := pay a
    have e : (if #(B a)-4*k=0 then 0 else 4*k+(#(B a)-4*k)) = #(B a) := by
      rcases order a with z|big
      · simp [z]
      split <;> omega
    unfold v
    rw [e]
    omega
  let x := #(B i)-4*k
  let y := #(B j)-4*k
  let z := #(B g)-4*k
  have le (a : Color) : #(B a)-4*k ≤ 2*k := by have := upper a;omega
  have sz : x+y+z ≤ 4*k+10 := by
    have := le i;have := le j;have := le g
    unfold x y z
    omega
  have ar : v x + v y + v z < 4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))) :=
    numeric x y z (le i) (Nat.sub_le_sub_right h₁ _) (Nat.sub_le_sub_right h₂ _) sz
  rw [←eq] at ar
  have ab := Erdos556.OddSmallRound.duplicate c ij (side i) (side j)
  have cc := Erdos556.OddSmallRound.individual c (side g)
  have xa := Erdos556.OddSmallRound.sumCross (B i) (s i)
  have xb := Erdos556.OddSmallRound.sumCross (B j) (s j)
  have xc := Erdos556.OddSmallRound.sumCross (B g) (s g)
  have h := loss hk avoid ij ig jg (side i) (side j)
    (shore hk eq avoid (side i) (paths i)) (shore hk eq avoid (side j) (paths j))
  have q : x+y-(3*k+2) ≤ #(B i ∩ B j)-(3*k+1) := by
    have u := card_union_add_card_inter (B i) (B j)
    have w : #(B i ∪ B j) ≤ m := (card_le_univ _).trans (by simp)
    have := le i;have := le j
    unfold x y
    omega
  have p := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (k+1) q)).trans h
  have aa := left i
  have bb := left j
  have zz := left g
  unfold x y z at ar
  unfold x y at p
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ofEmpty (hk : 10 ≤ k) (up : k ≤ 11) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (low : ∀ g : Color, ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T)
    (base : ∀ g : Color, ∀ H : Finset (Vertex m),
      (∀ B ⊆ H, ¬OddIn (c.colourGraph g) B → edges (c.colourGraph g) B ≤ k*#B) →
      edges (c.colourGraph g) H ≤ k*#H + (if k=10 then 248 else 301)) : False := by
  apply finish (by omega : 4 ≤ k) eq avoid (budget k)
    (fun _ _ _ => arithmetic hk up)
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := OddSmallRound.bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  obtain ⟨cap,paths⟩ := Low.bipartitePaths hk (by omega) eq avoid st col
  refine ⟨B,s,col,cap,order,paths,?_⟩
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have cap := base g univ (by
      intro T _ h
      have p := best T h
      rw [zero,card_empty,Nat.mul_zero] at p
      simpa using p)
    unfold G at zero
    rw [zero,zero_add,sdiff_empty,card_empty,budget,if_pos rfl]
    exact cap
  have pos := nonempty_iff_ne_empty.mpr empty
  have v := growLow hk up eq avoid (subset_univ B) st pos free (fun T _ => best T) (low g)
  have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
  rw [Nat.mul_add] at t
  rw [budget,if_neg (card_pos.mpr pos).ne']
  omega

end Erdos556.OddLowRound
end

-- OddEarlyPaths
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour OddSmall Low

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y z u v : V} {P : List V} {s : V → Bool} {k : ℕ}

namespace Lift

def side (s : V → Bool) (T : Finset V) (b : Bool) := T.filter fun x => s x = b
def quota (L : ℕ) (a b : Bool) := L/2 + if a=b then L % 2 else 0
def need (k L : ℕ) (a b : Bool) := k+1-quota L a b

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem apart (s : V → Bool) (U : Finset V) (b : Bool) :
    Disjoint (side s U b) (side s U (!b)) ∧ side s U b ∪ side s U (!b) = U := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro z h g
    have e := (mem_filter.mp h).2.symm.trans (mem_filter.mp g).2
    cases b <;> simp at e
  ext z;cases b <;> cases e : s z <;> simp [side,e]

structure Data (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (s : V → Bool)
    (k : ℕ) (x y : V) (P : List V) : Prop where
  stuck : Stuck G S x y P
  bip : Bip G S s
  st : strict G k S
  lo : 4 ≤ P.length
  hi : P.length+2 ≤ 2*k
  cap : ∀ b, #(side s S b) ≤ 4*k

def active (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V) :=
  (S \ C).filter fun z => 0 < d G C z

namespace Data
variable (p : Data G S s k x y P)
include p

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sub : P.toFinset ⊆ S := fun _ h => p.stuck.path.2.1 _ (List.mem_toFinset.mp h)

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem atIndex (i : Fin P.length) :
    s (P.get i)=s x ↔ i.val % 2=0 :=
  parity p.bip p.stuck.path.2.1 p.stuck.path.2.2.1 p.stuck.path.2.2.2.1 i

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lower (w : Bool) :
    quota P.length (s x) w ≤ #(side s P.toFinset w) := by
  let t := if s x = w then 0 else 1
  let i := fun j : ℕ => if h : 2*j+t < P.length then P[2*j+t] else x
  have gi (j : ℕ) (hj : j ∈ range (quota P.length (s x) w)) : 2*j+t < P.length := by
    rw [mem_range] at hj
    unfold quota at hj;unfold t;split_ifs at hj ⊢ <;> omega
  rw [←card_range (quota P.length (s x) w)]
  apply card_le_card_of_injOn i
  · intro j hj
    have h := p.atIndex ⟨2*j+t,gi j hj⟩
    unfold i
    rw [dif_pos (gi j hj)]
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),?_⟩
    simp only [List.get_eq_getElem] at h
    by_cases he : s x = w
    · rw [←he]
      exact h.mpr (by simp [t,he])
    have n := mt h.mp (by simp [t,he])
    revert n he
    cases s x <;> cases w <;> simp
  intro u hu v hv e
  unfold i at e
  rw [dif_pos (gi u hu),dif_pos (gi v hv)] at e
  exact (show u=v by have := p.stuck.path.1.getElem_inj_iff.mp e;omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem upper (w : Bool) : #(side s P.toFinset w) ≤ quota P.length (s x) w := by
  obtain ⟨d,e⟩ := apart s P.toFinset w
  have l := card_union_of_disjoint d
  rw [e,List.toFinset_card_of_nodup p.stuck.path.1] at l
  have a := p.lower (!w)
  unfold quota at *
  cases w <;> cases hx : s x <;> simp [hx] at a l ⊢ <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem room (b : Bool) : #(side s (S \ P.toFinset) b) + quota P.length (s x) b ≤ 4*k := by
  have u : side s (S \ P.toFinset) b ∪ side s P.toFinset b ⊆ side s S b := by
    unfold side;rw [←filter_union,sdiff_union_of_subset p.sub]
  have a : Disjoint (side s (S \ P.toFinset) b) (side s P.toFinset b) :=
    sdiff_disjoint.mono (filter_subset ..) (filter_subset ..)
  have q := (card_le_card u).trans (p.cap b)
  rw [card_union_of_disjoint a] at q
  exact le_trans (Nat.add_le_add_left (p.lower b) _) q

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem neighbours (m : z ∈ S) (b : Bool) (lz : s z= !b) :
    d G P.toFinset z ≤ quota P.length (s x) b := by
  apply le_trans _ (p.upper b)
  apply card_le_card
  intro j mj
  obtain ⟨h,e⟩ := mem_filter.mp mj
  have r := p.bip _ m _ (p.sub h) e
  rw [lz] at r
  refine mem_filter.mpr ⟨h,?_⟩
  revert r;cases b <;> cases s j <;> simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem supply {b : Bool} (i : Fin P.length) (si : s (P.get i)= !b) :
    need k P.length (s x) b ≤ d G (side s (active G S P.toFinset) b) (P.get i) := by
  have m : P.get i ∈ P.toFinset := List.mem_toFinset.mpr (P.get_mem _)
  have a := p.neighbours (p.sub m) b si
  have t := strict_degree G p.st (P.get i) (p.sub m)
  rw [split_d G p.sub] at t
  have le : need k P.length (s x) b ≤ d G (S \ P.toFinset) (P.get i) := by
    unfold need;omega
  apply le.trans
  apply card_le_card
  intro y my
  obtain ⟨u,h⟩ := mem_filter.mp my
  have r := p.bip _ (p.sub m) _ (mem_sdiff.mp u).1 h
  rw [si] at r
  have pos : 0 < d G P.toFinset y := card_pos.mpr ⟨_,mem_filter.mpr ⟨m,h.symm⟩⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨u,pos⟩,?_⟩,h⟩
  revert r;cases b <;> cases s y <;> simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem floor (b : Bool) :
    need k P.length (s x) b ≤ #(side s (active G S P.toFinset) b) := by
  have l := p.lo
  let i : Fin P.length := ⟨if s x=b then 1 else 0,by split <;> omega⟩
  have q := p.atIndex i
  have si : s (P.get i)= !b := by
    change _ ↔ (if s x=b then 1 else 0) % 2=0 at q
    revert q;cases b <;> cases s (P.get i) <;> cases s x <;> simp
  exact (p.supply i si).trans (card_filter_le ..)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem see {b : Bool} (aboveLimit : let A := side s (active G S P.toFinset) b; #A < d G A z + need k P.length (s x) b)
    (i : Fin P.length) (si : s (P.get i)= !b) :
    ∃ u ∈ N G (side s (active G S P.toFinset) b) z, G.Adj u (P.get i) := by
  let A := side s (active G S P.toFinset) b
  have m : N G A z ⊆ A := filter_subset ..
  have f := p.supply i si
  have l := card_sdiff_add_card_eq_card m
  by_contra! bad
  have a : N G A (P.get i) ⊆ A \ N G A z := by
    intro y my
    obtain ⟨r,h⟩ := mem_filter.mp my
    exact mem_sdiff.mpr ⟨r,fun yN => bad y yN h.symm⟩
  have le : need k P.length (s x) b ≤ #(A \ N G A z) := f.trans (card_le_card a)
  change #A < #(N G A z)+need k P.length (s x) b at aboveLimit
  omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem same (i j : Fin P.length) (eq : i.val % 2 = j.val % 2) :
    s (P.get i)=s (P.get j) := by
  have f := p.atIndex i
  have g := p.atIndex j
  rw [eq] at f
  have e := f.trans g.symm
  revert e
  cases s (P.get i) <;> cases s (P.get j) <;> cases s x <;> simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem witness {b : Bool}
    (hu : u ∈ side s (active G S P.toFinset) b) :
    ∃ i : Fin P.length, s (P.get i)= !b ∧ G.Adj u (P.get i) := by
  obtain ⟨mu,su⟩ := mem_filter.mp hu
  obtain ⟨nu,pos⟩ := mem_filter.mp mu
  obtain ⟨w,mw⟩ := card_pos.mp pos
  obtain ⟨h,e⟩ := mem_filter.mp mw
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h)
  have r := p.bip _ (mem_sdiff.mp nu).1 _ (p.sub h) e
  rw [su] at r
  refine ⟨i,?_,e⟩
  revert r;cases b <;> cases s (P.get i) <;> simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem linked (hz : z ∈ S \ P.toFinset)
    {b : Bool} (hu : u ∈ N G (side s (active G S P.toFinset) b) z)
    (hv : v ∈ N G (side s (active G S P.toFinset) b) z)
    {i j : Fin P.length} (step : j.val = i.val+2)
    (a : G.Adj u (P.get i)) (c : G.Adj v (P.get j)) : u=v := by
  by_contra ne
  obtain ⟨mu,h⟩ := mem_filter.mp hu
  obtain ⟨mv,e⟩ := mem_filter.mp hv
  have gu := (mem_filter.mp (mem_filter.mp mu).1).1
  have gv := (mem_filter.mp (mem_filter.mp mv).1).1
  have q : Outside G S P [u,z,v] := by
    constructor
    · intro w wmem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at wmem
      rcases wmem with rfl|rfl|rfl <;> assumption
    · simp [ne,h.ne.symm,e.ne]
    · simp [h.symm,e]
  exact splice p.stuck q (i:=⟨0,by simp⟩) (j:=⟨2,by simp⟩)
    (a:=i) (b:=j) (by simp) (by simpa using step) a c

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sparse {b : Bool} (hz : z ∈ S \ P.toFinset)
    (aboveLimit : let A := side s (active G S P.toFinset) b; #A < d G A z + need k P.length (s x) b) :
    d G (side s (active G S P.toFinset) b) z ≤ 1 := by
  let A := side s (active G S P.toFinset) b
  have l := p.lo
  let t := if s x=b then 1 else 0
  have st : t ≤ 1 := by unfold t;split <;> omega
  let i : Fin P.length := ⟨t,by omega⟩
  let j : Fin P.length := ⟨t+2,by omega⟩
  have si : s (P.get i)= !b := by
    have q := p.atIndex i
    change _ ↔ (if s x=b then 1 else 0) % 2=0 at q
    revert q;cases b <;> cases s (P.get i) <;> cases s x <;> simp
  obtain ⟨a,ha,ea⟩ := p.see aboveLimit i si
  obtain ⟨c,hc,ec⟩ := p.see aboveLimit j ((p.same j i (by change (t+2) % 2=t % 2;omega)).trans si)
  have ac := p.linked hz ha hc rfl ea ec
  have key (v : V) (mv : v ∈ N G A z) (r : Fin P.length)
      (sr : s (P.get r)= !b) (ev : G.Adj v (P.get r)) : v=a := by
    induction n : r.val using Nat.strong_induction_on generalizing v r with
    | ind n ih =>
      have eq : r.val % 2 = t := by
        have pr := p.atIndex r
        rw [sr] at pr
        unfold t
        revert pr
        cases b <;> cases s x <;> simp
      by_cases h : r.val=t
      · have e : r=i := Fin.ext h
        subst r
        exact (p.linked hz mv hc rfl ev ec).trans ac.symm
      let r' : Fin P.length := ⟨r.val-2,by omega⟩
      have u : r'.val=r.val-2 := rfl
      have sr' := (p.same r' r (by omega)).trans sr
      obtain ⟨w,mw,ew⟩ := p.see aboveLimit r' sr'
      exact (p.linked hz mw mv (by omega) ew ev).symm.trans (ih _ (by omega) w mw r' sr' ew rfl)
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨r,sr,eu⟩ := p.witness (mem_filter.mp hu).1
  obtain ⟨i,si,ev⟩ := p.witness (mem_filter.mp hv).1
  exact (key _ hu r sr eu).trans (key _ hv i si ev).symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem near (hz : z ∈ S \ P.toFinset) (hu : u ∈ S \ P.toFinset)
    (h : G.Adj z u) {i j : Fin P.length} (step : j.val = i.val+1)
    (a : G.Adj z (P.get i)) (c : G.Adj u (P.get j)) : False := by
  have q : Outside G S P [z,u] := by
    constructor
    · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff];exact ⟨hz,hu,fun _ => trivial⟩
    · simp [h.ne]
    · simp [h]
  exact splice p.stuck q (i:=⟨0,by simp⟩) (j:=⟨1,by simp⟩)
    (a:=i) (b:=j) (by simp) (by simpa using step) a c

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem avoid {b : Bool} (hz : z ∈ side s (active G S P.toFinset) (!b)) :
    d G (side s (active G S P.toFinset) b) z ≤
      #(side s (active G S P.toFinset) b) - need k P.length (s x) b := by
  by_contra! lt
  have aboveLimit : #(side s (active G S P.toFinset) b) <
      d G (side s (active G S P.toFinset) b) z + need k P.length (s x) b := by omega
  have mz := (mem_filter.mp (mem_filter.mp hz).1).1
  obtain ⟨i,si,ei⟩ := p.witness hz
  rw [Bool.not_not] at si
  have l := p.lo
  have side' (j : Fin P.length) (h : j.val=i.val+1 ∨ i.val=j.val+1) :
      s (P.get j)= !b := by
    have a := p.atIndex i
    have c := p.atIndex j
    rw [si] at a
    revert a c
    cases s (P.get j) <;> cases b <;> cases s x <;> simp <;> omega
  by_cases hi : i.val+1<P.length
  · let j : Fin P.length := ⟨i.val+1,hi⟩
    obtain ⟨u,hu,eu⟩ := p.see aboveLimit j (side' j (Or.inl rfl))
    obtain ⟨mu,e⟩ := mem_filter.mp hu
    exact p.near mz (mem_filter.mp (mem_filter.mp mu).1).1 e rfl ei eu
  let j : Fin P.length := ⟨i.val-1,by omega⟩
  have ij : i.val=j.val+1 := by change i.val=i.val-1+1;omega
  obtain ⟨u,hu,eu⟩ := p.see aboveLimit j (side' j (Or.inr ij))
  obtain ⟨mu,e⟩ := mem_filter.mp hu
  exact p.near (mem_filter.mp (mem_filter.mp mu).1).1 mz e.symm ij eu ei

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem spare (hz : z ∈ S \ P.toFinset) (b : Bool) :
    let A := side s (active G S P.toFinset) b
    d G A z ≤ #A - min (need k P.length (s x) b) (#A-1) := by
  intro A
  by_cases aboveLimit : #A < d G A z + need k P.length (s x) b
  · have a : d G A z ≤ 1 := p.sparse hz aboveLimit
    have u : d G A z ≤ #A := card_filter_le ..
    omega
  omega

end Data

variable {A B U W Z : Finset V}

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem flip (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (∑ x ∈ A, d G B x) = ∑ y ∈ B, d G A y := by
  simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G A B (fun _ => 1)

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem opp (bip : Bip G S s) (sub : B ⊆ S) (mz : z ∈ S) {b : Bool} (sz : s z = b) :
    d G B z = d G (side s B (!b)) z := by
  unfold d
  congr 1
  ext v
  simp only [N,side,mem_filter]
  refine ⟨fun ⟨h,e⟩ => ⟨⟨h,?_⟩,e⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have r := bip _ mz _ (sub h) e
  rw [sz] at r
  revert r;cases b <;> cases s v <;> simp

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem oppSum (bip : Bip G S s) (a : A ⊆ S) (d' : B ⊆ S) (b : Bool) :
    (∑ z ∈ side s A b, d G B z) = ∑ z ∈ side s A b, d G (side s B (!b)) z := by
  refine sum_congr rfl fun z hz => ?_
  exact opp bip d' (a (mem_filter.mp hz).1) (mem_filter.mp hz).2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shore (bip : Bip G S s) (sub : A ⊆ S) (b : Bool) :
    edges G A = ∑ z ∈ side s A b, d G (side s A (!b)) z := by
  have e := hand G A
  obtain ⟨d',u⟩ := apart s A b
  have l := sum_union d' (f:=d G A)
  rw [u,e,oppSum bip sub sub,oppSum bip sub sub (!b),Bool.not_not,flip G _ (side s A b)] at l
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem part (sub : W ⊆ U) (s : V → Bool) (b : Bool) :
    #(side s W b) + #(side s (U \ W) b) = #(side s U b) := by
  have a : Disjoint (side s W b) (side s (U \ W) b) :=
    disjoint_sdiff.mono (filter_subset ..) (filter_subset ..)
  rw [←card_union_of_disjoint a,side,side,←filter_union,union_sdiff_of_subset sub];rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem two (A : Finset V) (s : V → Bool) (b : Bool) :
    #(side s A b) + #(side s A (!b)) = #A := by
  obtain ⟨d,e⟩ := apart s A b
  rw [←card_union_of_disjoint d,e]

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cut {q : ℕ} (bound : ∀ z ∈ A, d G B z ≤ q) :
    (∑ z ∈ A, d G B z) ≤ #A*q := by
  simpa using sum_le_card_nsmul A (fun z => d G B z) q bound

def bill (n X : ℕ) := X - min n (X-1)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem spread (bip : Bip G S s) (us : U ⊆ S) (sub : W ⊆ U)
    (b : Bool) (n : Bool → ℕ)
    (bound : ∀ c z, z ∈ U → d G (side s W c) z ≤ bill (n c) #(side s W c)) (k : ℕ) :
    k*#(side s W b) ≤ edges G W + shortfall G k U +
      #(side s (U \ W) (!b))*bill (n b) #(side s W b) := by
  let A := side s W b
  have a : A ⊆ U := (filter_subset ..).trans sub
  have e : ∑ _ ∈ A, k ≤ ∑ z ∈ A, (d G U z + (k-d G U z)) :=
    sum_le_sum fun _ _ => by omega
  have f : (∑ z ∈ A, (k-d G U z)) ≤ shortfall G k U := sum_le_sum_of_subset a
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib] at e
  have r (z : V) := split_d G sub z
  have t : (∑ z ∈ A, d G U z) =
      edges G W + ∑ z ∈ side s (U \ W) (!b), d G A z := by
    simp_rw [r]
    rw [sum_add_distrib,flip G _ A,←oppSum bip (sub.trans us) (sdiff_subset.trans us),
      shore bip (sub.trans us) b,←oppSum bip (sub.trans us) (sub.trans us)]
  have u : (∑ z ∈ side s (U \ W) (!b), d G A z) ≤
      #(side s (U \ W) (!b))*bill (n b) #A :=
    cut fun z hz => bound _ z (mem_sdiff.mp (mem_filter.mp hz).1).1
  change k*#A ≤ edges G W+shortfall G k U+_ * bill (n b) #A
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem total (bip : Bip G S s) (us : U ⊆ S) (sub : W ⊆ U)
    (b : Bool) (n : Bool → ℕ)
    (bound : ∀ c z, z ∈ U → d G (side s W c) z ≤ bill (n c) #(side s W c)) :
    let Z := U \ W
    edges G U ≤ edges G W + #(side s Z b)*#(side s Z (!b)) +
      #(side s Z b)*bill (n (!b)) #(side s W (!b)) +
      bill (n b) #(side s W b) * #(side s Z (!b)) := by
  intro Z
  have zs : Z ⊆ S := sdiff_subset.trans us
  have a := cross_bound G (side s Z b) (side s Z (!b))
  rw [←shore bip zs b,Nat.mul_comm] at a
  have t (c : Bool) : (∑ z ∈ side s Z c, d G W z) ≤
      #(side s Z c)*bill (n (!c)) #(side s W (!c)) := by
    rw [oppSum bip zs (sub.trans us)]
    exact cut fun z hz => bound _ z (mem_sdiff.mp (mem_filter.mp hz).1).1
  have l := t b
  have r := t (!b)
  rw [Bool.not_not,Nat.mul_comm] at r
  obtain ⟨d',u⟩ := apart s Z b
  have m := sum_union d' (f:=d G W)
  rw [u,flip G Z W] at m
  have h : edges G U = edges G Z + edges G W + ∑ z ∈ W, d G Z z := split_edges G sub
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem excess (a d k h : ℕ) (cap : a ≤ h) :
    (k+1)*a ≤ (a-1)*(d+1) + (h-1)*(k-d) + (if 0 < a then k+1 else 0) := by
  by_cases hz : a = 0
  · simp [hz]
  rw [if_pos (show 0 < a by omega)]
  have e := Nat.mul_le_mul_left (a-1) (show k+1 ≤ d+1+(k-d) by omega)
  have u := Nat.mul_le_mul_right (k-d) (show a-1 ≤ h-1 by omega)
  rw [Nat.mul_add (a-1) (d+1),Nat.mul_comm (a-1) (k+1),Nat.mul_sub,Nat.mul_one] at e
  omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem positive (a : V → ℕ) (k h : ℕ)
    (small : ∀ x ∈ U, a x ≤ h) :
    (k+1)*(∑ x ∈ U, a x) ≤
      (∑ x ∈ U, (a x-1)*(d G U x+1)) + (h-1)*shortfall G k U +
        (k+1)*#(U.filter fun x => 0 < a x) := by
  have t := sum_le_sum (s:=U) (fun x hx => excess (a x) (d G U x) k h (small x hx))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul,
    Nat.mul_comm _ (k+1)] at t
  exact t

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pay {L m A D E C T H J X Y : ℕ} (hi : L+2 ≤ 2*k)
    (ht : T = k*L+1-L*L/4)
    (d1 : k*L+D < C+A) (d2 : k*(m+L) < C+A+H)
    (cap : 4*C ≤ L*L)
    (p : J+E+L % 2*X ≤ (L-1)/2*m)
    (u : (k+1)*A ≤ J+(L/2+L % 2-1)*D+(k+1)*(X+Y)) :
    ∃ F : ℕ, k*m ≤ H+D+F ∧
      (k+1)*T+L % 2*X+E+(k+1-L/2-L % 2)*D+(k+1)*F ≤ (L-1)/2*m+(k+1)*(X+Y) := by
  have t := Nat.mul_le_mul_right L (show L ≤ 4*k by omega)
  rw [Nat.mul_assoc] at t
  rw [Nat.mul_add] at d2
  let F := A-T-D
  have eq : A=T+D+F := by unfold F;omega
  refine ⟨F,by unfold F;omega,?_⟩
  have d := Nat.mul_le_mul_right D
    (show (L/2+L % 2-1)+(k+1-L/2-L % 2) ≤ k+1 by omega)
  rw [Nat.add_mul] at d
  rw [eq,Nat.mul_add,Nat.mul_add] at u
  omega

namespace Data
variable (p : Data G S s k x y P)
include p

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem paid :
    let L := P.length
    let U := S \ P.toFinset
    let W := active G S P.toFinset
    let D := shortfall G k U
    let X := #(side s W (s x))
    let Y := #(side s W (!(s x)))
    ∃ F : ℕ, k*#U ≤ edges G U+D+F ∧
      (k+1)*(k*L+1-L*L/4)+L % 2*X+edges G W+(k+1-L/2-L % 2)*D+(k+1)*F ≤
         (L-1)/2*#U+(k+1)*(X+Y) := by
  intro L U W D X Y
  have eq : #P.toFinset = L := List.toFinset_card_of_nodup p.stuck.path.1
  have size : #U+L = #S := eq ▸ card_sdiff_add_card_eq_card p.sub
  have cap := OddBlock.mantel G (S:=P.toFinset)
    (Bip.noOdd (s:=s) (fun a ha b hb e => p.bip a (p.sub ha) b (p.sub hb) e))
  rw [eq] at cap
  have l : 4 ≤ L := p.lo
  obtain ⟨d1,d2⟩ := demands G (strict_block G p.st) p.sub (by omega)
  rw [eq,Nat.mul_zero,Nat.add_zero] at d1
  rw [Nat.mul_zero,Nat.add_zero] at d2
  have h : ∀ z ∈ U, d G P.toFinset z ≤ L/2+L % 2 := by
    intro z mz
    have a := p.neighbours (mem_sdiff.mp mz).1 (!(s z)) (by simp)
    apply a.trans
    change quota L _ _ ≤ _
    unfold quota;split <;> omega
  have b := positive (G:=G) (d G P.toFinset) k _ h
  have e : X+Y=#W := two W s (s x)
  apply pay (X:=X) (Y:=Y) p.hi rfl d1 (by rw [size];exact d2) cap (price p.stuck p.bip p.lo)
  rw [e]
  exact b

end Data

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Data.fail (p : Data G S s k x y P) (hk : 5 ≤ k) (up : k ≤ 9)
    (size : #S ≤ Account.top k P.length) : False := by
  let L := P.length
  let U := S \ P.toFinset
  let W := active G S P.toFinset
  let Z := U \ W
  let b := s x
  let X := #(side s W b)
  let Y := #(side s W (!b))
  let u := #(side s Z b)
  let v := #(side s Z (!b))
  let E := edges G W
  let D := shortfall G k U
  let n := need k L b
  have sub : W ⊆ U := filter_subset ..
  have us : U ⊆ S := sdiff_subset
  have qx : n b = k+1-L/2-L % 2 := by simp [n,need,quota,Nat.sub_sub]
  have qy : n (!b) = k+1-L/2 := by cases e : b <;> simp [n,e,need,quota]
  have rx : quota L b b = L/2+L % 2 := by simp [quota]
  have ry : quota L b (!b) = L/2 := by cases b <;> simp [quota]
  have xl : n b ≤ X := p.floor b
  have yl : n (!b) ≤ Y := p.floor (!b)
  have xu : X+u+quota L b b ≤ 4*k := by
    change #(side s W b)+#(side s (U \ W) b)+_ ≤ _
    rw [part sub];exact p.room b
  have yu : Y+v+quota L b (!b) ≤ 4*k := by
    change #(side s W (!b))+#(side s (U \ W) (!b))+_ ≤ _
    rw [part sub];exact p.room (!b)
  have eq : X+Y+u+v = #U := by
    have a : X+Y = #W := two W s b
    have d : u+v = #Z := two Z s b
    have z : #Z+#W = #U := card_sdiff_add_card_eq_card sub
    omega
  have e : #U+L = #S := by
    have f := card_sdiff_add_card_eq_card p.sub
    rwa [List.toFinset_card_of_nodup p.stuck.path.1] at f
  have hot (c : Bool) : E ≤ #(side s W (!c))*(#(side s W c)-n c) := by
    unfold E
    rw [shore p.bip (sub.trans us) (!c),Bool.not_not]
    exact cut fun _ hz => p.avoid hz
  have bound : ∀ c z, z ∈ U → d G (side s W c) z ≤ bill (n c) #(side s W c) :=
    fun c _ hz => p.spare hz c
  obtain ⟨F,pay,price⟩ := p.paid
  have left : k*X ≤ E+D+v*bill (n b) X := spread p.bip us sub b n bound k
  have right : k*Y ≤ E+D+u*bill (n (!b)) Y := by
    have a := spread p.bip us sub (!b) n bound k
    rw [Bool.not_not] at a
    exact a
  have all : edges G U ≤ E+u*v+u*bill (n (!b)) Y+bill (n b) X*v :=
    total p.bip us sub b n bound
  apply Account.impossible (L:=L) (X:=X) (Y:=Y) (u:=u) (v:=v) (E:=E) (D:=D) (W:=F)
    hk up p.lo p.hi (by omega) (by omega) (by omega) (by omega)
  · change #S ≤ Account.top k L at size;omega
  · rw [←qx,←qy]
    refine le_min ?_ (hot b)
    have h := hot (!b)
    rw [Bool.not_not] at h
    exact h
  · rw [eq];exact price
  · rw [←qx]
    unfold bill at left;omega
  · rw [←qy]
    unfold bill at right;omega
  · rw [eq,←qx,←qy]
    change k*#U ≤ edges G U + D + F at pay
    unfold bill at all
    omega

end Lift

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem extend (hk : 5 ≤ k) (up : k ≤ 9)
    (b : Bip G S s) (st : strict G k S)
    (lim : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (q : PathOn G S x y P) (lo : 4 ≤ P.length) (hi : P.length+2 ≤ 2*k)
    (size : #S ≤ Account.top k P.length) :
    ∃ R : List V, PathOn G S x y R ∧ R.length = P.length+2 := by
  by_contra bad
  exact Lift.Data.fail (G:=G) (S:=S) (s:=s) (P:=P) (x:=x) (y:=y)
    ⟨⟨q,bad⟩,b,st,lo,hi,lim⟩ hk up size

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem fromSeed (hk : 5 ≤ k) (up : k ≤ 9)
    (b : Bip G S s) (st : strict G k S)
    (lim : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    {n : ℕ} (hi : n ≤ 2*k) (isOdd : s x=s y ↔ n % 2=1)
    (p : PathOn G S x y P) (lo : 4 ≤ P.length) (stop : P.length ≤ n+1)
    (ok : #S ≤ 8*k-7 ∧ k ≤ 8 ∨ #S ≤ 6*k ∨ 8 ≤ k ∧ 8 ≤ P.length ∧ #S ≤ 8*k) :
    ∃ R : List V, PathOn G S x y R ∧ R.length=n := by
  have key (Q : List V) (q : PathOn G S x y Q)
      (l : P.length ≤ Q.length) (u : Q.length ≤ n+1) :
      ∃ R : List V, PathOn G S x y R ∧ R.length=n := by
    induction r : n-Q.length using Nat.strong_induction_on generalizing Q with
    | ind i ih =>
      by_cases short : Q.length ≤ n-2
      · have size : #S ≤ Account.top k Q.length := by
          unfold Account.top;split_ifs <;> omega
        obtain ⟨R,r,e⟩ := extend hk up b st lim q (by omega) (by omega) size
        exact ih (n-R.length) (by omega) R r (by omega) (by omega) rfl
      refine ⟨Q,q,?_⟩
      obtain ⟨_,sub,ch,f,last⟩ := q
      have pr := parity b sub ch f ⟨Q.length-1,by omega⟩
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at last
      simp only [List.get_eq_getElem,last] at pr
      have iff := pr.symm.trans (eq_comm.trans isOdd)
      clear pr isOdd
      rcases iff with ⟨mp,mpr⟩
      by_cases e : n % 2=1
      · have := mpr e;omega
      have := mt mp e
      omega
  exact key P p le_rfl stop

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem endLengths (hk : 5 ≤ k) (up : k ≤ 9)
    (b : Bip G S s) (st : strict G k S)
    (lim : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (size : #S ≤ 8*k)
    (ok : (8 ≤ k ∧ (#S ≤ 7*k+1 ∨ s x ≠ s y)) ∨ (k ≤ 7 ∧ #S ≤ 8*k-7))
    (start : ∃ Q : List V, PathOn G S x y Q ∧ (if 8 ≤ k then 8 else 4) ≤ Q.length)
    {n : ℕ} (lo : 2*k-1 ≤ n) (hi : n ≤ 2*k) (isOdd : s x=s y ↔ n % 2=1) :
    ∃ R : List V, PathOn G S x y R ∧ R.length=n := by
  obtain ⟨P,p,l,u⟩ := shortSeed b st (by
    rcases ok with ⟨h,d⟩|⟨h,d⟩
    · exact Or.inl ⟨h,up,if_pos h,d.imp_right fun f => ⟨size,f⟩⟩
    exact Or.inr ⟨hk,up,d,if_neg (by omega)⟩) start
  exact fromSeed hk up b st lim hi isOdd p (by split at l <;> omega) (by omega)
    (by split at l <;> omega)

section Core
variable {m : ℕ} {c : Coloring m} {g : Color} {S : Finset (Vertex m)}
  {s : Vertex m → Bool}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem supply (hk : 5 ≤ k) (up : k ≤ 9) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s)
    (ok : 8 ≤ k ∨ #S ≤ 8*k-7) : Supply c g S s k (2*k-1) := by
  let G := c.colourGraph g
  let L := S.filter fun x => s x = false
  let R := S.filter fun x => s x = true
  let X := univ \ S
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact b x a y d ⟨ne,e⟩ (u.trans v.symm)
  have lim (w : Bool) : #(S.filter fun x => s x = w) ≤ 4*k :=
    (blank w).bound (by omega) avoid
  have ls : L ⊆ S := filter_subset ..
  have rs : R ⊆ S := filter_subset ..
  have dis : Disjoint L R := Finset.disjoint_left.mpr (by
    intro x hx hy
    have eq := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction)
  have uni : L ∪ R = S := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    cases s x <;> simp
  have size : #L + #R = #S := by rw [←card_union_of_disjoint dis,uni]
  have a : #L ≤ 4*k := lim false
  have d : #R ≤ 4*k := lim true
  have cap : #S ≤ 8*k := by omega
  have u : #X + #S = m := (card_sdiff_add_card_eq_card (subset_univ S)).trans (by simp)
  have cross (x) (hx : x ∈ L) (y) (hy : y ∈ R) (good : Good G S k x) :
      route c g S x y (2*k) := by
    have dif : s x ≠ s y := by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2];decide
    have ne : x ≠ y := fun e => dif (congrArg s e)
    exact endLengths hk up b st lim cap (by by_cases h : 8 ≤ k;exact Or.inl ⟨h,Or.inr dif⟩;exact Or.inr ⟨by omega,ok.resolve_left h⟩) (good _ (rs hy) ne) (by omega)
      le_rfl (iff_of_false dif (by omega))
  have covered := many hk up st b cap
  have size' : #S ≤ 7*k+1 := by
    by_contra! large
    obtain ⟨W,loss,good⟩ : ∃ W : Finset (Vertex m), #(S \ W) ≤ 2 ∧ ∀ x ∈ W, Good G S k x := by
      rcases covered with good|⟨_,W,_,loss,good⟩
      · exact ⟨S,by simp,good⟩
      exact ⟨W,loss,good⟩
    let Y := X.filter fun z => #(hits c g L z) ≤ 2
    let Z := X \ Y
    have ys : Y ⊆ X := filter_subset ..
    have zs : Z ⊆ X := sdiff_subset
    have few (z) (hz : z ∈ Z) : #(hits c g R z) ≤ 2 := by
      obtain ⟨out,notY⟩ := mem_sdiff.mp hz
      have h : #(S \ W) < #(hits c g L z) := by
        by_contra! l
        exact notY (mem_filter.mpr ⟨out,l.trans loss⟩)
      obtain ⟨x,hm,n⟩ := exists_mem_notMem_of_card_lt_card h
      obtain ⟨hx,e⟩ := mem_filter.mp hm
      have inW : x ∈ W := by by_contra no; exact n (mem_sdiff.mpr ⟨ls hx,no⟩)
      by_contra! hi
      obtain ⟨y,mem⟩ := card_pos.mp (show 0 < #(hits c g R z) by omega)
      obtain ⟨hy,f⟩ := mem_filter.mp mem
      exact avoid ((cross _ hx _ hy (good _ inW)).one (mem_sdiff.mp out).2 e f)
    have lsep : Disjoint Y L :=
      Finset.disjoint_left.mpr fun _ hz hx => (mem_sdiff.mp (ys hz)).2 (ls hx)
    have rsep : Disjoint Z R :=
      Finset.disjoint_left.mpr fun _ hz hx => (mem_sdiff.mp (zs hz)).2 (rs hx)
    have lc : #Y + #L ≤ 4*k := (blank false).capacity (by omega) avoid
      (by change _ ≤ #L;omega) lsep (fun _ hz => (mem_filter.mp hz).2)
    have rc : #Z + #R ≤ 4*k := (blank true).capacity (by omega) avoid
      (by change _ ≤ #R;omega) rsep few
    have cover : #Z + #Y = #X := card_sdiff_add_card_eq_card ys
    omega
  have all : ∀ x ∈ S, Good G S k x := covered.elim id (fun h => by have := h.1;omega)
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  exact endLengths hk up b st lim cap (by by_cases h : 8 ≤ k;exact Or.inl ⟨h,Or.inl size'⟩;exact Or.inr ⟨by omega,ok.resolve_left h⟩) (all _ hx _ hy ne) lo hi isOdd

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bipartitePaths (hk : 5 ≤ k) (up : k ≤ 9) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s)
    (ok : 8 ≤ k ∨ #S ≤ 8*k-7) :
    Finset.card S ≤ 6*k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      route c g S x y (if s x = s y then 2*k-1 else 2*k) := by
  have t := supply hk up ord avoid st b ok
  refine ⟨t.cap (by omega) (by omega) ord avoid,?_⟩
  intro x hx y hy ne
  apply t.paths _ hx _ hy ne
  · split <;> omega
  · split <;> omega
  · split
    · rename_i e;exact iff_of_true e (by omega)
    · rename_i e;exact iff_of_false e (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem supply89 (hk : 8 ≤ k) (up : k ≤ 9) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    Supply c g S s k (2*k-5) := by
  obtain ⟨size,h⟩ := bipartitePaths (by omega) up ord avoid st b (Or.inl hk)
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact b x a y d ⟨ne,e⟩ (u.trans v.symm)
  have lim (w : Bool) : #(S.filter fun x => s x = w) ≤ 4*k :=
    (blank w).bound (by omega) avoid
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  obtain ⟨T,t,z⟩ := h _ hx _ hy ne
  obtain ⟨P,p,l,u⟩ := shortSeedTight b st hk up size (x:=x) (y:=y)
    ⟨T,t,by split at z <;> omega⟩
  exact fromSeed (by omega) up b st lim hi isOdd p l (by omega) (Or.inr (Or.inl size))

end Core

end Erdos556.OddEarly
end

-- OddTenBound
section
namespace Erdos556.OddTenBound
open Finset SimpleGraph Six Levels OddGeneral OddBlock OddFinite OddEar OddLower EvenCore
open OddMid (firstContact lastContact weakBound need)
open OddPanFinish (charge)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C H : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem nocut (size : #S ≤ 4*k) (st : strict G k S) : NoCut G S := by
  intro z zs A B an bn dis cover
  by_contra h
  have no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb ab => h ⟨a,ha,b,hb,ab⟩
  have pc : Piece G S S z := ⟨Subset.rfl,zs,fun _ _ _ _ h _ => h⟩
  have pa := subpiece G pc zs cover no (Or.inr rfl)
  have pb := subpiece G pc zs ((union_comm B A).trans cover)
    (fun b hb a ha e => no a ha b hb e.symm) (Or.inr rfl)
  have za : z ∉ A := by intro e; have h := mem_union_left B e;rw [cover] at h;simp at h
  have zb : z ∉ B := by intro e; have h := mem_union_right A e;rw [cover] at h;simp at h
  have sa := card_insert_of_notMem za
  have sb := card_insert_of_notMem zb
  have ah := card_pos.mpr an
  have bh := card_pos.mpr bn
  have sz := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,card_erase_of_mem zs] at sz
  have ma := size_floor G (transfer G st pa) (by omega)
  have mb := size_floor G (transfer G st pb) (by omega)
  omega

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem triangleEar (e : Ear G S D p v) (big : 3 ≤ p) (sd : D ⊆ S) (card : #D=3)
    (cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y) :
    ∃ l, 5 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l := by
  have inside (i : ℕ) (hi : i ≤ p+1) : v i ∈ S := by
    by_cases l : i=0
    · subst i; exact sd e.start
    by_cases r : i=p+1
    · subst i;exact sd e.stop
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  have ne : v (p+1) ≠ v 0 := by
    intro h
    have := e.inj _ _ le_rfl (by omega) h
    omega
  by_cases odd : p % 2=1
  · refine ⟨p+2,by omega,by omega,occurs_nat G (w:=v) (fun i hi => inside i (by omega))
      (fun i j hi hj => e.inj i j (by omega) (by omega)) (fun i hi => e.edge i (by omega)) ?_⟩
    exact cl _ e.stop _ e.start ne
  have haveZ : 0 < #((D.erase (v 0)).erase (v (p+1))) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,e.stop⟩),card_erase_of_mem e.start,card]
    decide
  obtain ⟨z,hz⟩ := card_pos.mp haveZ
  obtain ⟨zs,h⟩ := mem_erase.mp hz
  obtain ⟨z0,zd⟩ := mem_erase.mp h
  have fresh (i : ℕ) (hi : i ≤ p+1) : z ≠ v i := by
    by_cases l : i=0
    · subst i; exact z0
    by_cases r : i=p+1
    · subst i; exact zs
    exact fun eq => (mem_sdiff.mp (e.internal i (by omega) (by omega))).2 (eq ▸ zd)
  let w := fun i => if i = p+2 then z else v i
  refine ⟨p+3,by omega,by omega,occurs_nat G (w:=w) ?_ ?_ ?_ ?_⟩
  · intro i hi; unfold w; split
    · exact sd zd
    exact inside i (by omega)
  · intro i j hi hj eq
    unfold w at eq; split_ifs at eq
    · omega
    · exact False.elim (fresh _ (by omega) eq)
    · exact False.elim (fresh _ (by omega) eq.symm)
    exact e.inj _ _ (by omega) (by omega) eq
  · intro i hi
    by_cases endpt : i = p+1
    · subst i;simpa [w] using cl _ e.stop _ zd zs.symm
    unfold w
    rw [if_neg (by omega),if_neg (by omega)]
    exact e.edge i (by omega)
  · simpa [w] using cl _ zd _ e.start z0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem long (hk : 9 ≤ k) (st : strict G k S) (nc : NoCut G S)
    (odd : OddIn G S) : ∃ l, 5 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l := by
  obtain ⟨l,hl,o,cy⟩ := odd
  by_cases big : 5 ≤ l
  · exact ⟨l,big,o,cy⟩
  have eq : l=3 := by omega
  subst l
  obtain ⟨f,fi,fm,fe⟩ := cy
  let D := univ.image f
  have sd : D ⊆ S := by
    intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
  have card : #D = 3 := by simp [D,card_image_of_injective _ fi]
  have cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y := by
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have ij : i ≠ j := fun h => ne (congrArg f h)
    have step : j = next i ∨ i = next j := by
      fin_cases i <;> fin_cases j <;> first | decide | contradiction
    rcases step with h|h
    · rw [h]; exact fe i
    rw [h];exact (fe j).symm
  have sz : 2*k+1 ≤ #S := by
    have vs := fm (0 : Fin 3)
    have pc : Piece G S S (f 0) := ⟨Subset.rfl,vs,fun _ _ _ _ h _ => h⟩
    have := card_le_card sd
    exact size_floor G (transfer G st pc) (by omega)
  have dense : 1 * (#(S \ D)-1) < edges G (S \ D) := by
    have q : ∀ u ∈ S \ D, 3 ≤ d G (S \ D) u := by
      intro u hu
      have a := strict_degree G st u (mem_sdiff.mp hu).1
      rw [split_d G sd] at a
      have le : d G D u ≤ #D := card_le_card (filter_subset ..)
      omega
    have s := sum_le_sum q
    rw [hand,sum_const,smul_eq_mul] at s
    rw [card_sdiff_of_subset sd] at *
    omega
  obtain ⟨p,hp,v,ear⟩ := earOfDensity nc sd (by omega) Subset.rfl (by decide)
    (by decide : 3 ≤ 1+2) dense
  exact triangleEar ear hp sd card cl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem seed (hk : 9 ≤ k) (size : #S ≤ 4*k)
    (st : strict G k S) (nc : NoCut G S) (odd : OddIn G S)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, 5 ≤ l ∧ l+2 ≤ 2*k+1 ∧ l % 2 = 1 ∧ Occurs G S l ∧ ¬ Occurs G S (l+2) := by
  classical
  have first := long hk st nc odd
  let P := fun j => 5 ≤ j ∧ j % 2 = 1 ∧ Occurs G S j
  let l := Nat.find (show ∃ j, P j from first)
  have p : P l := Nat.find_spec first
  obtain ⟨large,o,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have len : 2*k+3 ≤ l := by omega
    have minimal (j : ℕ) (hj : 9 ≤ j) (small : j < l) (jo : j % 2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min first small) ⟨by omega,jo,cy⟩
    have bad := seedBudget G (s:=9) (by decide) (by decide) (by omega) o
      (by omega) (strict_block G st) cycle minimal
    have sub : l ≤ #S := by
      obtain ⟨f,fi,fm,_⟩ := cycle
      have s : univ.image f ⊆ S := by
        intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
      simpa [card_image_of_injective _ fi] using card_le_card s
    have prod := Nat.mul_le_mul_left k (by omega : 21 ≤ l)
    omega
  obtain ⟨j,a,b,c,d,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  exact ⟨j,by omega,b,by omega,d,e⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem short (e : Least G S D r p v) (hk : 9 ≤ k) (hr : r ≤ 7)
    (sd : D ⊆ S) (count : #D+r = 2*k+1)
    (size : #S ≤ 4*k) (st : strict G k S) : p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 17 ≤ p := by omega
  let Q := (Icc 1 p).image v
  have qs : Q ⊆ S \ D := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact e.internal _ (mem_Icc.mp h).1 (mem_Icc.mp h).2
  have cq : #Q = p := by
    have inj : Set.InjOn v (Icc 1 p) := by
      intro i hi j hj eq
      exact e.inj _ _ ((mem_Icc.mp hi).2.trans (by omega))
        ((mem_Icc.mp hj).2.trans (by omega)) eq
    unfold Q;rw [card_image_of_injOn inj,Nat.card_Icc];omega
  have core : N G D (v 7) = ∅ := by
    ext x
    simp only [N,mem_filter,notMem_empty,iff_false]
    rintro ⟨xd,a⟩
    have f := firstContact e (by omega : r ≤ 7) (by omega) xd a
    have g := lastContact e (by omega : 2 ≤ 7) (by omega) xd a
    have := e.inj _ _ (by omega) (by omega) (f.symm.trans g)
    omega
  have path : N G Q (v 7) ⊆ {v 6,v 8} := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    obtain ⟨jl,ju⟩ := mem_Icc.mp hj
    have ne : 7 ≠ j := fun h => b.ne (congrArg v h)
    by_cases low : j+2 ≤ 7
    · exact (e.bypass (b:=0) jl (by omega) low (by decide)
        (by omega) (v 0) (fun _ => b.symm) (by simp)).elim
    by_cases high : 7+2 ≤ j
    · exact (e.bypass (b:=0) (by omega) ju high (by decide)
        (by omega) (v 0) (fun _ => b) (by simp)).elim
    rcases show j=6 ∨ j=8 by omega with rfl|rfl <;> simp
  have lo := strict_degree G st (v 7) (mem_sdiff.mp (e.internal 7 (by omega) (by omega))).1
  rw [split_d G sd,split_d G qs] at lo
  have outer : d G ((S \ D) \ Q) (v 7) ≤ 7 := by
    apply (card_le_card (filter_subset ..)).trans
    rw [card_sdiff_of_subset qs,card_sdiff_of_subset sd]; omega
  have two : d G Q (v 7) ≤ 2 := (card_le_card path).trans (by
    have := card_insert_le (v 6) {v 8}
    simp only [card_singleton] at this
    exact this)
  have zero : d G D (v 7) = 0 := by simp [d,core]
  omega

def w (k r : ℕ) := 4*(k-1-target r)
def alpha (k r : ℕ) := w k r + min (w k r) k
def testAt (k l r m t : ℕ) :=
  2*l*m + 8*(k+2*(k*t)) + 4*(w k r-min (w k r) k) <
    alpha k r*m + 8*need k l r
def table (k l r : ℕ) :=
  target r*6 < need k l r ∧
  testAt k l r 8 0 ∧ testAt k l r (4*k-l) 0

instance (k l r : ℕ) : Decidable (table k l r) := by unfold table testAt; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem verify : ∀ i : Fin 3, ∀ j : Fin 5, ∀ s : Fin 6,
    2*(9+i.val)+1 ≤ 13+2*j.val+(s.val+2) → 13+2*j.val < 2*(9+i.val) →
    table (9+i.val) (13+2*j.val) (s.val+2) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert (hk : 9 ≤ k) (up : k ≤ 11) (hl : 13 ≤ l) (odd : l % 2=1)
    (hu : l+1 ≤ 2*k) (lo : 2 ≤ r) (hi : r ≤ 7) (ld : 2*k+1 ≤ l+r) :
    table k l r := by
  have h := verify ⟨k-9,by omega⟩ ⟨(l-13)/2,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 9+(k-9)=k by omega,show 13+2*((l-13)/2)=l by omega,
    show r-2+2=r by omega] at h
  exact h ld (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem interpolate {m n : ℕ} (ma : 8 ≤ m) (mn : m ≤ n)
    (a : testAt k l r (8) t) (b : testAt k l r n t) : testAt k l r m t := by
  unfold testAt at *
  by_cases h : 2*l ≤ alpha k r
  · have p := Nat.mul_le_mul_right (m-8) h
    have g := Nat.mul_le_mul_left (2*l) ma
    have j := Nat.mul_le_mul_left (alpha k r) ma
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
  · have p := Nat.mul_le_mul_right (n-m) (show alpha k r ≤ 2*l by omega)
    have g := Nat.mul_le_mul_left (2*l) mn
    have j := Nat.mul_le_mul_left (alpha k r) mn
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem margin {m a h : ℕ} (hk : 9 ≤ k) (hi : r ≤ 7)
    (ma : 8 ≤ m) (mb : m+l ≤ 4*k)
    (half : 2*h ≤ m+4) (eq : a+h=m) (hcert : table k l r) :
    l*m + 4*k + 4*a + 4*(target r*a) <
      4*(k*a) + k*h + 4*need k l r := by
  obtain ⟨_,start,top⟩ := hcert
  have val := interpolate ma (by omega : m ≤ 4*k-l) start top
  let s := min (w k r) k
  have p := Nat.mul_le_mul_right (2*h) (show s ≤ k by unfold s;omega)
  have g := Nat.mul_le_mul_left (w k r - s) (show m ≤ 2*a+4 by omega)
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at g
  have j := Nat.mul_le_mul_right m (show s ≤ w k r by unfold s;omega)
  have q := Nat.mul_le_mul_right (2*a) (show s ≤ w k r by unfold s;omega)
  have z := congrArg (fun u => s*u) eq
  rw [Nat.mul_add] at z
  change 2*l*m+8*(k+2*(k*0))+4*(w k r-s) < (w k r+s)*m+8*need k l r at val
  rw [Nat.add_mul] at val
  rw [Nat.mul_left_comm,Nat.mul_left_comm k] at p
  rw [Nat.mul_left_comm,Nat.mul_left_comm s] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (w k r)] at q
  have e : w k r + 4*target r+4 = 4*k := by unfold w target;omega
  have e' := congrArg (fun u => u*a) e
  simp only [Nat.add_mul,Nat.mul_assoc] at e'
  rw [Nat.mul_assoc 2] at val
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem mixed (hk : 9 ≤ k) (low : 13 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ t) :
    let U := S \ C
    let H := U.filter fun x => (l+2)/3 < d G C x
    let L := U \ H
    4 * OddGeneral.contacts G C U + 4*edges G U + k*#H ≤
      4*edges G L + l*#U + 4*(k*#H + #L + k + k*t) := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  let R := retained G (d G C)
  let W := fun x => d G C x * (d R U x + 1)
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have eq (x : V) (a : 2 ≤ d G C x) : d G U x = d R U x := by
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have light (x : V) (hx : x ∈ L) :
      4*d G C x ≤ W x + 4 + 4*(if d G S x ≤ k then k else 0) := by
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have b : ¬(l+2)/3 < d G C x := fun h => out (mem_filter.mpr ⟨xu,h⟩)
    by_cases small : d G S x ≤ k
    · rw [if_pos small];omega
    rw [if_neg small]
    by_cases a : 2 ≤ d G C x
    · rw [split_d G sub] at small
      have big : 4 ≤ d R U x + 1 := by rw [← eq x a]; unfold U; omega
      have p := Nat.mul_le_mul_left (d G C x) big
      unfold W;omega
    omega
  have heavy (x : V) (hx : x ∈ H) :
      4*d G C x + 4*d G U x + k ≤ W x + 4*k + 4*(d G C x-k) := by
    have a := (mem_filter.mp hx).2
    have b : 4 ≤ d G C x := by omega
    unfold W
    rw [← eq x (by omega),Nat.mul_add,mul_one]
    have := Nat.mul_le_mul_right (d G U x) b
    omega
  have p := sum_le_sum light
  have q := sum_le_sum heavy
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p q
  have small : #(L.filter fun x => d G S x ≤ k) ≤ t :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have st := Nat.mul_le_mul_right k small
  rw [Nat.mul_comm t k] at st
  have budget : (∑ x ∈ L, W x) + ∑ x ∈ H, W x ≤ l*#U :=
    (sum_sdiff hs (f:=W)).le.trans (chargeAll G (by omega) hC sub cycle avoid)
  have hc : (∑ x ∈ H, (d G C x-k)) ≤ k := by
    by_cases high : ∃ x ∈ H, k < d G C x
    · obtain ⟨x,hx,h⟩ := high
      rw [sum_eq_single_of_mem x hx]
      · have b : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
        omega
      intro y hy ne
      have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne.symm
      omega
    push Not at high
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high _ hx))]
    omega
  have pe : edges G U ≤ edges G L + ∑ x ∈ H, d G U x := EvenCore.peel G hs
  have totals : (∑ x ∈ L, d G C x) + ∑ x ∈ H, d G C x = ∑ x ∈ U, d G C x := sum_sdiff hs
  change 4 * (∑ x ∈ U, d G C x) + 4*edges G U + k*#H ≤
    4*edges G L + l*#U + 4*(k*#H + #L + k + k*t)
  rw [Nat.mul_comm #H k] at q
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem exterior (hk : 9 ≤ k) (up : k ≤ 11) (lo : 2 ≤ r) (hi : r ≤ 7)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 4*k)
    (st : strict G k S)
    (hl : 13 ≤ l) (odd : l % 2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C)) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have tc := cert hk up hl odd hu lo hi dl
  by_cases small : #U < 8
  · have pay := tc.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 8-2 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  have a : 2 * #H ≤ #U + 4 := by
    let X := H.filter fun x => k < d G C x
    have small : #X ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨p,a⟩ := mem_filter.mp hx
      obtain ⟨q,b⟩ := mem_filter.mp hy
      by_contra ne
      have := pair_cap G (by omega) hC sub cycle avoid x (hs p) y (hs q) ne
      omega
    have qs : H \ X ⊆ U := sdiff_subset.trans hs
    have half := halfCount G (by omega) odd hu hC sub cycle avoid qs
      (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)
      (fun x hx => le_of_not_gt fun h => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
      (fun x hx => strict_degree G st x (mem_sdiff.mp (qs hx)).1)
    have sz : #(H \ X)+#X=#H := card_sdiff_add_card_eq_card (filter_subset ..)
    change 2 * #(H \ X) ≤ #U at half
    omega
  have weak : #(S.filter fun x => d G S x ≤ k) ≤ 0 := by
    rw [filter_eq_empty_iff.mpr (fun x hx => (strict_degree G st x hx).not_ge)]
    simp
  have d := mixed hk (by omega : 13 ≤ l) hu hC sub cycle avoid weak
  change 4 * OddGeneral.contacts G C U + 4*edges G U + k*#H ≤
    4*edges G L + l*#U + 4*(k*#H + #L + k + k*0) at d
  have num := margin hk hi (show 8 ≤ #U by omega) (by omega : #U+l ≤ 4*k)
    a parts tc
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  unfold U at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pan (hk : 9 ≤ k) (up : k ≤ 11) (size : 2*k+2 ≤ #S)
    (cap : #S ≤ 4*k) (st : strict G k S) (nc : NoCut G S)
    (o : OddBlock.OddIn G S) (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, ∃ C ⊆ S, 5 ≤ l ∧ l % 2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G S (l+2) ∧ edges G C + peelCost (min l (2*k-7)) ≤
        pairs (min l (2*k-7)) + peelCost l := by
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed hk cap st nc o avoid
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  refine ⟨l,C,sub,hl,odd,hu,hC,cycle,missing,?_⟩
  obtain ⟨D,dc,δ,dense⟩ := adaptive G C
  rw [hC] at dense
  have dl := (card_le_card dc).trans hC.le
  by_cases little : #D ≤ 2*k-7
  · have cost := price_mono (d:=#D) (n:=min l (2*k-7)) (by omega) (by omega)
    omega
  let r := 2*k+1-#D
  have count : #D+r = 2*k+1 := by unfold r;omega
  have lo : 2 ≤ r := by omega
  have rt : r ≤ 7 := by omega
  have card : #(S \ C)+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have aa := (demands G (strict_block G st) sub (by omega)).2
  have credit : k * #(S \ C) + need k l r ≤
      OddGeneral.contacts G C (S \ C) + edges G (S \ C) := by
    rw [← card,Nat.mul_add] at aa
    unfold need
    rw [show 2*k+1-r = #D by omega]
    have fee : peelCost l ≤ peelCost #D + k * (l-#D) := by
      suffices ∀ i : ℕ, #D ≤ i → i ≤ l → peelCost i ≤ peelCost #D + k*(i-#D)
        from this l dl le_rfl
      intro i le
      induction i, le using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        intro small
        have := ih (by omega)
        rw [peelCost,show i+1-#D = i-#D+1 by omega,Nat.mul_add,mul_one]
        omega
    have kd := Nat.mul_le_mul_left k dl
    rw [Nat.mul_sub] at fee
    have cost : pairs #D ≤ k * #D := by
      unfold pairs
      have b := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
      rw [Nat.mul_left_comm,Nat.mul_comm #D k] at b
      omega
    omega
  have sd := dc.trans sub
  obtain ⟨L,ls,pay⟩ := exterior hk up lo rt size cap st (by omega) odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have lenBound := short e hk rt sd count cap st
  have len : 2*k+1-p+p = 2*k+1 := by omega
  exfalso
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem contactCharge (hl : 5 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 2*k ≤ m) (um : #(S \ C) ≤ m) :
    OddGeneral.contacts G C (S \ C) ≤ shortfall G k (S \ C) + charge k l m := by
  let U := S \ C
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  have counts_le : counts G C U 0 + counts G C U 1 ≤ #U := by
    unfold counts
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    · rw [Finset.disjoint_left]
      intro x p q
      have v := (mem_filter.mp p).2
      have w := (mem_filter.mp q).2
      omega
  change #U ≤ m at um
  have pay := singleton (k:=k) hm (counts_le.trans um)
  have total := Nat.mul_le_mul_left l um
  by_cases lo : OddGeneral.contacts G C U ≤ shortfall G k U
  · exact lo.trans (Nat.le_add_right _ _)
  change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l m
  have bound : OddGeneral.contacts G C U - shortfall G k U ≤ charge k l m := by
    apply (Nat.le_div_iff_mul_le (show 0 < k+1 by omega)).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    have p := Nat.mul_le_mul_left (k+1) (le_of_not_ge lo)
    unfold U at *
    omega
  omega

def tight (k l : ℕ) :=
  let d := min l (2*k-7)
  pairs d + peelCost l + charge k l (4*k-l) ≤ peelCost d + k*l

instance (k l : ℕ) : Decidable (tight k l) := by unfold tight; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem tightTable : ∀ i : Fin 3, ∀ j : Fin 9,
    5+2*j.val < 2*(9+i.val) →
    tight (9+i.val) (5+2*j.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem tightCheck (hk : 9 ≤ k) (up : k ≤ 11)
    (hl : 5 ≤ l) (odd : l % 2=1) (hu : l+1 ≤ 2*k) : tight k l := by
  have h := tightTable ⟨k-9,by omega⟩ ⟨(l-5)/2,by omega⟩
  simp only [show 9+(k-9)=k by omega,show 5+2*((l-5)/2)=l by omega] at h
  exact h (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem low (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {k : ℕ}
    (hk : 9 ≤ k) (up : k ≤ 11) (size : #S ≤ 4*k)
    (avoid : ¬Occurs G S (2*k+1)) : edges G S ≤ k*#S := by
  obtain ⟨T,sub,st,best⟩ := optimize G S k
  have le := (card_le_card sub).trans size
  have no : ¬Occurs G T (2*k+1) := by
    rintro ⟨f,fi,fm,fe⟩
    exact avoid ⟨f,fi,fun i => sub (fm i),fe⟩
  have free : ¬OddIn G T := by
    intro h
    have ord := odd_size G h
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #T by omega)
    have pc : Piece G T T z := ⟨Subset.rfl,hz,fun _ _ _ _ g _ => g⟩
    have floor := size_avoid G (transfer G st pc) (by omega) (by omega) no
    obtain ⟨l,C,ct,hl,o,hu,hC,cycle,missing,dense⟩ :=
      pan hk up floor le st (nocut le st) h no
    have lim := tightCheck hk up hl o hu
    have um : #(T \ C) ≤ 4*k-l := by
      have a := card_sdiff_add_card_eq_card ct
      omega
    have pay := contactCharge hl hu hC ct cycle missing (by omega) um
    have d := (demands G (strict_block G st) ct (by omega)).1
    rw [hC] at d
    unfold tight at lim
    omega
  have p := mantel G free
  have q := Nat.mul_le_mul_right #T le
  rw [Nat.mul_assoc] at q
  omega

end Erdos556.OddTenBound
end
