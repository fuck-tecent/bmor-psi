import Conjectures.Erdos.P556.OddTolerance
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- NineAvailable
section
namespace Erdos556.Nine.Detour

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {P : List (Vertex 33)} {x y z t w : Vertex 33} {b : Bool}

def shore (S : Group) (L : Mask 33) (b : Bool) := S.filter (fun i => L i = b)
def active (c : Coloring 33) (g : Color) (B L : Mask 33) (P : List (Vertex 33)) (b : Bool) :=
  shore (positive c g P (exterior B P)) L b

def need (q : Nat) (b : Bool) := if b then Price.r q else Price.y q

namespace Seed

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem insertList (s : Seed c g B L R P x y)
    {i j : Fin P.length} (lt : i.val < j.val)
    {Q : List (Vertex 33)} (nd : Q.Nodup) (sub : ∀ u ∈ Q, u ∈ exterior B P)
    (len : Q.length + i.val = j.val + 1)
    (hd : Q.head? = some z) (tl : Q.getLast? = some w)
    (inside : Q.IsChain (fun a d => c.color a d = g))
    (a : i ∈ labels c g P z) (d : j ∈ labels c g P w) : False := by
  let A := P.take (i.val+1)
  let D := P.drop j.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have md : D ⊆ P := fun _ t => List.mem_of_mem_drop t
  have sep : ∀ v ∈ Q, v ∉ P := by
    intro v m n
    exact (Finset.mem_sdiff.mp (sub _ m)).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro v u r
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp u
    obtain ⟨l,hl,f⟩ := List.mem_iff_getElem.mp r
    unfold A at hk e
    unfold D at hl f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj s.nd).mp (e.trans f.symm)
    rw [List.length_take] at hk
    omega
  have na : A.Nodup := s.nd.sublist (List.take_sublist _ _)
  have nd' : D.Nodup := s.nd.sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get i) := by simp [A,List.getLast?_take]
  have fd : D.head? = some (P.get j) := by simp [D,List.head?_drop]
  have first : c.color (P.get i) z = g := (c.symmetric _ _).trans (Finset.mem_filter.mp a).2
  have last : c.color w (P.get j) = g := (Finset.mem_filter.mp d).2
  have join : (A ++ Q).IsChain (fun i j => c.color i j = g) :=
    List.isChain_append.mpr ⟨s.chain.take _,inside,by simpa [la,hd] using first⟩
  apply s.blocked
  refine ⟨(A ++ Q) ++ D,?_,?_,?_,?_,?_,?_⟩
  · apply (na.append nd (fun _ a m => sep _ m (ma a))).append nd'
    intro v h k
    rcases List.mem_append.mp h with t|t
    · exact dis t k
    · exact sep _ t (md k)
  · intro v h
    rcases List.mem_append.mp h with t|t
    · rcases List.mem_append.mp t with m|m
      · exact s.sub (ma m)
      · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (sub _ m)).1
    · exact s.sub (md t)
  · simp only [A,D,List.length_append,List.length_take,List.length_drop]
    omega
  · simp [List.head?_append,A,List.head?_take,s.head]
  · simp [List.getLast?_append,D,List.getLast?_drop,s.last,show ¬P.length ≤ j.val by omega]
  · exact List.isChain_append.mpr ⟨join,s.chain.drop _,
      by simpa [List.getLast?_append,tl,fd] using last⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem noOne (s : Seed c g B L R P x y)
    {i j : Fin P.length} (mz : z ∈ exterior B P) (mw : w ∈ exterior B P)
    (ne : z ≠ w) (e : c.color z w = g)
    (a : i ∈ labels c g P z) (d : j ∈ labels c g P w) :
    i.val+1 ≠ j.val := by
  intro eq
  exact s.insertList (by omega : i.val < j.val) (Q := [z,w]) (by simp [ne])
    (by simp [mz,mw]) (by simp; omega) rfl rfl (by simp [e]) a d

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sameTwo (s : Seed c g B L R P x y)
    {i j : Fin P.length} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (mw : w ∈ exterior B P) (tz : t ≠ z) (wz : w ≠ z) (u : c.color z t = g)
    (v : c.color z w = g) (a : i ∈ labels c g P t) (d : j ∈ labels c g P w)
    (gap : i.val+2 = j.val ∨ j.val+2 = i.val) : t = w := by
  by_contra ne
  have u' := (c.symmetric _ _).trans u
  have v' := (c.symmetric _ _).trans v
  rcases gap with e|e
  · exact s.insertList (by omega : i.val < j.val) (Q := [t,z,w])
      (by simp [tz,ne,wz.symm]) (by simp [mt,mz,mw]) (by simp; omega)
      rfl rfl (by simp [u',v]) a d
  · exact s.insertList (by omega : j.val < i.val) (Q := [w,z,t])
      (by simp [wz,Ne.symm ne,tz.symm]) (by simp [mt,mz,mw]) (by simp; omega)
      rfl rfl (by simp [v',u]) d a

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem atLabel (s : Seed c g B L R P x y) (i : Fin P.length) :
    L (P.get i) = true ↔ i.val % 2 = 0 := by
  obtain ⟨i,hi⟩ := i
  change L P[i] = true ↔ i % 2 = 0
  induction i with
  | zero =>
    have hd := s.head
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd,s.first]
    simp
  | succ i ih =>
    have e := s.acrossCore (s.sub (List.getElem_mem (by omega : i < P.length)))
      (s.sub (List.getElem_mem hi))
      (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj s.nd).mp eq))
      (List.isChain_iff_getElem.mp s.chain i hi)
    specialize ih (by omega)
    revert e ih
    cases L P[i] <;> cases L P[i+1] <;> simp <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shoreBound (s : Seed c g B L R P x y) (b : Bool) :
    (shore P.toFinset L b).card ≤ if b then Price.H P.length else Price.h P.length := by
  rw [←Finset.card_range (if b then Price.H P.length else Price.h P.length)]
  let i := fun z => P.idxOf z
  have data : ∀ z ∈ shore P.toFinset L b,
      i z < P.length ∧ P[i z]? = some z ∧ (b = true ↔ i z % 2 = 0) := by
    intro z mz
    obtain ⟨m,e⟩ := Finset.mem_filter.mp mz
    have lt := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp m)
    have t := List.getElem_idxOf lt
    have p := s.atLabel ⟨i z,lt⟩
    change L P[P.idxOf z] = true ↔ i z % 2 = 0 at p
    rw [t,e] at p
    exact ⟨lt,by unfold i; rw [List.getElem?_eq_getElem lt,t],p⟩
  apply Finset.card_le_card_of_injOn (fun z => i z/2)
  · intro z m
    obtain ⟨l,_,e⟩ := data _ m
    apply Finset.mem_range.mpr
    change i z/2 < _
    unfold Price.H Price.h
    split
    · omega
    · rename_i h
      have odd := e.not.mp h
      omega
  · intro z m w n eq
    obtain ⟨_,ez,hz⟩ := data _ m
    obtain ⟨_,ew,hw⟩ := data _ n
    change i z/2 = i w/2 at eq
    have same : i z = i w := by
      by_cases t : b = true
      · have a := hz.mp t; have d := hw.mp t; omega
      · have a := hz.not.mp t; have d := hw.not.mp t; omega
    rw [same,ew] at ez
    exact (Option.some.inj ez).symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem labelFloor (s : Seed c g B L R P x y)
    (i : Fin P.length) (side : L (P.get i) = !b) :
    need P.length b ≤ ((active c g B L P b).filter (fun t => i ∈ labels c g P t)).card := by
  let h := P.get i
  let e := fun z => L h ≠ L z ∧ c.color h z = g
  have bd := s.degreeSplit (s.sub (P.get_mem i))
  simp only [arc,Finset.sum_boole,Nat.cast_id] at bd
  have sub : P.toFinset.filter e ⊆ shore P.toFinset L b := by
    intro z m
    obtain ⟨p,t,_⟩ := Finset.mem_filter.mp m
    refine Finset.mem_filter.mpr ⟨p,?_⟩
    change L (P.get i) ≠ L z at t
    rw [side] at t
    revert t
    cases b <;> cases L z <;> simp
  have out : (exterior B P).filter e ⊆
      (active c g B L P b).filter (fun t => i ∈ labels c g P t) := by
    intro z m
    obtain ⟨p,t,w⟩ := Finset.mem_filter.mp m
    have l : i ∈ labels c g P z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(c.symmetric _ _).trans w⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨p,Finset.card_pos.mpr ⟨i,l⟩⟩,?_⟩,l⟩
    change L (P.get i) ≠ L z at t
    rw [side] at t
    revert t
    cases b <;> cases L z <;> simp
  have a := (Finset.card_le_card sub).trans (s.shoreBound b)
  have d := Finset.card_le_card out
  change 5 ≤ ((exterior B P).filter e).card + (P.toFinset.filter e).card at bd
  apply le_trans _ d
  unfold need Price.r Price.y
  split_ifs at * <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem activeFloor (s : Seed c g B L R P x y) (b : Bool) :
    need P.length b ≤ (active c g B L P b).card := by
  have lo := s.low
  let i : Fin P.length := ⟨if b then 1 else 0,by split <;> omega⟩
  have t := s.atLabel i
  have side : L (P.get i) = !b := by
    revert t
    cases h : L (P.get i) <;> cases e : b <;> simp [i,e]
  exact (s.labelFloor i side).trans (Finset.card_filter_le _ _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem activeLabel (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = b)
    {i : Fin P.length} (a : i ∈ labels c g P z) : L (P.get i) = !b := by
  obtain ⟨m,o⟩ := Finset.mem_sdiff.mp mz
  have ne : z ≠ P.get i := fun e => o (List.mem_toFinset.mpr (e.symm ▸ P.get_mem i))
  have h := s.acrossCore (List.mem_toFinset.mp m) (s.sub (P.get_mem i)) ne
    (Finset.mem_filter.mp a).2
  exact (Bool.eq_not_of_ne (Ne.symm h)).trans (by rw [lz])

private def seen (c : Coloring 33) (g : Color) (B L : Mask 33)
    (P : List (Vertex 33)) (z : Vertex 33) (b : Bool) :=
  (active c g B L P b).filter (fun t => c.color z t = g)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem supply (s : Seed c g B L R P x y)
    (aboveLimit : (active c g B L P b).card < (seen c g B L P z b).card + need P.length b)
    (i : Fin P.length) (l : L (P.get i) = !b) :
    ∃ t ∈ seen c g B L P z b, i ∈ labels c g P t := by
  let A := active c g B L P b
  let V := seen c g B L P z b
  let X := A.filter (fun t => i ∈ labels c g P t)
  have le : V ⊆ A := Finset.filter_subset _ _
  have eq := Finset.card_sdiff_add_card_eq_card le
  by_contra! bad
  have sub : X ⊆ A \ V := by
    intro t m
    obtain ⟨a,k⟩ := Finset.mem_filter.mp m
    exact Finset.mem_sdiff.mpr ⟨a,fun e => bad t e k⟩
  have f := (s.labelFloor _ l).trans (Finset.card_le_card sub)
  change A.card < V.card + need P.length b at aboveLimit
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem witness (m : t ∈ seen c g B L P z b) (lz : L z = !b) :
    t ∈ exterior B P ∧ L t = b ∧ c.color z t = g ∧ t ≠ z ∧ 0 < count c g P t := by
  obtain ⟨u,e⟩ := Finset.mem_filter.mp m
  obtain ⟨v,k⟩ := Finset.mem_filter.mp u
  obtain ⟨p,n⟩ := Finset.mem_filter.mp v
  refine ⟨p,k,e,?_,n⟩
  rintro rfl
  rw [k] at lz
  cases b <;> simp at lz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem blockPositive (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = !b)
    (aboveLimit : (active c g B L P b).card < (seen c g B L P z b).card + need P.length b)
    (pos : 0 < count c g P z) : False := by
  obtain ⟨i,t⟩ := Finset.card_pos.mp pos
  have p := s.activeLabel mz lz t
  rw [Bool.not_not] at p
  have low := s.low
  let j : Fin P.length := ⟨if i.val+1 < P.length then i.val+1 else i.val-1,
    by split <;> omega⟩
  have step : i.val+1 = j.val ∨ j.val+1 = i.val := by unfold j; split <;> simp; omega
  have l : L (P.get j) = !b := by
    have a := s.atLabel i
    have d := s.atLabel j
    rw [p] at a
    revert a d
    cases b <;> cases L (P.get j) <;> simp <;> omega
  obtain ⟨w,m,h⟩ := s.supply aboveLimit j l
  obtain ⟨mw,_,e,ne,_⟩ := witness m lz
  rcases step with k|k
  · exact s.noOne mz mw ne.symm e t h k
  · exact s.noOne mw mz ne ((c.symmetric _ _).trans e) h t k

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem unique (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = !b)
    (aboveLimit : (active c g B L P b).card < (seen c g B L P z b).card + need P.length b) :
    (seen c g B L P z b).card ≤ 1 := by
  have lo := s.low
  have hi := s.high
  let i : Fin P.length := ⟨if b then 1 else 0,by split <;> omega⟩
  let j : Fin P.length := ⟨i.val+2,by unfold i; split <;> simp <;> omega⟩
  have il : L (P.get i) = !b := by
    have t := s.atLabel i
    revert t
    cases L (P.get i) <;> cases e : b <;> simp [i,e]
  have jl : L (P.get j) = !b := by
    have t := s.atLabel j
    revert t
    cases L (P.get j) <;> cases e : b <;> simp [j,i,e]
  obtain ⟨a,ma,aa⟩ := s.supply aboveLimit i il
  obtain ⟨d,md,dd⟩ := s.supply aboveLimit j jl
  obtain ⟨oa,_,ea,na,_⟩ := witness ma lz
  obtain ⟨od,_,ed,nd,_⟩ := witness md lz
  have ad := s.sameTwo mz oa od na nd ea ed aa dd (.inl rfl)
  have eq : ∀ t ∈ seen c g B L P z b, t = d := by
    intro t m
    obtain ⟨o,k,e,n,pos⟩ := witness m lz
    obtain ⟨u,mm⟩ := Finset.card_pos.mp pos
    have p := s.activeLabel o k mm
    have ru := s.atLabel u
    rw [p] at ru
    have pat : u.val = i.val ∨ u.val = j.val ∨ u.val = j.val+2 := by
      unfold j i
      revert ru
      cases b <;> simp <;> omega
    rcases pat with r|r|r
    · exact s.sameTwo mz o od n nd e ed mm dd (.inl (by rw [r]))
    · rw [←ad]
      exact s.sameTwo mz o oa n na e ea mm aa (.inr (by rw [r]))
    · exact s.sameTwo mz o od n nd e ed mm dd (.inr r.symm)
  exact Finset.card_le_one.mpr (fun _ m _ n => (eq _ m).trans (eq _ n).symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem unavailable (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) (lz : L z = !b) :
    let X := (active c g B L P b).card
    let k := need P.length b
    let hits := ∑ w ∈ active c g B L P b, arc c g L z w
    hits ≤ X - min k (X-1) ∧ (0 < count c g P z → hits ≤ X-k) := by
  intro X k hits
  have le : hits ≤ (seen c g B L P z b).card := by
    unfold hits
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    apply Finset.card_le_card
    intro w m
    obtain ⟨u,_,t⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨u,t⟩
  by_cases aboveLimit : X < (seen c g B L P z b).card + k
  · have unique := s.unique mz lz aboveLimit
    have low : 1 ≤ X := by
      have f := s.activeFloor b
      have high := s.high
      unfold need Price.r Price.y Price.h Price.H at f
      unfold X
      split at f <;> omega
    exact ⟨by omega,fun pos => False.elim (s.blockPositive mz lz aboveLimit pos)⟩
  · omega

end Seed

def cold (c : Coloring 33) (g : Color) (B L : Mask 33) (P : List (Vertex 33)) (b : Bool) :=
  shore ((exterior B P).filter (fun z => ¬0 < count c g P z)) L b

namespace Seed

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem between (s : Seed c g B L R P x y) (b : Bool) :
    let F := active c g B L P
    links c g L (F (!b)) (F b) ≤ (F (!b)).card * ((F b).card - need P.length b) := by
  intro F
  unfold links
  rw [←smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := Finset.mem_filter.mp m
  obtain ⟨mz,p⟩ := Finset.mem_filter.mp a
  exact (s.unavailable mz l).2 p

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem fringe (s : Seed c g B L R P x y) (b : Bool) :
    let X := active c g B L P b
    let Z := cold c g B L P (!b)
    links c g L Z X ≤ Z.card * (X.card - min (need P.length b) (X.card-1)) := by
  intro X Z
  unfold links
  rw [←smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := Finset.mem_filter.mp m
  exact (s.unavailable (Finset.mem_filter.mp a).1 l).1

end Seed

def restrict (S : Group) : Mask 33 := fun i => decide (i ∈ S)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem vertsRestrict (S : Group) : (verts (restrict S)).toFinset = S := by
  ext i; simp [restrict]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sizeRestrict (S : Group) : size (restrict S) = S.card := by
  rw [←verts_length,←List.toFinset_card_of_nodup (distinctVerts _),vertsRestrict]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem splitShore (S : Group) (L : Mask 33) :
    Disjoint (shore S L true) (shore S L false) ∧ shore S L true ∪ shore S L false = S := by
  constructor
  · simp [Finset.disjoint_left,shore]; aesop
  · ext i
    cases v : L i <;> simp [shore,v]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem linksAdd (c : Coloring 33) (g : Color) (L : Mask 33) {U V : Group}
    (ap : Disjoint U V) (W : Group) :
    links c g L (U ∪ V) W = links c g L U W + links c g L V W :=
  Finset.sum_union ap

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem linksSplit (c : Coloring 33) (g : Color) (L : Mask 33) {U V : Group}
    (ap : Disjoint U V) :
    links c g L (U ∪ V) (U ∪ V) =
    links c g L U U + links c g L V V + 2*links c g L U V := by
  rw [linksAdd _ _ _ ap,linksSym _ _ _ U (U ∪ V),linksSym _ _ _ V (U ∪ V),
    linksAdd _ _ _ ap,linksAdd _ _ _ ap,linksSym _ _ _ V U]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem acrossSum (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) :
    links c g L U U = 2*links c g L (shore U L true) (shore U L false) := by
  have no (b : Bool) : links c g L (shore U L b) (shore U L b) = 0 := by
    apply Finset.sum_eq_zero
    intro z m
    apply Finset.sum_eq_zero
    intro w n
    simp [arc,(Finset.mem_filter.mp m).2,(Finset.mem_filter.mp n).2]
  obtain ⟨ap,e⟩ := splitShore U L
  have k := linksSplit c g L ap
  rwa [e,no,no,Nat.zero_add] at k

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem linkCap (c : Coloring 33) (g : Color) (L : Mask 33) (U V : Group) :
    links c g L U V ≤ U.card * V.card := by
  rw [←smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  simp only [arc,Finset.sum_boole,Nat.cast_id]
  exact Finset.card_filter_le _ _

namespace Seed

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cutLinks (s : Seed c g B L R P x y)
    {U V : Group} (ap : Disjoint U V) (us : U ⊆ (verts B).toFinset)
    (vs : V ⊆ (verts B).toFinset) :
    cut c g (restrict U) (restrict V) = links c g L U V := by
  have apart : Apart (restrict U) (restrict V) := by
    intro i m
    exact decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  rw [cutSum _ _ apart,←List.sum_toFinset _ (distinctVerts _),vertsRestrict]
  apply Finset.sum_congr rfl
  intro i hi
  unfold contacts
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((distinctVerts _).filter _),
    List.toFinset_filter,vertsRestrict]
  simp only [arc,Finset.sum_boole,Nat.cast_id,decide_eq_true_eq]
  congr 1
  ext j
  simp only [Finset.mem_filter]
  exact ⟨fun m => ⟨m.1,s.acrossCore (List.mem_toFinset.mp (us hi))
    (List.mem_toFinset.mp (vs m.1)) (fun e => Finset.disjoint_left.mp ap hi (e.symm ▸ m.1)) m.2,m.2⟩,
    fun m => ⟨m.1,m.2.2⟩⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem induced (s : Seed c g B L R P x y) {U : Group} (sub : U ⊆ (verts B).toFinset) :
    e c g (restrict U) = links c g L (shore U L true) (shore U L false) := by
  have free (b : Bool) : Free c g (verts (restrict (shore U L b))) := by
    intro i m j n ne link
    simp [restrict,shore] at m n
    exact s.acrossCore (List.mem_toFinset.mp (sub m.1)) (List.mem_toFinset.mp (sub n.1))
      ne link (m.2.trans n.2.symm)
  obtain ⟨ap,un⟩ := splitShore U L
  have apart : Apart (restrict (shore U L true)) (restrict (shore U L false)) :=
    fun _ m => decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  have eq : join (restrict (shore U L true)) (restrict (shore U L false)) = restrict U := by
    funext i
    cases p : L i <;> simp [join,restrict,shore,p]
  have k := e_join c g apart
  rw [eq,freeEdges (free true),freeEdges (free false),Nat.zero_add] at k
  exact k.trans (s.cutLinks ap ((Finset.filter_subset _ _).trans sub)
    ((Finset.filter_subset _ _).trans sub))

end Seed

namespace Seed

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem coreEdges (s : Seed c g B L R P x y) :
    let U := exterior B P
    let A := ∑ i ∈ U, count c g P i
    P.length + U.card = size B ∧ Price.T P.length ≤ A ∧
    4*U.card + Price.T P.length ≤ A + links c g L (shore U L true) (shore U L false) := by
  intro U A
  let W := P.toFinset
  have sub : W ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (s.sub (List.mem_toFinset.mp m))
  have us : U ⊆ (verts B).toFinset := Finset.sdiff_subset
  have ap : Disjoint U W := Finset.sdiff_disjoint
  have sep : Apart (restrict U) (restrict W) := fun _ m =>
    decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  have eq : join (restrict U) (restrict W) = B := by
    funext i
    cases h : B i <;> by_cases m : i ∈ P
    · exact False.elim (Bool.false_ne_true (h.symm.trans (mem_verts.mp (s.sub m))))
    all_goals simp [join,restrict,U,W,exterior,h,m]
  have len : size (restrict W) = P.length := (sizeRestrict _).trans
    (List.toFinset_card_of_nodup s.nd)
  have sizeEq := size_join sep
  rw [eq,len,sizeRestrict] at sizeEq
  have cap : e c g (restrict W) ≤ Price.h P.length * Price.H P.length := by
    rw [s.induced sub,linksSym]
    exact (linkCap _ _ _ _ _).trans (Nat.mul_le_mul (s.shoreBound false) (s.shoreBound true))
  have cutEq : cut c g (restrict U) (restrict W) = A := by
    rw [s.cutLinks ap us sub]
    apply Finset.sum_congr rfl
    intro i m
    rw [pathCount c g i s.nd]
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,
      fun p => ⟨p.1,s.acrossCore (List.mem_toFinset.mp (us m)) (List.mem_toFinset.mp (sub p.1))
        (fun t => Finset.disjoint_left.mp ap m (t.symm ▸ p.1)) p.2,p.2⟩⟩
  have lo := s.low
  have high := s.high
  have opt := s.core.opt
  rw [←eq] at opt
  have deleted := bip_deletion opt sep (by omega)
  rw [len,cutEq] at deleted
  have total := e_join c g sep
  rw [eq,s.induced us,cutEq] at total
  have gain := s.core.strict (by omega)
  have small : Price.h P.length * Price.H P.length ≤ 4*P.length := by
    apply le_trans (Nat.mul_le_mul_right _ (show Price.h P.length ≤ 4 by unfold Price.h; omega))
    exact Nat.mul_le_mul_left _ (by unfold Price.H; omega)
  unfold Price.T
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem activeCap (s : Seed c g B L R P x y) :
    (∑ i ∈ exterior B P, count c g P i) ≤
    Price.h P.length*(active c g B L P true).card +
    Price.H P.length*(active c g B L P false).card := by
  let U := exterior B P
  let V := positive c g P U
  have eq : (∑ i ∈ V, count c g P i) = ∑ i ∈ U, count c g P i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z m n
    exact Nat.eq_zero_of_not_pos (fun t => n (Finset.mem_filter.mpr ⟨m,t⟩))
  obtain ⟨ap,u⟩ := splitShore V L
  rw [←eq,←u,Finset.sum_union ap]
  have bd (b : Bool) : (∑ i ∈ shore V L b, count c g P i) ≤
      (if b then Price.h P.length else Price.H P.length)*(shore V L b).card := by
    rw [Nat.mul_comm,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i m
    obtain ⟨t,k⟩ := Finset.mem_filter.mp m
    have v := s.countBound (Finset.mem_filter.mp t).1
    rw [threshold,k] at v
    exact v
  exact Nat.add_le_add (bd true) (bd false)

end Seed

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem partition (c : Coloring 33) (g : Color) (B L : Mask 33)
    (P : List (Vertex 33)) (b : Bool) :
    Disjoint (active c g B L P b) (cold c g B L P b) ∧
    active c g B L P b ∪ cold c g B L P b = shore (exterior B P) L b := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i m n
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp n).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2
  · ext i
    by_cases h : 0 < count c g P i <;> simp [cold,active,positive,shore,h] <;> grind

namespace Seed

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem extendsTwo (s : Seed c g B L R P x y)
    (lo : 17 ≤ size B) (hi : size B ≤ 26) : False := by
  let U := exterior B P
  let V := positive c g P U
  let X := active c g B L P true
  let Y := active c g B L P false
  let D := cold c g B L P true
  let F := cold c g B L P false
  let Z := links c g L D F + links c g L D Y + links c g L F X
  let E := links c g L X Y
  let A := ∑ i ∈ U, count c g P i
  obtain ⟨dx,l⟩ : Disjoint X D ∧ X ∪ D = shore U L true := partition _ _ _ _ _ _
  obtain ⟨fy,r⟩ : Disjoint Y F ∧ Y ∪ F = shore U L false := partition _ _ _ _ _ _
  have parts : U.card = X.card + D.card + Y.card + F.card := by
    obtain ⟨ap,eq⟩ := splitShore U L
    have len := Finset.card_union_of_disjoint ap
    rw [eq,←l,←r,Finset.card_union_of_disjoint dx,Finset.card_union_of_disjoint fy] at len
    omega
  have ed : links c g L (shore U L true) (shore U L false) = E + Z := by
    rw [←l,←r,linksAdd _ _ _ dx,linksSym _ _ _ X (Y ∪ F),linksSym _ _ _ D (Y ∪ F),
      linksAdd _ _ _ fy,linksAdd _ _ _ fy,linksSym _ _ _ Y X,linksSym _ _ _ Y D,
      linksSym _ _ _ F D]
    unfold E Z
    omega
  obtain ⟨len,floor,total⟩ := s.coreEdges
  change P.length + U.card = size B at len
  change 4*U.card + Price.T P.length ≤ A + links c g L (shore U L true) (shore U L false) at total
  rw [ed,←Nat.add_assoc] at total
  apply Price.impossible (A := A) s.low s.high (by omega) (by omega) parts
    (s.activeFloor true) (s.activeFloor false) floor s.activeCap total
  · apply le_min
    · exact s.between false
    · rw [show E = links c g L Y X from linksSym _ _ _ _ _]
      exact s.between true
  · have d : links c g L D Y ≤ D.card*(Y.card-Price.my P.length Y.card) := s.fringe false
    have f : links c g L F X ≤ (X.card-Price.mx P.length X.card)*F.card := by
      rw [Nat.mul_comm]
      exact s.fringe true
    exact Nat.add_le_add (Nat.add_le_add (linkCap _ _ _ _ _) d) f
  · have w : 6*A + links c g L V V ≤ 2*((Price.H P.length-1)*U.card) + 6*V.card :=
      s.totalContact
    have de : links c g L V V = 2*E := acrossSum c g L V
    have pv : V.card = X.card + Y.card := by
      obtain ⟨ap,eq⟩ := splitShore V L
      exact (congrArg Finset.card eq.symm).trans (Finset.card_union_of_disjoint ap)
    rw [de,pv] at w
    omega

end Seed

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem extendPath (s : Setup c g B L R) (lo : 17 ≤ size B) (hi : size B ≤ 26)
    (first : x ∈ verts L) {q : Nat} (low : 4 ≤ q) (high : q ≤ 6)
    (p : PathOn c g B x y q) : PathOn c g B x y (q+2) := by
  obtain ⟨P,nd,sub,rfl,hd,tl,ch⟩ := p
  by_contra no
  exact Seed.extendsTwo ⟨s,mem_verts.mp first,nd,sub,hd,tl,ch,low,high,no⟩ lo hi

end Erdos556.Nine.Detour
end

-- OddSmall
section
namespace Erdos556.OddSmall
open Finset SimpleGraph Six Levels EvenCore OddGeneral OddLong OddBlock
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C H : Finset V} {k n l t : ℕ}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem terminal15 (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ 15) ≤ 1) :
    ∃ n : Nat, ∃ p : Nat → V, 0 < n ∧
      (∀ i, i < n → p i ∈ S) ∧
      (∀ i j, i < n → j < n → p i = p j → i = j) ∧
      (∀ i, i+1 < n → G.Adj (p i) (p (i+1))) ∧
      16 ≤ #((range n).filter fun i => G.Adj (p 0) (p i)) := by
  classical
  let ok := fun L : List V => L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S
  have bound (L : List V) (h : ok L) : L.length ≤ #S := by
    rw [← List.toFinset_card_of_nodup h.1]
    exact card_le_card fun x hx => h.2.2 _ (List.mem_toFinset.mp hx)
  obtain ⟨x,xs,xh⟩ := exists_mem_notMem_of_card_lt_card (show
    #(S.filter fun x => d G S x ≤ 15) < #S by omega)
  have dx : 15 < d G S x := lt_of_not_ge fun e => xh (mem_filter.mpr ⟨xs,e⟩)
  obtain ⟨y,h⟩ := card_pos.mp (show 0 < #(N G S x) by change 0 < d G S x;omega)
  obtain ⟨ys,xy⟩ := mem_filter.mp h
  have small : ok [x,y] := ⟨by simp [xy.ne],by simp [xy],by simp [xs,ys]⟩
  let P := fun j : Nat => ∃ L, ok L ∧ L.length = j
  obtain ⟨m,hm,hmx⟩ := exists_max_image ((range (#S+1)).filter P) id
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),[x,y],small,rfl⟩⟩
  have best (L : List V) (h : ok L) : L.length ≤ m :=
    hmx _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound L h)),L,h,rfl⟩)
  have m2 : 2 ≤ m := best _ small
  obtain ⟨L,ol,len⟩ := (mem_filter.mp hm).2
  have nz : L ≠ [] := by intro e;rw [e] at len;simp at len;omega
  obtain ⟨a,r,good,eq,deg⟩ : ∃ a r, ok (a::r) ∧ (a::r).length=m ∧ 16 ≤ d G S a := by
    by_cases hd : 16 ≤ d G S (L.head nz)
    · exact ⟨_,L.tail,by rwa [List.cons_head_tail],by rwa [List.cons_head_tail],hd⟩
    have endhigh : 16 ≤ d G S (L.getLast nz) := by
      by_contra he
      have e := card_le_one.mp low _ (mem_filter.mpr ⟨ol.2.2 _ (List.head_mem nz),
        (by omega : d G S (L.head nz) ≤ 15)⟩) _ (mem_filter.mpr
          ⟨ol.2.2 _ (List.getLast_mem nz),by omega⟩)
      rw [List.head_eq_getElem,List.getLast_eq_getElem] at e
      have := ol.1.getElem_inj_iff.mp e
      omega
    have or : ok L.reverse :=
      ⟨List.nodup_reverse.mpr ol.1,List.isChain_reverse.mpr (ol.2.1.imp fun _ _ e => e.symm),
        fun _ h => ol.2.2 _ (List.mem_reverse.mp h)⟩
    obtain ⟨t,et⟩ := List.head?_eq_some_iff.mp (show L.reverse.head? = some (L.getLast nz) by
      rw [List.head?_reverse,List.getLast?_eq_getLast_of_ne_nil nz])
    exact ⟨_,t,et ▸ or,by rw [← et,List.length_reverse,len],endhigh⟩
  let p := fun i : Nat => (a::r)[i]?.getD a
  have atI (i : Nat) (hi : i < m) : p i = (a::r)[i]'(by omega) := by
    simp [p,List.getElem?_eq_getElem (show i < (a::r).length by omega)]
  have z : p 0 = a := rfl
  refine ⟨m,p,by omega,?_,?_,?_,?_⟩
  · intro i hi; rw [atI i hi]; exact good.2.2 _ (List.getElem_mem _)
  · intro i j hi hj e; rw [atI i hi,atI j hj] at e; exact good.1.getElem_inj_iff.mp e
  · intro i hi; rw [atI i (by omega),atI _ hi]; exact good.2.1.getElem _ (by omega)
  · have sub : N G S a ⊆ ((range m).filter fun i => G.Adj (p 0) (p i)).image p := by
      intro b hb
      obtain ⟨bs,ab⟩ := mem_filter.mp hb
      have bm : b ∈ a :: r := by
        by_contra no
        have hh := best (b::a::r) ⟨List.nodup_cons.mpr ⟨no,good.1⟩,
          List.IsChain.cons_cons ab.symm good.2.1,by
            intro t ht
            rcases List.mem_cons.mp ht with rfl|ht
            · exact bs
            · exact good.2.2 _ ht⟩
        rw [List.length_cons,eq] at hh;omega
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp bm
      have im : i < m := by omega
      have ep : p i = b := (atI i im).trans e
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr im,by rwa [ep,z]⟩,ep⟩
    exact deg.trans ((card_le_card sub).trans card_image_le)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem long15 (hk : 15 ≤ k) (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S) : LongOdd G S := by
  have size := odd_size G odd
  have b : #(S.filter fun x => d G S x ≤ 15) ≤ 1 :=
    le_trans (card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (mem_filter.mp hx).2.trans hk⟩) low
  by_contra miss
  obtain ⟨n,p,_,mem,inj,step,many⟩ := terminal15 G (by omega) b
  let I := (range n).filter fun i => G.Adj (p 0) (p i)
  have d1 : 1 < n := by
    have e : #I ≤ n := (card_filter_le ..).trans (card_range n).le
    change 16 ≤ #I at many
    omega
  have pos (i) (hi : i ∈ I) : 0 < i := by
    by_contra! h
    have adj := (mem_filter.mp hi).2
    exact adj.ne (congrArg p (by omega : 0=i))
  have bound (i) (hi : i ∈ I) : (i % 2=0 → i ≤ 14) ∧ (i % 2=1 → i ≤ 29) := by
    by_cases h : i ≤ 1
    · omega
    obtain ⟨r,a⟩ := mem_filter.mp hi
    have cyc := chord G mem inj step le_rfl (by omega : 1 < i) (mem_range.mp r) (step 0 d1) a
    constructor
    · intro e
      by_contra hh
      exact miss ⟨_,by omega,by omega,cyc⟩
    intro e
    by_contra hh
    have : NeZero (i-1+2) := ⟨by omega⟩
    exact miss (force G (by omega) (by omega) cyc odd nc)
  let f := fun i : ℕ => if i % 2 = 0 then i+15 else i
  have sep (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (diff : i+15=j) : False := by
    have cyc := chord G mem inj step (pos i hi) (by omega : i < j)
      (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact miss ⟨_,by omega,by omega,cyc⟩
  have distinct : Set.InjOn f I := by
    intro i hi j hj eq
    unfold f at eq
    split_ifs at eq
    · omega
    · exact False.elim (sep i j hi hj eq)
    · exact False.elim (sep j i hj hi eq.symm)
    · exact eq
  let J := (range 30).filter fun i => i % 2 = 1
  have small : #J = 15 := by decide +kernel
  have sub : I.image f ⊆ J := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := bound i hi
    simp only [J,mem_filter,mem_range,f]
    split <;> omega
  have val := card_le_card sub
  rw [small,card_image_of_injOn distinct] at val
  exact (show 16 ≤ #I from many).not_gt (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pick {P : Finset ℕ} {a : ℕ} (le : a+1 ≤ #P) :
    ∃ i ∈ P, ∃ Q ⊆ P, a ≤ #Q ∧ ∀ j ∈ Q, i < j := by
  have ne := card_pos.mp (show 0 < #P by omega)
  let i := P.min' ne
  have hi : i ∈ P := min'_mem P ne
  refine ⟨i,hi,P.erase i,erase_subset ..,by rw [card_erase_of_mem hi];omega,?_⟩
  intro j hj
  obtain ⟨x,y⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (min'_le P j y) (Ne.symm x)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem six {P : Finset ℕ} (hl : 35 ≤ l) (odd : l % 2=1) (sub : P ⊆ range l)
    (gap : ∀ i ∈ P, ∀ j ∈ P, i < j →
      (2 ≤ j-i → l-15 < 2*(j-i)) ∧ (2 ≤ l-(j-i) → l-15 < 2*(l-(j-i)))) :
    Finset.card P ≤ 5 := by
  by_contra! big
  obtain ⟨a,ha,A,ap,na,ua⟩ := pick (a:=5) big
  obtain ⟨b,hb,B,ba,nb,ub⟩ := pick (a:=4) na
  obtain ⟨c,hc,C,cb,nc,uc⟩ := pick (a:=3) nb
  obtain ⟨d,hd,D,dc,nd,ud⟩ := pick (a:=2) nc
  obtain ⟨e,he,E,ed,ne,ue⟩ := pick (a:=1) nd
  obtain ⟨f,hf⟩ := card_pos.mp ne
  have ab := ua _ hb
  have bc := ub _ hc
  have cd := uc _ hd
  have de := ud _ he
  have ef := ue _ hf
  have bp := ap hb
  have cp := ap (ba hc)
  have dp := ap (ba (cb hd))
  have ep := ap (ba (cb (dc he)))
  have fp := ap (ba (cb (dc (ed hf))))
  have fl := mem_range.mp (sub fp)
  have step (i j h : ℕ) (hi : i ∈ P) (hj : j ∈ P) (hh : h ∈ P)
      (a : i < j) (b : j < h) : l-11 ≤ 2*(h-i) := by
    have t := (gap _ hi _ hj a).1
    have u := (gap _ hj _ hh b).1
    have v := (gap _ hi _ hh (by omega)).1 (by omega)
    omega
  have left := step a b c ha bp cp ab bc
  have mid := step c d e cp dp ep cd de
  have right : l-11 ≤ 2*(l-(e-a)) := by
    have t := (gap _ ep _ fp ef).1
    have u := (gap _ ha _ fp (by omega)).2
    have v := (gap _ ha _ ep (by omega)).2 (by omega)
    omega
  omega

section Chord
variable [NeZero l] {f : Fin l → V}

omit [NeZero l] [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem splice {p : ℕ → V} {d j : ℕ}
    (mem : ∀ i, p i ∈ S) (inj : ∀ i h, i < l → h < l → p i = p h → i = h)
    (edge : ∀ i, G.Adj (p i) (p (i+1))) (wrap : p l = p 0)
    (hl : 35 ≤ l) (odd : l % 2=1)
    (hd : 2 ≤ d) (du : d ≤ 14) (hj : 2 ≤ j) (ju : 2*j ≤ l-15)
    (x : G.Adj (p 0) (p d)) (y : G.Adj (p j) (p (j+d)))
    (minimal : ∀ q, 17 ≤ q → q < l → q % 2=1 → ¬Occurs G S q) : False := by
  let a := min j d
  let b := max j d
  let m := l-2*a+2
  let r := b-a+1
  have geom : 2 ≤ a ∧ 1 ≤ r ∧ r+1 < m ∧ m < l ∧ 17 ≤ m ∧ m % 2=1 ∧
      j+d = r+1+2*a-2 ∧ ((j ≤ d ∧ a=j ∧ b=d) ∨ (d < j ∧ a=d ∧ b=j)) := by
    unfold m r a b;omega
  let u := fun i : ℕ => if i = 0 then 0 else if i ≤ r then
    (if j ≤ d then d+1-i else i+d-1) else i+2*a-2
  have bounds (i : ℕ) (hi : i < m) :
      (i = 0 ∧ u i = 0) ∨
      (1 ≤ i ∧ i ≤ r ∧ a ≤ u i ∧ u i ≤ b ∧
        ((j ≤ d ∧ u i = d+1-i) ∨ (d < j ∧ u i = i+d-1))) ∨
      (r < i ∧ j+d ≤ u i ∧ u i = i+2*a-2 ∧ u i < l) := by
    unfold r m at *
    unfold u r
    split_ifs <;> omega
  apply minimal m (by omega) (by omega) (by omega)
  refine occurs_nat G (w:=fun i => p (u i)) (fun _ _ => mem _) ?_ ?_ ?_
  · intro i h hi hh eq
    have one := bounds i hi
    have two := bounds h hh
    have := inj _ _ (by omega) (by omega) eq
    omega
  · intro i hi
    have cur := bounds i (by omega)
    have suc := bounds (i+1) hi
    by_cases z : i = 0
    · rw [show u i=0 by omega, show u (i+1)=d by omega]
      exact x
    by_cases e : i = r
    · rw [show u i=j by unfold r at e;omega,show u (i+1)=j+d by omega]
      exact y
    rcases show u (i+1)=u i+1 ∨ u i=u (i+1)+1 by omega with h|h
    · rw [h];exact edge _
    rw [h];exact (edge _).symm
  · have endpos := bounds (m-1) (by omega)
    have t : u (m-1) = l-1 := by unfold m at endpos ⊢;omega
    rw [t,show u 0=0 by simp [u]]
    simpa [show l-1+1=l by omega,wrap] using edge (l-1)

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem shift {a : Fin l} (hl : 35 ≤ l) (fi : Function.Injective f)
    (fe : ∀ i, G.Adj (f i) (f (next i))) :
    let p := fun i => f (a + Fin.ofNat l i)
    (∀ i h, i < l → h < l → p i = p h → i = h) ∧
    (∀ i, G.Adj (p i) (p (i+1))) ∧ p l = p 0 := by
  refine ⟨?_,?_,by simp⟩
  · intro i h hi hh eq
    have u := congrArg Fin.val (add_left_cancel (fi eq))
    change i % l=h % l at u
    simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hh] using u
  · intro i
    dsimp only
    rw [ofSucc (by omega : 2 ≤ l),← add_assoc,← next_eq_add_one (by omega : 2 ≤ l)]
    exact fe _

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem wrap (a : Fin l) {i : ℕ} (h : i ≤ l) :
    a + Fin.ofNat l i + Fin.ofNat l (l-i) = a := by
  rw [add_assoc,← ofAdd,Nat.add_sub_of_le h]
  simp

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sparse (hl : 35 ≤ l) (lo : l % 2 = 1) (r : ℕ)
    (P : Fin l → Prop) [DecidablePred P]
    (conflict : ∀ a, P a → ∀ j, 2 ≤ j → 2*j ≤ l-15 → P (a + Fin.ofNat l (r*j)) → False) :
    #((range l).filter fun i => P (Fin.ofNat l (r*i))) ≤ 5 := by
  apply six hl lo (filter_subset ..)
  intro i hi j hj lt
  obtain ⟨ri,pi⟩ := mem_filter.mp hi
  obtain ⟨rj,pj⟩ := mem_filter.mp hj
  have jl := mem_range.mp rj
  have add : Fin.ofNat l (r*i) + Fin.ofNat l (r*(j-i)) = Fin.ofNat l (r*j) := by
    rw [←ofAdd,← Nat.mul_add,Nat.add_sub_of_le lt.le]
  constructor
  · intro h
    by_contra! bad
    exact conflict _ pi _ h bad (add.symm ▸ pj)
  · intro h
    by_contra! bad
    apply conflict _ pj _ h bad
    rw [←add,add_assoc,←ofAdd,← Nat.mul_add,Nat.add_sub_of_le (by omega : j-i ≤ l)]
    have zero : Fin.ofNat l (r*l) = 0 := by
      apply Fin.ext
      simp
    rwa [zero,add_zero]

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem starts (hl : 35 ≤ l) (lo : l % 2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q % 2=1 → ¬Occurs G S q)
    {d : ℕ} (hd : 2 ≤ d) (du : d ≤ 14) :
    #((range l).filter fun i =>
      G.Adj (f (Fin.ofNat l i)) (f (Fin.ofNat l i + Fin.ofNat l d))) ≤ 5 := by
  let P := fun a : Fin l => G.Adj (f a) (f (a+Fin.ofNat l d))
  suffices #((range l).filter fun i => P (Fin.ofNat l (1*i))) ≤ 5 by simpa [P] using this
  apply sparse hl lo 1 P
  intro a ha j hj ju h
  obtain ⟨inj,edge,w⟩ := shift G (a:=a) hl fi fe
  apply splice G (fun i => fm (a + Fin.ofNat l i)) inj edge w hl lo hd du hj ju _ _ minimal
  · simpa [P] using ha
  · simpa only [P,one_mul,ofAdd,add_assoc] using h

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem outsideConflict (hl : 35 ≤ l) (lo : l % 2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C) (sub : C ⊆ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q % 2=1 → ¬Occurs G S q)
    {x : V} (hx : x ∈ S \ C)
    (a : Fin l) (xa : G.Adj x (f a)) (j : ℕ) (hj : 2 ≤ j) (ju : 2*j ≤ l-15)
    (xb : G.Adj x (f (a + Fin.ofNat l (2*j)))) : False := by
  let b := a + Fin.ofNat l (2*j)
  let p := fun i => f (b + Fin.ofNat l i)
  let m := l-2*j
  let v := fun i => if i = m+1 then x else p i
  obtain ⟨inj,edge,_⟩ := shift G (a:=b) hl fi fe
  have ne (i : ℕ) : x ≠ p i := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ fm _)
  have ge : 15 ≤ m ∧ m+2 < l ∧ (m+2) % 2=1 := by unfold m;omega
  apply minimal (m+2) (by omega) (by omega) (by omega)
  refine occurs_nat G (w:=v) ?_ ?_ ?_ ?_
  · intro i hi
    unfold v
    split
    · exact (mem_sdiff.mp hx).1
    · exact sub (fm _)
  · intro i j hi hj eq
    unfold v at eq
    split_ifs at eq
    · omega
    · exact False.elim (ne _ eq)
    · exact False.elim (ne _ eq.symm)
    · exact inj i j (by omega) (by omega) eq
  · intro i hi
    by_cases last : i = m
    · subst i
      simpa [v,p,b,m,wrap a (by omega : 2*j ≤ l)] using
        (show G.Adj (p m) x by unfold p b m;rw [wrap a (by omega)]; exact xa.symm)
    simpa [v,p,last,show i ≠ m+1 by omega] using edge i
  · simpa [v,p,b] using xb

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem exterior (hl : 35 ≤ l) (lo : l % 2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C) (sub : C ⊆ S) (hC : #C=l)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q % 2=1 → ¬Occurs G S q)
    {x : V} (hx : x ∈ S \ C) : d G C x ≤ 5 := by
  let g := fun i => f (Fin.ofNat l (2*i))
  have distinct : Set.InjOn g (range l) := by
    intro i hi j hj eq
    have u : 2*i ≡ 2*j [MOD l] := congrArg Fin.val (fi eq)
    have cp : l.Coprime 2 := Nat.coprime_two_right.mpr ⟨l/2,by omega⟩
    exact (Nat.ModEq.cancel_left_of_coprime cp u).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have eq : C = (range l).image g := by
    symm
    apply eq_of_subset_of_card_le
    · intro y hy;obtain ⟨i,_,rfl⟩ := mem_image.mp hy;exact fm _
    rw [card_image_of_injOn distinct,card_range,hC]
  unfold d N
  rw [eq,filter_image,card_image_of_injOn (distinct.mono (filter_subset _ _))]
  exact sparse hl lo 2 (fun a => G.Adj x (f a))
    (outsideConflict G hl lo fi fm sub fe minimal hx)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem internal (hl : 35 ≤ l) (lo : l % 2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q % 2=1 → ¬Occurs G S q) :
    edges G (univ.image f) ≤ l+35 := by
  let C := univ.image f
  let A := fun d => (range l).filter fun i =>
    G.Adj (f (Fin.ofNat l i)) (f (Fin.ofNat l i + Fin.ofNat l d))
  let F := fun d => (A d).image fun i =>
    (f (Fin.ofNat l i),f (Fin.ofNat l i + Fin.ofNat l d))
  let D := (range 7).biUnion fun i => F (2*(i+1))
  let E := F (l-1) ∪ D
  have sz : #E ≤ l+35 := by
    have lim : #D ≤ 35 := by
      refine card_biUnion_le.trans ?_
      have bd : (∑ i ∈ range 7, #(F (2*(i+1)))) ≤ ∑ _ ∈ range 7, (5 : ℕ) :=
        sum_le_sum fun i hi => card_image_le.trans
          (starts G hl lo fi fm fe minimal (by omega) (by have := mem_range.mp hi;omega))
      simpa using bd
    have b : #(F (l-1)) ≤ l := card_image_le.trans ((card_filter_le ..).trans (card_range _).le)
    exact (card_union_le ..).trans (Nat.add_le_add b lim)
  have directed (a : Fin l) (d : ℕ) (du : d < l) (even : d % 2=0)
      (edge : G.Adj (f a) (f (a + Fin.ofNat l d))) :
      (f a, f (a + Fin.ofNat l d)) ∈ E := by
    have val : Fin.ofNat l a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have self : (f a, f (a + Fin.ofNat l d)) ∈ F d := mem_image.mpr
      ⟨a.val,mem_filter.mpr ⟨mem_range.mpr a.isLt,by rwa [val]⟩,by rw [val]⟩
    by_cases h : d = l-1
    · subst d;exact mem_union_left _ self
    have pos : d ≠ 0 := by intro e;subst d;simp at edge
    have small : d ≤ 14 := by
      by_contra! bad
      obtain ⟨inj,flow,_⟩ := shift G (a:=a) hl fi fe
      apply minimal (d+1) (by omega) (by omega) (by omega)
      refine occurs_nat G (w:=fun i => f (a+Fin.ofNat l i)) (fun _ _ => fm _)
        (fun i j hi hj => inj i j (by omega) (by omega)) (fun i _ => flow i) ?_
      simpa using edge.symm
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨d/2-1,mem_range.mpr (by omega),by rwa [show 2*(d/2-1+1)=d by omega]⟩)
  let P := (C ×ˢ C).filter fun q => G.Adj q.1 q.2
  have cover : P ⊆ E ∪ E.image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨xy,e⟩ := mem_filter.mp h
    obtain ⟨xx,yy⟩ := mem_product.mp xy
    obtain ⟨a,_,rfl⟩ := mem_image.mp xx
    obtain ⟨b,_,rfl⟩ := mem_image.mp yy
    change G.Adj (f a) (f b) at e
    let d := (b-a).val
    have du : d < l := (b-a).isLt
    have v : a + Fin.ofNat l d = b := by
      rw [show Fin.ofNat l d = b-a from Fin.ext (Nat.mod_eq_of_lt du)]
      exact add_sub_cancel _ _
    have pos : d ≠ 0 := by
      intro h
      rw [h] at v
      simp at v
      exact e.ne (congrArg f v)
    by_cases even : d % 2=0
    · exact mem_union_left _ (by simpa only [v] using directed a d du even (by rwa [v]))
    have w : b + Fin.ofNat l (l-d) = a := by rw [←v];exact wrap a du.le
    exact mem_union_right _ (mem_image.mpr
      ⟨(f b,f a),by simpa only [w] using directed b (l-d) (by omega) (by omega) (by rw [w];exact e.symm),rfl⟩)
  have eq : #P = 2*edges G C := by
    unfold P
    rw [card_filter,sum_product,←hand]
    simp only [d,N,card_filter]
  have card := ((card_le_card cover).trans (card_union_le ..)).trans
    (Nat.add_le_add sz (card_image_le.trans sz))
  change edges G C ≤ l+35
  omega
end Chord

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem seed16 (hk : 16 ≤ k) (sz : #S ≤ 8*k+1) (ht : t ≤ 1)
    (block : blockStrict G k t S)
    (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, 17 ≤ l ∧ l+2 ≤ 2*k+1 ∧ l % 2 = 1 ∧ Occurs G S l ∧ ¬ Occurs G S (l+2) := by
  classical
  have long := long15 G (by omega) low odd nc
  let P := fun j => 17 ≤ j ∧ j % 2 = 1 ∧ Occurs G S j
  let l := Nat.find (show ∃ j, P j from long)
  have p : P l := Nat.find_spec long
  obtain ⟨large,lo,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have hl : 35 ≤ l := by omega
    have minimal (j : ℕ) (hj : 17 ≤ j) (small : j < l) (o : j % 2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min long small) ⟨hj,o,cy⟩
    let _ : NeZero l := ⟨by omega⟩
    obtain ⟨f,fi,fm,fe⟩ := cycle
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
    have hC : #C = l := by simp [C,card_image_of_injective _ fi]
    have inn (i : Fin l) : f i ∈ C := mem_image_of_mem _ (mem_univ _)
    have e : edges G C ≤ l+35 := internal G hl lo fi fm fe minimal
    have a : OddGeneral.contacts G C (S \ C) ≤ (#S-l)*5 := by
      unfold OddGeneral.contacts
      calc
        _ ≤ ∑ _ ∈ S \ C, 5 := sum_le_sum fun _ hx =>
          exterior G hl lo fi inn sub hC fe minimal hx
        _ = _ := by rw [sum_const,card_sdiff_of_subset sub,hC,smul_eq_mul]
    have h := (demands G block sub (by omega)).1
    rw [hC] at h
    have ex := Nat.mul_le_mul_left k ht
    have prod := Nat.mul_le_mul_right (l-35) hk
    have back := congrArg (fun x => k*x) (Nat.sub_add_cancel hl)
    rw [Nat.mul_add] at back
    have diff := card_le_card sub
    omega
  obtain ⟨j,a,b,c,d,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  exact ⟨j,by omega,b,by omega,d,e⟩

end Erdos556.OddSmall
end

-- OddLower
section
namespace Erdos556.OddLower
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

def Safe (G : SimpleGraph V) (Q : Finset V) (x y : V) :=
  ∀ A ⊆ Q, x ∉ A → y ∉ A → A.Nonempty → ∀ z : V,
    ∃ a ∈ A, ∃ b ∈ Q, b ∉ A ∧ b ≠ z ∧ G.Adj a b

structure Route (G : SimpleGraph V) (Q : Finset V) (x y : V) (L : List V) : Prop where
  head : L.head? = some x
  stop : L.getLast? = some y
  inside : ∀ a ∈ L, a ∈ Q
  nd : L.Nodup
  chain : L.IsChain G.Adj

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bypassSet (safe : Safe G Q x y) (qy : y ∈ Q) (ne : x ≠ y)
    {A : Finset V} (ay : y ∉ A) {z : V}
    (zq : z ∈ Q) (zx : z ≠ x)
    (closed : ∀ a ∈ A, ∀ b ∈ Q, G.Adj a b → b = x ∨ b = z ∨ b ∈ A) :
    ∃ L : List V, Route G (Q.erase x \ A) z y L := by
  classical
  let T := Q.erase x \ A
  let R := T.filter fun a => ∃ L : List V, Route G T a y L
  have rt : R ⊆ T := filter_subset ..
  have yt : y ∈ T := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,qy⟩,ay⟩
  have yr : y ∈ R := mem_filter.mpr ⟨yt,[y],by constructor <;> simp [yt]⟩
  suffices z ∈ R from (mem_filter.mp this).2
  by_contra zr
  let B := Q.erase x \ R
  have bs : B ⊆ Q := sdiff_subset.trans (erase_subset ..)
  have zb : z ∈ B := mem_sdiff.mpr ⟨mem_erase.mpr ⟨zx,zq⟩,zr⟩
  have xb : x ∉ B := by simp [B]
  have yb : y ∉ B := by simp [B,yr]
  obtain ⟨a,ab,b,bq,nb,nx,e⟩ := safe B bs xb yb ⟨z,zb⟩ x
  have br : b ∈ R := by simpa [B,bq,nx] using nb
  have at' : a ∈ T := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp ab).1,fun ha => ?_⟩
    rcases closed a ha b bq e with bx|bz|ba
    · exact nx bx
    · exact zr (bz ▸ br)
    · exact (mem_sdiff.mp (rt br)).2 ba
  obtain ⟨L,h⟩ := (mem_filter.mp br).2
  have ar : a ∉ R := (mem_sdiff.mp ab).2
  have fresh : a ∉ L := by
    intro ha
    obtain ⟨l,r,eq⟩ := List.append_of_mem ha
    subst L
    apply ar
    apply mem_filter.mpr
    refine ⟨at',a::r,rfl,?_,fun u hu => h.inside _ (List.mem_append_right _ hu),
      (List.nodup_append.mp h.nd).2.1,?_⟩
    · simpa using h.stop
    · exact h.chain.suffix (List.suffix_append ..)
  apply ar
  apply mem_filter.mpr
  refine ⟨at',a::L,rfl,?_,?_,List.nodup_cons.mpr ⟨fresh,h.nd⟩,
    List.isChain_cons.mpr ⟨?_,h.chain⟩⟩
  · have nh : L ≠ [] := by intro q; have := h.head; simp [q] at this
    cases L with
    | nil => contradiction
    | cons b L => exact h.stop
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|u
    · exact at'
    exact h.inside w u
  · rw [h.head]
    simpa using e

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem routeJoin {z : V} {A : Finset V} (sub : A ⊆ Q) (xq : x ∈ Q)
    (zq : z ∈ Q) {L R : List V}
    (l : Route G (insert x (insert z A)) x z L)
    (h : Route G (Q.erase x \ A) z y R) :
    ∃ T : List V, Route G Q x y T ∧ L.length ≤ T.length := by
  rcases List.eq_nil_or_concat L with l0 | ⟨B,b,lb⟩
  · have := l.head; simp [l0] at this
  rw [List.concat_eq_append] at lb
  subst L
  have bz : b = z := by simpa using l.stop
  subst b
  cases R with
  | nil => have := h.head; contradiction
  | cons b R =>
    have bz : b = z := by simpa using h.head
    subst b
    refine ⟨B ++ [z] ++ R,⟨?_,?_,?_,?_,?_⟩,by simp⟩
    · rw [List.head?_append_of_ne_nil _ (by simp)]
      exact l.head
    · rw [List.append_assoc,List.getLast?_append_of_ne_nil _ (by simp)]
      exact h.stop
    · intro w hw
      rcases List.mem_append.mp hw with hl|hr
      · have := l.inside _ hl
        simp only [mem_insert] at this
        rcases this with rfl|rfl|ma
        · exact xq
        · exact zq
        exact sub ma
      exact mem_of_mem_erase (mem_sdiff.mp (h.inside _ (List.mem_cons_of_mem _ hr))).1
    · refine List.nodup_append.mpr ⟨l.nd,(List.nodup_cons.mp h.nd).2,?_⟩
      intro a ha b hb e
      subst b
      obtain ⟨u,v⟩ := mem_sdiff.mp (h.inside _ (List.mem_cons_of_mem _ hb))
      have aa := l.inside _ ha
      simp only [mem_insert] at aa
      rcases aa with rfl|rfl|ma
      · exact (mem_erase.mp u).1 rfl
      · exact (List.nodup_cons.mp h.nd).1 hb
      exact v ma
    · exact l.chain.append_overlap (l₂:=[z]) h.chain (by simp)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem prescribed (safe : Safe G Q x y) (xq : x ∈ Q) (yq : y ∈ Q) (ne : x ≠ y)
    (internal : ∃ a ∈ Q, a ≠ x ∧ a ≠ y)
    (δ : ∀ a ∈ Q, a ≠ x → a ≠ y → r ≤ d G Q a) :
    ∃ L : List V, Route G Q x y L ∧ r+1 ≤ L.length := by
  induction Q using Finset.strongInductionOn generalizing x y r with
  | _ Q ih =>
    let I := (Q.erase x).erase y
    have sub : I ⊆ Q := (erase_subset ..).trans (erase_subset ..)
    have xi : x ∉ I := by simp [I]
    have yi : y ∉ I := by simp [I]
    obtain ⟨a,aq,ax,ay⟩ := internal
    have ni : I.Nonempty := ⟨a,by simp [I,aq,ax,ay]⟩
    obtain ⟨u,ui,b,bq,bi,by',ub⟩ := safe I sub xi yi ni y
    have eq : b = x := by by_contra nb; exact bi (by simp [I,bq,nb,by'])
    subst b
    obtain ⟨uy,ut⟩ := mem_erase.mp ui
    obtain ⟨ux,uq⟩ := mem_erase.mp ut
    have yt := mem_erase.mpr ⟨ne.symm,yq⟩
    by_cases rest : ∃ a ∈ Q.erase x, a ≠ u ∧ a ≠ y
    · by_cases ok : Safe G (Q.erase x) u y
      · have deg (a : V) (ha : a ∈ Q.erase x) (_ : a ≠ u) (ay : a ≠ y) :
            r-1 ≤ d G (Q.erase x) a := by
          have p := δ a (mem_of_mem_erase ha) (mem_erase.mp ha).1 ay
          rw [split_d G (erase_subset x Q)] at p
          have small := card_le_card (filter_subset (G.Adj a) (Q \ Q.erase x))
          conv_rhs at small => simp [sdiff_erase xq]
          change d G (Q \ Q.erase x) a ≤ 1 at small
          omega
        obtain ⟨L,l,m⟩ := ih _ (erase_ssubset xq) ok ut yt uy rest deg
        have fresh : x ∉ L := fun h => (mem_erase.mp (l.inside _ h)).1 rfl
        refine ⟨x::L,⟨rfl,?_,?_,List.nodup_cons.mpr ⟨fresh,l.nd⟩,
          List.isChain_cons.mpr ⟨by rw [l.head];simpa using ub.symm,l.chain⟩⟩,by simp;omega⟩
        · cases L with
          | nil => have := l.head; contradiction
          | cons _ _ => exact l.stop
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|h
          · exact xq
          exact mem_of_mem_erase (l.inside _ h)
      unfold Safe at ok
      push Not at ok
      obtain ⟨A,as',au,ay,hA,w,block⟩ := ok
      have aq : A ⊆ Q := as'.trans (erase_subset ..)
      have ax : x ∉ A := fun h => (mem_erase.mp (as' h)).1 rfl
      obtain ⟨b,hb,z,zq,za,zx,bz⟩ := safe A aq ax ay hA x
      have zw : z = w := by
        by_contra nw
        exact block b hb z (mem_erase.mpr ⟨zx,zq⟩) za nw bz
      subst w
      have closed (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ Q) (e : G.Adj a b) :
          b = x ∨ b = z ∨ b ∈ A := by
        by_contra! h
        exact block a ha b (mem_erase.mpr ⟨h.1,hb⟩) h.2.2 h.2.1 e
      let T := insert x (insert z A)
      have ts : T ⊆ Q := insert_subset xq (insert_subset zq aq)
      have proper : T ⊂ Q := by
        refine ⟨ts,fun h => ?_⟩
        have a := h uq
        have b := h yq
        simp only [T,mem_insert,ux,ne.symm,au,ay,false_or,or_false] at a b
        exact uy (a.trans b.symm)
      have saf : Safe G T x z := by
        intro B bt bx bz non w
        have ba : B ⊆ A := by
          intro a ha
          have p := bt ha
          simp only [T,mem_insert] at p
          exact (p.resolve_left (by rintro rfl;contradiction)).resolve_left (by rintro rfl;contradiction)
        obtain ⟨u,hu,v,hv,vb,vw,e⟩ := safe B (ba.trans aq) bx (fun by' => ay (ba by')) non w
        exact ⟨u,hu,v,by simpa only [T,mem_insert] using closed u (ba hu) v hv e,vb,vw,e⟩
      have deg (a : V) (ha : a ∈ T) (na : a ≠ x) (nz : a ≠ z) : r ≤ d G T a := by
        have aa : a ∈ A := by simpa [T,na,nz] using ha
        apply (δ a (ts ha) na (by rintro rfl;contradiction)).trans
        apply card_le_card
        intro b hb
        obtain ⟨bq,e⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨by simpa only [T,mem_insert] using closed a aa b bq e,e⟩
      have ib : b ≠ x ∧ b ≠ z := ⟨by rintro rfl;contradiction,by rintro rfl;contradiction⟩
      obtain ⟨L,l,m⟩ := ih T proper saf (by simp [T]) (by simp [T]) zx.symm
        ⟨b,by simp [T,hb],ib⟩ deg
      obtain ⟨R,f⟩ := bypassSet safe yq ne ay zq zx closed
      obtain ⟨P,p,q⟩ := routeJoin aq xq zq l f
      exact ⟨P,p,m.trans q⟩
    have cover (v : V) (vq : v ∈ Q) (vx : v ≠ x) (vy : v ≠ y) : v = u := by
      by_contra hu
      exact rest ⟨v,mem_erase.mpr ⟨vx,vq⟩,hu,vy⟩
    obtain ⟨v,hv,w,wq,wi,wx,e⟩ := safe I sub xi yi ni x
    have vu := cover v (sub hv) (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
    have wy : w = y := by by_contra nw; exact wi (by simp [I,wq,nw,wx])
    subst v w
    have h : r ≤ 2 := by
      have sm : N G Q u ⊆ {x,y} := by
        intro b hb
        obtain ⟨bq,e⟩ := mem_filter.mp hb
        simp only [mem_insert,mem_singleton]
        by_contra! m
        exact e.ne (cover _ bq m.1 m.2).symm
      exact (δ u uq ux uy).trans ((card_le_card sm).trans (by simp [ne]))
    exact ⟨[x,u,y],⟨rfl,rfl,by simp [xq,uq,yq],by simp [ne,ux.symm,uy],
      by simp [ub.symm,e]⟩,by simp;omega⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem extractDense {q : ℕ} (pos : 0 < q) (dense : q*(#S-1) < edges G S) :
    ∃ Q ⊆ S, 3 ≤ #Q ∧ (∀ x ∈ Q, q < d G Q x) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Safe G Q x y := by
  let F := S.powerset.filter fun Q => q*(#Q-1) < edges G Q
  have fn : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,dense⟩⟩
  obtain ⟨Q,h,m⟩ := exists_min_image F card fn
  obtain ⟨sub,good⟩ := mem_filter.mp h
  have qs := mem_powerset.mp sub
  have small (A : Finset V) (a : A ⊂ Q) : edges G A ≤ q*(#A-1) := by
    by_contra! e
    have l := m A (mem_filter.mpr ⟨mem_powerset.mpr (a.1.trans qs),e⟩)
    exact (card_lt_card a).not_ge l
  have size : 3 ≤ #Q := by
    have b := bound_edges G Q
    unfold pairs at b
    by_contra! bad
    rcases show #Q = 0 ∨ #Q = 1 ∨ #Q = 2 by omega with n|n|n <;> simp [n] at b good <;> omega
  refine ⟨Q,qs,size,?_,?_⟩
  · intro x hx
    have sm := small _ (erase_ssubset hx)
    have de := EvenCore.peel G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase,sum_singleton] at de
    have ec := card_erase_add_one hx
    rw [show #Q-1 = #(Q.erase x)-1+1 by omega,Nat.mul_add,mul_one] at good
    omega
  intro x hx y hy ne A aq ax ay na z
  by_contra! block
  have rest : 2 ≤ #(Q \ A) := by
    have su : ({x,y} : Finset V) ⊆ Q \ A := insert_subset (mem_sdiff.mpr ⟨hx,ax⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hy,ay⟩))
    simpa [ne] using card_le_card su
  have le := card_sdiff_add_card_eq_card aq
  have nz := card_pos.mpr na
  have sq : Q \ A ⊂ Q := ⟨sdiff_subset,fun t => by have := card_le_card t;omega⟩
  have sm := small _ sq
  have p : q * #A < edges G A + ∑ a ∈ A, d G (Q \ A) a := by
    rw [show #Q-1 = #(Q \ A)-1 + #A by omega,Nat.mul_add,split_edges G aq] at good
    omega
  have zb : z ∈ Q \ A := by
    by_contra h
    have zero (a : V) (ha : a ∈ A) : d G (Q \ A) a = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro b hb
      obtain ⟨bu,e⟩ := mem_filter.mp hb
      exact block a ha b (mem_sdiff.mp bu).1 (mem_sdiff.mp bu).2
        (by rintro rfl;contradiction) e
    rw [sum_eq_zero zero,add_zero] at p
    have s := small A ⟨aq,fun t => ax (t hx)⟩
    have l := Nat.mul_le_mul_left q (Nat.sub_le #A 1)
    omega
  obtain ⟨zq,za⟩ := mem_sdiff.mp zb
  have iz := card_insert_of_notMem za
  have sub' : insert z A ⊆ Q := insert_subset zq aq
  have s := small (insert z A) ⟨sub',fun t => by have := card_le_card t;omega⟩
  have ia : A ⊆ insert z A := subset_insert ..
  rw [split_edges G ia,iz,Nat.add_sub_cancel] at s
  have pay : ∑ a ∈ A, d G (Q \ A) a ≤ ∑ a ∈ A, d G (insert z A \ A) a := by
    apply sum_le_sum
    intro a ha
    apply card_le_card
    intro b hb
    obtain ⟨bu,e⟩ := mem_filter.mp hb
    have bz : b = z := by
      by_contra ne
      exact block a ha b (mem_sdiff.mp bu).1 (mem_sdiff.mp bu).2 ne e
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨by simp [bz],(mem_sdiff.mp bu).2⟩,e⟩
  omega

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem ofList {L : List V} (nd : L.Nodup) (ch : L.IsChain G.Adj)
    (inside : ∀ x ∈ L, x ∈ S) (start : ∀ x ∈ L.head?, x ∈ D)
    (stop : ∀ x ∈ L.getLast?, x ∈ D)
    (only : ∀ x ∈ L, x ∈ D → L.head? = some x ∨ L.getLast? = some x)
    (len : r+2 ≤ L.length) : ∃ p, r ≤ p ∧ ∃ v, Ear G S D p v := by
  have ne : L ≠ [] := by intro e; rw [e] at len; simp at len
  let v := fun i : ℕ => L[i]?.getD (L.head ne)
  let p := L.length-2
  have size : L.length = p+2 := by unfold p; omega
  have get (i : ℕ) (hi : i < L.length) : v i = L[i] := by simp [v,List.getElem?_eq_getElem hi]
  have fst : L.head? = some (v 0) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]
  have lst : L.getLast? = some (v (p+1)) := by
    rw [List.getLast?_eq_getElem?,show L.length-1=p+1 by omega,
      List.getElem?_eq_getElem (by omega),get]
  have inj (i j : ℕ) (hi : i ≤ p+1) (hj : j ≤ p+1) (eq : v i = v j) : i = j := by
    rw [get _ (by omega),get _ (by omega)] at eq
    exact nd.getElem_inj_iff.mp eq
  refine ⟨p,by omega,v,start _ fst,stop _ lst,?_,inj,?_⟩
  · intro i lo hi
    have mem : v i ∈ L := by rw [get _ (by omega)]; exact List.getElem_mem _
    apply mem_sdiff.mpr
    refine ⟨inside _ mem,fun d => ?_⟩
    rcases only _ mem d with a|b
    · have := inj _ _ (by omega) (by omega) (Option.some.inj (fst.symm.trans a))
      omega
    have := inj _ _ (by omega) (by omega) (Option.some.inj (lst.symm.trans b))
    omega
  · intro i hi
    rw [get _ (by omega),get _ (by omega)]
    exact ch.getElem _ (by omega)

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem combine {Q : Finset V} (qs : Q ⊆ S \ D)
    {x y : V} {a b L : List V} (xq : x ∈ Q) (yq : y ∈ Q)
    (u : OddLinkage.Exit G S D x (x::a)) (v : OddLinkage.Exit G S D y (y::b))
    (na : ∀ z ∈ a, z ∉ Q) (nb : ∀ z ∈ b, z ∉ Q)
    (sep : a.Disjoint b)
    (nd : L.Nodup) (chain : L.IsChain G.Adj)
    (inside : ∀ z ∈ L, z ∈ Q) (len : r ≤ L.length)
    (hL : L.head? = some x) (tL : L.getLast? = some y) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  have nea : a ≠ [] := by
    intro h
    subst a
    exact (mem_sdiff.mp (qs xq)).2 (u.stop x (by simp))
  have neb : b ≠ [] := by
    intro h
    subst b
    exact (mem_sdiff.mp (qs yq)).2 (v.stop y (by simp))
  have ua : (x::a).getLast? = a.getLast? := by cases a <;> simp_all
  have vb : (y::b).getLast? = b.getLast? := by cases b <;> simp_all
  let P := a.reverse ++ L ++ b
  have start : P.head? = (x::a).getLast? := by
    unfold P
    rw [List.append_assoc,List.head?_append_of_ne_nil a.reverse (by simpa using nea),List.head?_reverse,ua]
  have stop : P.getLast? = (y::b).getLast? := by
    unfold P
    rw [List.getLast?_append_of_ne_nil _ neb,vb]
  have first : (a.reverse ++ L).Nodup := by
    refine List.nodup_append.mpr
      ⟨List.nodup_reverse.mpr (List.nodup_cons.mp u.nd).2,nd,?_⟩
    intro s hs t ht eq
    exact na s (List.mem_reverse.mp hs) (eq.symm ▸ inside t ht)
  have path : (a.reverse ++ L).IsChain G.Adj := by
    apply (List.isChain_reverse.mpr
      ((List.isChain_cons.mp u.chain).2.imp (fun _ _ e => e.symm))).append chain
    rw [List.getLast?_reverse,hL]
    intro s hs t ht
    have eq : x = t := Option.some.inj ht
    rw [← eq]
    exact ((List.isChain_cons.mp u.chain).1 _ hs).symm
  apply ofList (L:=P) _ _ _ (by rw [start];exact u.stop) (by rw [stop];exact v.stop)
  · intro z hz dz
    rw [start,stop]
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact .inl (u.interior _ (List.mem_cons_of_mem _ a1) dz)
    · exact False.elim ((mem_sdiff.mp (qs (inside _ l))).2 dz)
    exact .inr (v.interior _ (List.mem_cons_of_mem _ b1) dz)
  · have ap := List.length_pos_iff.mpr nea
    have bp := List.length_pos_iff.mpr neb
    simp only [P,List.length_append,List.length_reverse];omega
  · refine List.nodup_append.mpr ⟨first,(List.nodup_cons.mp v.nd).2,?_⟩
    intro s hs t ht eq
    subst t
    rcases List.mem_append.mp hs with a1|l
    · exact List.disjoint_left.mp sep (List.mem_reverse.mp a1) ht
    exact nb s ht (inside _ l)
  · apply path.append (List.isChain_cons.mp v.chain).2
    have ne : L ≠ [] := by intro e; simp [e] at hL
    rw [List.getLast?_append_of_ne_nil _ ne,tL]
    intro s hs t ht
    have eq : y = s := Option.some.inj hs
    rw [← eq]
    exact (List.isChain_cons.mp v.chain).1 t ht
  · intro z hz
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact u.inside _ (List.mem_cons_of_mem _ a1)
    · exact (mem_sdiff.mp (qs (inside _ l))).1
    exact v.inside _ (List.mem_cons_of_mem _ b1)

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem outerLink (nc : OddBlock.NoCut G S) (sd : D ⊆ S) (size : 2 ≤ #D)
    (qs : Q ⊆ S \ D) (big : 3 ≤ #Q)
    (paths : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
      ∃ P : List V, Route G Q x y P ∧ r ≤ P.length) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  obtain ⟨i,ih⟩ := card_pos.mp (show 0 < #Q by omega)
  obtain ⟨j,jh⟩ := card_pos.mp (show 0 < #(Q.erase i) by rw [card_erase_of_mem ih];omega)
  obtain ⟨ne,jq⟩ := mem_erase.mp jh
  obtain ⟨a,b,u,v,dis⟩ := OddLinkage.two G nc sd size i j
    (mem_sdiff.mp (qs ih)).1 (mem_sdiff.mp (qs jq)).1 ne.symm
  obtain ⟨x,hx,L,ex,lq,la⟩ := trim u ih
  obtain ⟨y,hy,R,ey,rq,rb⟩ := trim v jq
  have sep : L.Disjoint R := List.disjoint_left.mpr fun z zl zr =>
    List.disjoint_left.mp dis (la (List.mem_cons_of_mem _ zl)) (rb (List.mem_cons_of_mem _ zr))
  have xy := List.disjoint_iff_ne.mp dis x (la (by simp)) y (rb (by simp))
  obtain ⟨P,hp,len⟩ := paths x hx y hy xy
  exact combine qs hx hy ex ey lq rq sep hp.nd hp.chain hp.inside len hp.head hp.stop

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem earOfDensity (nc : OddBlock.NoCut G S) (sd : D ⊆ S) (size : 2 ≤ #D)
    {L : Finset V} (sub : L ⊆ S \ D) {q : ℕ} (pos : 0 < q) (rq : r ≤ q+2)
    (dense : q*(#L-1) < edges G L) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  obtain ⟨Q,ql,big,δ,safe⟩ := extractDense pos dense
  apply outerLink nc sd size (ql.trans sub) big
  intro x hx y hy ne
  have hm : 0 < #((Q.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx]
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hm
  obtain ⟨ay,t⟩ := mem_erase.mp ha
  obtain ⟨ax,aq⟩ := mem_erase.mp t
  obtain ⟨P,hp,n⟩ := prescribed (safe x hx y hy ne) hx hy ne ⟨a,aq,ax,ay⟩
    (r:=q+1) (fun a h _ _ => δ _ h)
  exact ⟨P,hp,by omega⟩

def capTest (k l : ℕ) : Prop :=
  let d := min l (2*k-21)
  let m := 8*k+1-l
  (k+1)*(pairs d + peelCost l) + l*m + k*m + k*(l-(k+1)) <
    (k+1)*(k*l+1+peelCost d) + k*k

instance (k l : ℕ) : Decidable (capTest k l) := by unfold capTest; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem test : ∀ i : Fin 23, ∀ j : Fin 44,
    17+2*j.val < 2*(30+i.val) → capTest (30+i.val) (17+2*j.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem price_mono {d n : ℕ} (le : d ≤ n) (big : 4 ≤ n) :
    pairs d + peelCost n ≤ pairs n + peelCost d := by
  induction n, big using Nat.le_induction with
  | base =>
    rcases show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega with rfl|rfl|rfl|rfl|rfl <;> decide
  | succ n hn ih =>
    by_cases eq : d = n+1
    · rw [eq]
    have p := ih (by omega)
    have step : pairs (n+1) = pairs n + n := by
      unfold pairs
      rw [Nat.add_sub_cancel,Nat.mul_sub,mul_one,Nat.add_mul,one_mul]
      have := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
      rw [mul_one] at this
      omega
    rw [peelCost,step]; omega

def deficit (k r : ℕ) := k*(2*k+1-r)+1 - pairs (2*k+1-r)
def target (r : ℕ) := max 1 (r-2)

def numTest (k r : ℕ) : Prop :=
  let q := target r
  let w := k-q-1
  13*q + k < deficit k r ∧
  13*14+6*k+4*w < 14*w+2*deficit k r ∧
  13*(6*k+21)+6*k+4*w < (6*k+21)*w + 2*deficit k r

instance (k r : ℕ) : Decidable (numTest k r) := by unfold numTest; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem test2 : ∀ i : Fin 23, ∀ j : Fin 20, numTest (30+i.val) (2+j.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem margin {m a : ℕ} (hk : 30 ≤ k) (up : k ≤ 52) (lo : 2 ≤ r) (hi : r ≤ 21)
    (ma : 14 ≤ m) (mb : m ≤ 6*k+21) (half : m ≤ 2*a+4) :
    13*m+6*k+2*a+2*(target r*a) < 2*(k*a)+2*deficit k r := by
  let w := k-target r-1
  have wz : w+target r+1 = k := by unfold w target; omega
  have h := test2 ⟨k-30,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 30+(k-30)=k by omega,show 2+(r-2)=r by omega,numTest] at h
  obtain ⟨_,p,g⟩ := h
  change 13*14+6*k+4*w < 14*w+2*deficit k r at p
  change 13*(6*k+21)+6*k+4*w < (6*k+21)*w + 2*deficit k r at g
  have mid : 13*m+6*k+4*w < m*w+2*deficit k r := by
    by_cases bh : 13 ≤ w
    · have y := Nat.mul_le_mul_left (m-14) bh
      rw [Nat.sub_mul,Nat.sub_mul] at y
      have u := Nat.mul_le_mul_right w ma
      omega
    · have y := Nat.mul_le_mul_left (6*k+21-m) (show w ≤ 13 by omega)
      rw [Nat.sub_mul,Nat.sub_mul] at y
      have u := Nat.mul_le_mul_right w mb
      omega
  have x := Nat.mul_le_mul_right w half
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm a w] at x
  have z := congrArg (fun u => u*a) wz
  simp only [Nat.add_mul,one_mul] at z
  omega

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
theorem lowCost (hk : 30 ≤ k) (up : k ≤ 52) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (odd : l % 2 = 1)
    (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    ∃ D ⊆ C, ∃ r, #D+r = 2*k+1 ∧ 2 ≤ r ∧ r ≤ 21 ∧
      (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      k * #(S \ C) + deficit k r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k := by
  let U := S \ C
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  obtain ⟨D,dc,δ,jj,aa⟩ := panDemands G h sub (by omega)
  have dl := (card_le_card dc).trans hC.le
  rw [hC] at jj aa
  have demand := Nat.mul_le_mul_left (k+1) jj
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
  let m := 8*k+1-l
  have w := Nat.mul_le_mul_left k ht
  rw [mul_one] at w
  have um : #U + k*t ≤ m := by unfold m; omega
  have pay := Nat.mul_le_mul_left l um
  rw [Nat.mul_add] at pay
  have att := Nat.mul_le_mul_right (k*t) (show k+1 ≤ k+l by omega)
  rw [Nat.add_mul k l] at att
  have jm := singleton (k:=k) (show 2*k ≤ m-k*t by unfold m;omega)
    (counts_le.trans (by omega))
  rw [Nat.mul_sub] at jm
  have lower : 2*k ≤ #D+20 := by
    by_contra! bad
    let u := min l (2*k-21)
    have price := Nat.mul_le_mul_left (k+1)
      (price_mono (d:=#D) (n:=u) (by unfold u;omega) (by unfold u;omega))
    have t0 := test ⟨k-30,by omega⟩ ⟨(l-17)/2,by omega⟩
    simp only [show 30+(k-30)=k by omega,show 17+2*((l-17)/2)=l by omega] at t0
    have t1 := t0 (by omega)
    change (k+1)*(pairs u + peelCost l) + l*m + k*m + k*(l-(k+1)) <
      (k+1)*(k*l+1+peelCost u) + k*k at t1
    have owed := Nat.mul_le_mul_left k (show k*t ≤ m by omega)
    simp only [Nat.mul_add] at price demand t1
    unfold U at *
    omega
  let r := 2*k+1-#D
  have dr : #D+r = 2*k+1 := by unfold r;omega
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
  rw [← card,Nat.mul_add] at aa
  have kd := Nat.mul_le_mul_left k dl
  rw [Nat.mul_sub] at fee
  refine ⟨D,dc,r,dr,by omega,by omega,δ,?_⟩
  unfold deficit
  rw [show 2*k+1-r = #D by omega]
  have le := bound_edges G D
  have cost : pairs #D ≤ k * #D := by
    unfold pairs
    have b := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
    rw [Nat.mul_left_comm,Nat.mul_comm #D k] at b
    omega
  unfold U at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem lowPay {a b r : ℕ} (hk : 30 ≤ k) (hu : l+1 ≤ 2*k)
    (small : a ≤ (l+2)/3) (ret : 2 ≤ a → b = r) :
    (k+5)*a ≤ (k+5)*(1 + if a+b ≤ k then k else 0) + 3*(a*(r+1)) := by
  by_cases weak : a+b ≤ k
  · rw [if_pos weak]
    have := Nat.mul_le_mul_left (k+5) (show a ≤ 1+k by omega)
    omega
  rw [if_neg weak,add_zero,mul_one]
  by_cases light : a ≤ 1
  · have := Nat.mul_le_mul_left (k+5) light
    omega
  have le := Nat.mul_le_mul_right a (show k+5 ≤ 3*(r+1) by have := ret (by omega); omega)
  rw [Nat.mul_assoc, Nat.mul_comm (r+1)] at le
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lows30 (hk : 30 ≤ k) (up : k ≤ 52) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    {L : Finset V} (ls : L ⊆ S \ C) (low : ∀ x ∈ L, d G C x ≤ (l+2)/3) :
    2 * OddGeneral.contacts G C L ≤ 2*(#L + k) + 11*#(S \ C) := by
  let U := S \ C
  let R := retained G (d G C)
  have law (x : V) (hx : x ∈ L) :
      (k+5)*d G C x ≤ (k+5)*(1 + if d G S x ≤ k then k else 0) +
        3*(d G C x*(d R U x + 1)) := by
    rw [split_d G sub x]
    apply lowPay hk hu (low x hx)
    intro h
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have a := sum_le_sum law
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const, smul_eq_mul,mul_one] at a
  have wt : #(L.filter fun x => d G S x ≤ k) ≤ 1 :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have wx := Nat.mul_le_mul_right k wt
  have raw : (∑ x ∈ L, d G C x * (d R U x + 1)) ≤ l * #U :=
    (sum_le_sum_of_subset_of_nonneg ls (fun _ _ _ => Nat.zero_le _)).trans
      (chargeAll G (by omega) hC sub cycle avoid)
  have factor : 6*l ≤ (k+5)*11 := by
    omega
  have fac := Nat.mul_le_mul_right #U factor
  rw [Nat.mul_assoc,Nat.mul_assoc] at fac
  have cash := Nat.mul_le_mul_left (k+5)
    (Nat.add_le_add_left (show #(L.filter fun x => d G S x ≤ k) * k ≤ k by omega) #L)
  apply Nat.le_of_mul_le_mul_left (c:=k+5) _ (by omega)
  rw [Nat.mul_add, Nat.mul_left_comm (k+5) 2, Nat.mul_left_comm (k+5) 2]
  unfold OddGeneral.contacts
  change 2 * ((k+5) * ∑ x ∈ L, d G C x) ≤
    2 * ((k+5)*(#L+k)) + (k+5)*(11*#U)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem exterior30 (hk : 30 ≤ k) (up : k ≤ 52) (lo : 2 ≤ r) (hi : r ≤ 21)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l % 2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + deficit k r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  by_cases small : #U ≤ 13
  · have test := test2 ⟨k-30,by omega⟩ ⟨r-2,by omega⟩
    simp only [show 30+(k-30)=k by omega,show 2+(r-2)=r by omega,numTest] at test
    have pay := test.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 13 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  obtain ⟨a,b,c⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := lows30 hk up hl hu hC sub cycle avoid weak ls (by
    intro x hx
    obtain ⟨p,o⟩ := mem_sdiff.mp hx
    exact Nat.le_of_not_gt (fun e => o (mem_filter.mpr ⟨p,e⟩)))
  change 2 * #H ≤ #U+4 at a
  have num := margin (m:=#U) (a:=#L) hk up lo hi (by omega) (by omega) (by omega)
  have e : OddGeneral.contacts G C L + OddGeneral.contacts G C H =
      OddGeneral.contacts G C U := sum_sdiff hs
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  change edges G U ≤ edges G L + #U at c
  unfold U at *
  omega

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem prefix30 (e : Least G S D r p v) (hp : 59 ≤ p) (hr : r ≤ 21)
    {i : ℕ} (lo : 21 ≤ i) (hi : i ≤ 40) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
    x = v 0 := by
  by_contra eq
  let w := fun t : ℕ => if t = i+1 then x else v t
  apply e.least i (by omega) (by omega) w
  refine ⟨by simpa [w] using e.start, by simpa [w] using hx,?_,?_,?_⟩
  · intro t a b
    simpa [w,show t ≠ i+1 by omega] using e.internal t a (by omega)
  · have no (t : ℕ) (ht : t ≤ i) : x ≠ v t := by
      by_cases h : t = 0
      · simpa [h] using eq
      exact fun q => (mem_sdiff.mp (e.internal _ (by omega) (by omega))).2 (q ▸ hx)
    intro a b ha hb h
    unfold w at h
    split_ifs at h
    · omega
    · exact False.elim (no b (by omega) h)
    · exact False.elim (no a (by omega) h.symm)
    exact e.inj _ _ (by omega) (by omega) h
  · intro t ht
    by_cases h : t = i
    · simpa [w,h] using a
    simpa [w,h,show t ≠ i+1 by omega] using e.edge t (by omega)

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem suffix30 (e : Least G S D r p v) (hp : 59 ≤ p) (hr : r ≤ 21)
    {i : ℕ} (lo : 20 ≤ i) (hi : i ≤ 39) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
    x = v (p+1) := by
  by_contra eq
  let w := fun t : ℕ => if t = 0 then x else v (i+t-1)
  apply e.least (p+1-i) (by omega) (by omega) w
  refine ⟨by simpa [w] using hx,?_,?_,?_,?_⟩
  · rw [show w (p+1-i+1) = v (p+1) by unfold w; split; omega; congr 1; omega]
    exact e.stop
  · intro j a b
    unfold w
    rw [if_neg (by omega)]
    exact e.internal _ (by omega) (by omega)
  · have no (t : ℕ) (ht : 1 ≤ t) (le : t ≤ p+1-i+1) : x ≠ v (i+t-1) := by
      by_cases h : i+t-1 = p+1
      · simpa [h] using eq
      exact fun q => (mem_sdiff.mp (e.internal _ (by omega) (by omega))).2 (q ▸ hx)
    intro j t hj ht h
    unfold w at h
    split_ifs at h
    · omega
    · exact False.elim (no t (by omega) ht h)
    · exact False.elim (no j (by omega) hj h.symm)
    · have := e.inj _ _ (by omega) (by omega) h; omega
  · intro j hj
    by_cases h : j = 0
    · simpa [w,h] using a.symm
    unfold w
    rw [if_neg h,if_neg (by omega),show i+(j+1)-1 = i+j-1+1 by omega]
    exact e.edge _ (by omega)

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem width30 (e : Least G S D r p v) (hp : 59 ≤ p) (hr : r ≤ 21)
    {i j : ℕ} (lo : 20 ≤ i) (hi : j ≤ 40) (gap : i+3 ≤ j)
    {x : V} (hx : x ∈ S) (a : G.Adj x (v i)) (b : G.Adj x (v j)) :
    x ∉ D → False := by
  intro out
  have fresh (t : ℕ) (ht : t ≤ p+1) : x ≠ v t := by
    rintro rfl
    have n : t ≠ 0 := by intro e0; rw [e0] at out; exact out e.start
    have m : t ≠ p+1 := by intro e1; rw [e1] at out; exact out e.stop
    by_cases near : i+2 ≤ t
    · exact e.bypass (i:=i) (j:=t) (b:=0) (by omega) (by omega) near
        (by decide) (by omega) (v 0) (fun _ => a.symm) (by simp)
    · exact e.bypass (i:=t) (j:=j) (b:=0) (by omega) (by omega) (by omega)
        (by decide) (by omega) (v 0) (fun _ => b) (by simp)
  exact e.bypass (i:=i) (j:=j) (b:=1) (by omega) (by omega) (by omega)
    (by decide) (by omega) x (by simp) (fun _ => ⟨mem_sdiff.mpr ⟨hx,out⟩,fresh,a.symm,b⟩)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem short30 (e : Least G S D r p v) (hk : 30 ≤ k) (hr : r ≤ 21)
    (sd : D ⊆ S) (count : #D+r = 2*k+1)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 59 ≤ p := by omega
  let I := Finset.Icc 20 40
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 21 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  let P := (S \ D) ∪ {v 0,v (p+1)}
  have cost : #P ≤ 6*k+23 := by
    have cc := card_sdiff_add_card_eq_card sd
    have a := card_union_le (S \ D) ({v 0,v (p+1)} : Finset V)
    have b : #({v 0,v (p+1)} : Finset V) ≤ 2 := by
      by_cases eq : v 0 = v (p+1) <;> simp [eq]
    unfold P;omega
  have upper (x : V) (hx : x ∈ S) : d G T x ≤ (if x ∈ P then 3 else 0) := by
    let J := I.filter fun i => G.Adj x (v i)
    have eq : d G T x = #J := by
      unfold d N T
      rw [filter_image, card_image_of_injOn (tiv.mono (filter_subset ..))]
    rw [eq]
    by_cases xd : x ∈ D
    · have ends (i : ℕ) (hi : i ∈ J) :
          x ∈ P ∧ (i = 20 ∨ i = 40) := by
        obtain ⟨m,h⟩ := mem_filter.mp hi
        obtain ⟨lo,up⟩ := mem_Icc.mp m
        by_cases a : i ≤ 39
        · have xv := suffix30 e hp hr lo a xd h.symm
          refine ⟨mem_union_right _ (by simp [xv]),Or.inl ?_⟩
          by_contra n
          have y := prefix30 e hp hr (by omega) up xd h.symm
          have := e.inj _ _ le_rfl (by omega) (xv.symm.trans y)
          omega
        have y := prefix30 e hp hr (by omega) up xd h.symm
        exact ⟨mem_union_right _ (by simp [y]),Or.inr (by omega)⟩
      by_cases ne : J.Nonempty
      · obtain ⟨i,hi⟩ := ne
        rw [if_pos (ends _ hi).1]
        have sub : J ⊆ {20,40} := by
          intro j hj
          simpa only [mem_insert,mem_singleton] using (ends _ hj).2
        exact (card_le_card sub).trans (by decide)
      simp [not_nonempty_iff_eq_empty.mp ne]
    rw [if_pos (show x ∈ P from mem_union_left _ (mem_sdiff.mpr ⟨hx,xd⟩))]
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,m⟩ := exists_min_image J id ne
      obtain ⟨ui,a⟩ := mem_filter.mp hi
      have wi := (mem_Icc.mp ui).1
      have span : J ⊆ {i,i+1,i+2} := by
        intro j hj
        have le : i ≤ j := m j hj
        obtain ⟨uj,b⟩ := mem_filter.mp hj
        have wj := (mem_Icc.mp uj).2
        have n : ¬ i+3 ≤ j := fun g => width30 e hp hr wi wj g hx a b xd
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have upper' := sum_le_sum upper
  rw [← sum_filter,sum_const,smul_eq_mul] at upper'
  have bound : #(S.filter fun x => x ∈ P) ≤ #P :=
    card_le_card (fun _ h => (mem_filter.mp h).2)
  have eq : (∑ x ∈ T, d G S x) = ∑ x ∈ S, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T S (fun _ => 1)
  let R := T.filter fun x => k < d G S x
  have sizeR : 20 ≤ #R := by
    have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans weak
    have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
    simp only [not_le] at split
    unfold R
    omega
  have lower : #R*(k+1) ≤ ∑ x ∈ T, d G S x := by
    calc
      _ = ∑ _ ∈ R, (k+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, d G S x := sum_le_sum (fun x hx => show k+1 ≤ d G S x from (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  have := Nat.mul_le_mul_right (k+1) sizeR
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem force30 (hk : 30 ≤ k) (up : k ≤ 52) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S)
    (long : ∃ j, 17 ≤ j ∧ j % 2 = 1 ∧ Occurs G S j) :
    Occurs G S (2*k+1) := by
  by_contra avoid
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed17 G (by omega) (by omega) ht h long avoid
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  obtain ⟨D,dc,r,count,lo,hi,δ,credit⟩ := lowCost hk up ht cap h hl odd hu hC sub cycle missing
  have sd := dc.trans sub
  have dr := (card_le_card dc).trans hC.le
  obtain ⟨L,ls,pay⟩ := exterior30 hk up lo hi size (by omega) weak hl odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have short := short30 e hk hi sd count (by omega) weak
  have len : 2*k+1-p+p = 2*k+1 := by omega
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem strictNoOdd30 {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Finset V} {k : ℕ} (hk : 30 ≤ k) (upper : k ≤ 52) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬ Occurs G H (2*k+1)) : ¬ OddBlock.OddIn G H := by
  intro odd
  obtain ⟨S,t,sub,large,up,attached,ht,h,w,o,nc⟩ :=
    OddBlock.extract G size (by omega) st odd avoid
  have cap : #S + k*t ≤ 8*k+1 := by
    rcases show t = 0 ∨ t = 1 by omega with e|e
    · simpa [e]
    · have := attached e
      rw [e,mul_one]; omega
  have seed := OddLong.long G (by omega) w o nc
  obtain ⟨f,fi,fm,fe⟩ := force30 hk upper ht large cap h w nc seed
  exact avoid ⟨f,fi,fun i => sub (fm i),fe⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_odd30 (n : ℕ) (hn : 61 ≤ n) (odd : n % 2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 107 ≤ n
  · exact OddAggregate.ramsey_odd53 n high odd
  intro c
  let k := n/2
  have hk : 30 ≤ k := by unfold k;omega
  have up : k ≤ 52 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  have noOdd (j : Color) (H : Finset (Vertex (4*n-3)))
      (st : strict (c.colourGraph j) k H) : ¬ OddBlock.OddIn (c.colourGraph j) H := by
    have lim : #H ≤ 4*n-3 := (card_le_univ _).trans (by simp)
    apply strictNoOdd30 _ hk up (by omega) st
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,j,fun _ _ e => fi e,fun i => (fe i).2⟩
  obtain ⟨T⟩ := OddAggregate.packOfNoOdd c (by omega) eq avoid noOdd
  exact T.impossible16 (by omega) eq avoid

end Erdos556.OddLower
end
