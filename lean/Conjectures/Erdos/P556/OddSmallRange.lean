import Conjectures.Erdos.P556.NineBlocks
import Conjectures.Erdos.P556.OddFamilies
import Conjectures.Erdos.P556.OddTeenSeed
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- NineLarge
section
namespace Erdos556.Nine.Large
open Core Repair Detour Finset
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P Q : List (Vertex 33)} {x a d u v z : Vertex 33}

def Green (c : Coloring 33) (g : Color) (u v : Vertex 33) := c.color u v = g

structure Trial (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (x a d : Vertex 33) (P : List (Vertex 33)) : Prop where
  seed : Seed c g B L R P a d
  len : P.length=4 ∨ P.length=6
  outside : B x=false
  first : c.color x a=g
  last : c.color d x=g
  blocked : ∀ Q : List (Vertex 33), Q.Nodup → Q ⊆ verts B → Q.length=P.length+2 →
    (x :: (Q ++ [x])).IsChain (Green c g) → False

def tip (P : List (Vertex 33)) (b : Bool) := if b then 0 else P.length+1

def extra (c : Coloring 33) (g : Color) (x z : Vertex 33) :=
  if c.color z x=g then 1 else (0 : Nat)

def hits (c : Coloring 33) (g : Color) (L : Mask 33) (P : List (Vertex 33)) (x z : Vertex 33) :=
  let A := (labels c g P z).image fun i => i.val+1
  if c.color z x=g then insert (tip P (L z)) A else A

def wt (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (x z : Vertex 33) :=
  count c g P z + extra c g x z

def point (P : List (Vertex 33)) (x : Vertex 33) (i : Nat) :=
  if i=0 then x else P[i-1]?.getD x

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem hitCard : #(hits c g L P x z) = wt c g P x z := by
  have ne : tip P (L z) ∉ (labels c g P z).image (fun i => i.val+1) := by
    intro m
    obtain ⟨i,_,e⟩ := mem_image.mp m
    unfold tip at e;split at e <;> omega
  have inj : Function.Injective (fun i : Fin P.length => i.val+1) :=
    fun _ _ e => Fin.ext (Nat.succ.inj e)
  unfold hits wt count extra
  dsimp only
  split <;> simp [card_insert_of_notMem ne,card_image_of_injective _ inj]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem oldHit {i : Fin P.length} (m : i ∈ labels c g P z) :
    i.val+1 ∈ hits c g L P x z := by
  unfold hits
  dsimp only
  split
  · exact mem_insert_of_mem (mem_image_of_mem _ m)
  · exact mem_image_of_mem _ m

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem label {i : Nat} (mz : z ∈ exterior B P) (m : i ∈ hits c g L P x z) :
    i ≤ P.length+1 ∧ (L z=true ↔ i % 2=0) ∧ c.color z (point P x i)=g := by
  have l := t.len
  have old (j : Fin P.length) (hj : j ∈ labels c g P z) :
      j.val+1 ≤ P.length+1 ∧ (L z=true ↔ (j.val+1) % 2=0) ∧
        c.color z (point P x (j.val+1))=g := by
    obtain ⟨b,o⟩ := mem_sdiff.mp mz
    have e := (mem_filter.mp hj).2
    have u := t.seed.acrossCore (List.mem_toFinset.mp b) (t.seed.sub (P.get_mem j))
      (fun eq => o (List.mem_toFinset.mpr (eq.symm ▸ P.get_mem j))) e
    have p := t.seed.atLabel j
    refine ⟨by omega,?_,by simpa [point,List.getElem?_eq_getElem j.isLt] using e⟩
    revert p u
    cases L z <;> cases L (P.get j) <;> simp <;> omega
  unfold hits at m
  dsimp only at m
  split at m
  · rename_i adj
    rcases mem_insert.mp m with rfl|m
    · cases s : L z <;> simp [tip,point,adj];omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact old j hj
  obtain ⟨j,hj,rfl⟩ := mem_image.mp m
  exact old j hj

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem splice (sub : ∀ y ∈ Q, y ∈ exterior B P)
    (nd : Q.Nodup) (chain : Q.IsChain (Green c g))
    {i j : Fin Q.length} {r s : Nat} (lt : i.val<j.val)
    (eq : s + i.val = r + j.val)
    (hr : r ∈ hits c g L P x (Q.get i)) (hs : s ∈ hits c g L P x (Q.get j)) : False := by
  obtain ⟨_,_,e⟩ := t.label (sub _ (Q.get_mem i)) hr
  obtain ⟨sl,_,f⟩ := t.label (sub _ (Q.get_mem j)) hs
  have rl : r ≤ P.length := by omega
  let A := P.take r
  let M := (Q.take (j.val+1)).drop i.val
  let D := P.drop (s-1)
  have ma : A ⊆ P := fun _ h => List.mem_of_mem_take h
  have mm : M ⊆ Q := fun _ h => List.mem_of_mem_take (List.mem_of_mem_drop h)
  have md : D ⊆ P := fun _ h => List.mem_of_mem_drop h
  have sep : ∀ y ∈ M, y ∉ P := fun y m n =>
    (mem_sdiff.mp (sub y (mm m))).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro z h k
    obtain ⟨u,hu,p⟩ := List.mem_iff_getElem.mp h
    obtain ⟨w,hw,q⟩ := List.mem_iff_getElem.mp k
    unfold A at hu p
    unfold D at hw q
    rw [List.getElem_take] at p
    rw [List.getElem_drop] at q
    have := (List.getElem_inj t.seed.nd).mp (p.trans q.symm)
    rw [List.length_take] at hu
    omega
  have na : A.Nodup := t.seed.nd.sublist (List.take_sublist _ _)
  have dn : D.Nodup := t.seed.nd.sublist (List.drop_sublist _ _)
  have nm : M.Nodup := (nd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have la : (x::A).getLast?=some (point P x r) := by
    cases r with
    | zero => rfl
    | succ r =>
      have ne : A ≠ [] := by intro h; have y := List.length_take_of_le rl; change A.length=_ at y;rw [h,List.length_nil] at y;omega
      rw [List.getLast?_cons,List.getLast?_eq_getLast_of_ne_nil ne]
      have e : A.getLast?=some (point P x (r+1)) := by
        simp [A,point,List.getLast?_take,List.getElem?_eq_getElem (show r<P.length by omega)]
      rw [List.getLast?_eq_getLast_of_ne_nil ne] at e
      exact e
  have fm : M.head?=some (Q.get i) := by
    simp [M,List.head?_drop,show i.val<j.val+1 by omega]
  have lm : M.getLast?=some (Q.get j) := by
    simp [M,List.getLast?_drop,List.getLast?_take,List.length_take_of_le j.isLt,
      show ¬j.val+1 ≤ i.val by omega]
  have fd : (D++[x]).head?=some (point P x s) := by
    by_cases p : s=P.length+1
    · simp [D,p,point]
    simp [D,List.head?_append,List.head?_drop,point,show s ≠ 0 by omega,
      List.getElem?_eq_getElem (show s-1<P.length by omega)]
  have left : (x::A).IsChain (Green c g) := by
    apply List.isChain_cons.mpr
    refine ⟨?_,t.seed.chain.take _⟩
    intro y hy
    cases r with
    | zero => simp [A] at hy
    | succ r =>
      have h : y=a := by simpa [A,List.head?_take,t.seed.head,eq_comm] using hy
      exact h.symm ▸ t.first
  have right : (D++[x]).IsChain (Green c g) := by
    have c' : (P++[x]).IsChain (Green c g) :=
      List.isChain_append.mpr ⟨t.seed.chain,by simp,by simpa [t.seed.last,Green] using t.last⟩
    simpa [D,List.drop_append_of_le_length (by omega : s-1 ≤ P.length)] using c'.drop (s-1)
  apply t.blocked ((A++M)++D)
  · apply (na.append nm (fun _ u m => sep _ m (ma u))).append dn
    intro y h k
    rcases List.mem_append.mp h with u|u
    · exact dis u k
    · exact sep _ u (md k)
  · intro y h
    rcases List.mem_append.mp h with u|u
    · rcases List.mem_append.mp u with m|m
      · exact t.seed.sub (ma m)
      · exact List.mem_toFinset.mp (mem_sdiff.mp (sub y (mm m))).1
    exact t.seed.sub (md u)
  · simp only [A,M,D,List.length_append,List.length_take,List.length_drop];omega
  · have start : ((x::A) ++ M).IsChain (Green c g) :=
      List.isChain_append.mpr ⟨left,(chain.take _).drop _,
        by simpa [Green,la,fm] using (c.symmetric _ _).trans e⟩
    have all : (((x::A) ++ M) ++ (D++[x])).IsChain (Green c g) :=
      List.isChain_append.mpr ⟨start,right,by rw [List.getLast?_append,lm,fd];simpa [Green] using f⟩
    simpa using all

omit t in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem parity {T : List (Vertex 33)} (hd : T.head? = some z)
    (chain : T.IsChain (fun i j => L i ≠ L j))
    (i : Fin T.length) : L (T.get i) = L z ↔ i.val % 2 = 0 := by
  obtain ⟨i,hi⟩ := i
  rw [List.get_eq_getElem]
  change L T[i] = L z ↔ i % 2 = 0
  induction i with
  | zero =>
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd]
    simp
  | succ i ih =>
    have e := List.isChain_iff_getElem.mp chain i hi
    specialize ih (by omega)
    revert e ih
    cases L T[i] <;> cases L T[i+1] <;> cases L z <;> simp <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem oriented (sub : ∀ y ∈ Q, y ∈ exterior B P)
    (nd : Q.Nodup) (chain : Q.IsChain (Green c g)) (n : Q ≠ [])
    (flag : Q.length % 2=0 → L (Q.head n)=true) :
    2*(Q.map (wt c g P x)).sum + 1 ≤ P.length + 2 + Q.length := by
  let i0 := Q.head n
  let D := Finset.univ.sigma fun i : Fin Q.length => hits c g L P x (Q.get i)
  have size : #D = (Q.map (wt c g P x)).sum := by
    unfold D
    rw [card_sigma]
    simp_rw [hitCard]
    rw [←List.sum_toFinset _ nd]
    apply Finset.sum_bij (fun i _ => Q.get i)
    · exact fun i _ => List.mem_toFinset.mpr (Q.get_mem i)
    · intro i _ j _ e
      exact Fin.ext ((List.getElem_inj nd).mp e)
    · intro y hy
      obtain ⟨i,e⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hy)
      exact ⟨i,mem_univ _,e⟩
    · intro i _;rfl
  have cross : Q.IsChain (fun i j => L i ≠ L j) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have core (y) (hy : y ∈ Q) := List.mem_toFinset.mp (mem_sdiff.mp (sub _ hy)).1
    exact t.seed.acrossCore (core _ (List.getElem_mem _)) (core _ (List.getElem_mem _))
      (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj nd).mp eq))
      (List.isChain_iff_getElem.mp chain i hi)
  let shift := fun (z : (Σ _ : Fin Q.length, Nat)) => z.2 + (Q.length-1-z.1.val)
  have same (i : Fin Q.length) (j : Nat) (h : j ∈ hits c g L P x (Q.get i)) :
      j % 2=i.val % 2 ↔ L i0=true := by
    have p := parity (List.head?_eq_some_head n) cross i
    have q := (t.label (sub _ (Q.get_mem i)) h).2.1
    change L (Q.get i) = L i0 ↔ _ at p
    revert p q
    cases L (Q.get i) <;> cases L i0 <;> simp <;> omega
  have ar : #D ≤ (P.length+1+Q.length)/2 := by
    rw [← card_range ((P.length+1+Q.length)/2)]
    apply card_le_card_of_injOn (fun z => shift z/2)
    · rintro ⟨i,j⟩ e
      have u := (t.label (sub _ (Q.get_mem i)) (mem_sigma.mp e).2).1
      change j ≤ _ at u
      apply mem_range.mpr
      change (j+(Q.length-1-i.val))/2 < _
      have := t.len
      by_cases ev : Q.length % 2=0
      · have m := (same i j (mem_sigma.mp e).2).mpr (flag ev)
        omega
      omega
    · rintro ⟨i,j⟩ e ⟨k,l⟩ f eq
      have a : j ∈ hits c g L P x (Q.get i) := (mem_sigma.mp e).2
      have b : l ∈ hits c g L P x (Q.get k) := (mem_sigma.mp f).2
      have p := same i j a
      have q := same k l b
      change (j+(Q.length-1-i.val))/2=(l+(Q.length-1-k.val))/2 at eq
      have u : j+k.val=l+i.val := by
        by_cases r : L i0=true
        · have := p.mpr r;have := q.mpr r
          omega
        · have := mt p.mp r;have := mt q.mp r
          omega
      rcases lt_trichotomy i.val k.val with r|r|r
      · exact False.elim (t.splice sub nd chain r u.symm a b)
      · have ik : i=k := Fin.ext r
        subst k; rw [show j=l by omega]
      · exact False.elim (t.splice sub nd chain r u b a)
  rw [size] at ar;omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shifts (sub : ∀ y ∈ Q, y ∈ exterior B P)
    (nd : Q.Nodup) (chain : Q.IsChain (Green c g)) :
    2*(Q.map (wt c g P x)).sum + 1 ≤ P.length + 2 + Q.length := by
  by_cases n : Q=[]
  · simp [n]
  by_cases flag : Q.length % 2=0 → L (Q.head n)=true
  · exact t.oriented sub nd chain n flag
  push Not at flag
  have cross : Q.IsChain (fun i j => L i ≠ L j) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have core (y) (hy : y ∈ Q) := List.mem_toFinset.mp (mem_sdiff.mp (sub _ hy)).1
    exact t.seed.acrossCore (core _ (List.getElem_mem _)) (core _ (List.getElem_mem _))
      (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj nd).mp eq))
      (List.isChain_iff_getElem.mp chain i hi)
  have r : Q.reverse ≠ [] := by simpa using n
  have p : L (Q.reverse.head r)=true := by
    have pos := List.length_pos_of_ne_nil n
    have z := parity (List.head?_eq_some_head n) cross ⟨Q.length-1,by omega⟩
    rw [List.head_reverse,List.getLast_eq_getElem]
    have k := flag.1
    have ne : L Q[Q.length-1] ≠ L (Q.head n) := fun e => by have := z.mp e;simp at this;omega
    have e := flag.2
    revert ne e
    cases L Q[Q.length-1] <;> cases L (Q.head n) <;> simp
  have s := t.oriented (Q:=Q.reverse) (fun _ m => sub _ (List.mem_reverse.mp m))
    (List.nodup_reverse.mpr nd)
    (List.isChain_reverse.mpr (chain.imp fun i j e => (c.symmetric j i).trans e)) r (fun _ => p)
  rwa [List.map_reverse,List.sum_reverse,List.length_reverse] at s
end Trial

namespace Dual
open PPDC.Dual
variable {V : Type} [DecidableEq V] (a : V → Nat)

def tariff : PPDC.Dual.Price V where
  b x := (a x : Int)-1
  e x y := (a x : Int)+a y-1
  symm _ _ := by omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem listValue (p : List V) (ne : p ≠ []) :
    value (tariff a) p = 2 * ((p.map a).sum : Int) - p.length - 1 := by
  induction p with
  | nil => contradiction
  | cons u p ih =>
    cases p with
    | nil => simp [value,PPDC.Dual.links,term,tariff];omega
    | cons v r =>
      specialize ih (by simp)
      unfold value at ih ⊢
      rw [PPDC.Dual.links]
      simp only [List.head?_cons,List.getLast?_cons_cons,term,Option.elim_some,
        tariff,List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons] at ih ⊢
      omega

def rebate : PPDC.Dual.Price V where
  b x := (↑(a x - 1) : Int)
  e := (tariff a).e
  symm := (tariff a).symm

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem trim (u : V) (q : List V) (zero : a u=0) :
    value (rebate a) (u::q) ≤ value (rebate a) q := by
  cases q with
  | nil => simp [value,term,rebate,tariff,PPDC.Dual.links,zero]
  | cons v q =>
    unfold value
    rw [PPDC.Dual.links]
    simp only [List.head?_cons,List.getLast?_cons_cons,term,Option.elim_some,
      rebate,tariff,zero]
    omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem capValue (G : SimpleGraph V) (l : Nat)
    (cost : ∀ p : List V, p.Nodup → p.IsChain G.Adj →
      2*(p.map a).sum+1 ≤ l+2+p.length) :
    capped (rebate a) G l := by
  intro p nd ch
  induction h : p.length using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    have step (r : List V) (le : r.length<p.length) (n : r.Nodup) (c : r.IsChain G.Adj) :=
      ih r.length (by omega) r n c rfl
    cases p with
    | nil => simp [value,term,PPDC.Dual.links]
    | cons u q =>
      by_cases z : a u=0
      · exact (trim a u q z).trans (step q (by simp) nd.of_cons ch.tail)
      let p := u::q
      have nz : p ≠ [] := by simp [p]
      let v := p.getLast nz
      obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp
        (show p.reverse.head?=some v by rw [List.head?_reverse,List.getLast?_eq_some_getLast nz])
      by_cases y : a v=0
      · have nc : p.reverse.IsChain G.Adj := List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)
        have nn := List.nodup_reverse.mpr nd
        change p.reverse.Nodup at nn
        rw [hr] at nc nn
        have le := congrArg List.length hr
        simp only [List.length_reverse,List.length_cons,p] at le
        rw [← value_reverse]
        change value _ p.reverse ≤ _
        rw [hr]
        exact (trim a v r y).trans (step r (by rw [List.length_cons];omega) nn.of_cons nc.tail)
      have change' : value (rebate a) p = value (tariff a) p := by
        unfold value
        rw [List.getLast?_eq_some_getLast nz]
        change term _ (some u) + _ + term _ (some v) = term _ (some u) + _ + term _ (some v)
        simp only [term,Option.elim_some,rebate,tariff]
        omega
      change value _ p ≤ _
      rw [change',listValue a p nz]
      have := cost p nd ch
      omega
end Dual

def bill (c : Coloring 33) (g : Color) (L : Mask 33)
    (a : Vertex 33 → Nat) (u v : Vertex 33) :=
  if L u ≠ L v ∧ c.color u v=g then a u + a v - 1 else 0

def keep (c : Coloring 33) (g : Color) (L : Mask 33) (a : Vertex 33 → Nat) (U : Group) :
    SimpleGraph U where
  Adj u v := 0 < bill c g L a u v
  symm := ⟨by
    intro u v
    unfold bill
    simp only [ne_comm (a:=L u),c.symmetric u v,Nat.add_comm (a u)]
    exact id⟩
  loopless := ⟨fun _ e => by simp [bill] at e⟩

instance keepDec (c : Coloring 33) (g : Color) (L : Mask 33) (a : Vertex 33 → Nat)
    (U : Group) : DecidableRel (keep c g L a U).Adj :=
  fun u v => inferInstanceAs (Decidable (0 < bill c g L a u v))

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

open PPDC.Dual in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem paid :
    let U := exterior B P
    let f := wt c g P x
    2*(∑ z ∈ U, (f z - 1)) + (∑ z ∈ U, ∑ y ∈ U, bill c g L f z y) ≤
      P.length * #U := by
  intro U f
  let G := keep c g L f U
  let A := fun u : U => f u
  have cap : capped (Dual.rebate A) G P.length := by
    apply Dual.capValue
    intro Q nd ch
    have sub (y) (hy : y ∈ Q.map Subtype.val) : y ∈ exterior B P := by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact v.property
    have chain : (Q.map Subtype.val).IsChain (Green c g) := by
      rw [List.isChain_map]
      apply ch.imp
      intro i j e
      change 0 < bill c g L f i j at e
      unfold bill at e;split at e
      · exact ‹_ ∧ _›.2
      · omega
    have ss := t.shifts sub (nd.map Subtype.val_injective) chain
    rw [List.map_map,List.length_map] at ss
    exact ss
  have edge (u v : U) :
      (if G.Adj u v then (Dual.rebate A).e u v else 0) = (bill c g L f u v : Int) := by
    change (if 0 < bill c g L f u v then ((f u : Int)+f v-1) else 0) = _
    unfold bill;split_ifs <;> omega
  have d := dual_bound (Dual.rebate A) G _ cap
  unfold score at d
  simp_rw [edge] at d
  rw [Fintype.card_coe] at d
  have first : (∑ z ∈ U, (f z-1)) = ∑ z : U, (A z-1) := sum_subtype U (fun _ => Iff.rfl) _
  have second : (∑ z ∈ U, ∑ y ∈ U, bill c g L f z y) =
      ∑ z : U, ∑ y : U, bill c g L f z y := by
    rw [sum_subtype U (p:=fun z => z ∈ U) (fun _ => Iff.rfl)]
    exact sum_congr rfl fun z _ => sum_subtype U (fun _ => Iff.rfl) _
  rw [first,second]
  simp only [Dual.rebate,← mul_sum] at d
  exact_mod_cast d
end Trial

def happy (f : Vertex 33 → Nat) (U : Group) := U.filter fun y => 0 < f y

def deg (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) (i : Vertex 33) :=
  ∑ j ∈ U, arc c g L i j

def loss (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) :=
  ∑ i ∈ U, (4-deg c g L U i)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem billSum (U : Group) (c : Coloring 33) (g : Color) (L : Mask 33)
    (f : Vertex 33 → Nat) :
    (∑ z ∈ U, ∑ y ∈ U, bill c g L f z y) =
      2*(∑ z ∈ U, (f z - 1)*deg c g L U z) +
      links c g L (happy f U) (happy f U) := by
  let w := fun z t => (f z - 1)*arc c g L z t
  let b := fun z t => if 0 < f z then if 0 < f t then arc c g L z t else 0 else 0
  have val : ∀ z t, bill c g L f z t = w z t + w t z + b z t := by
    intro z t
    unfold w b
    rw [arcSym c g L t z]
    unfold bill arc
    split_ifs <;> simp <;> omega
  have e : (∑ z ∈ U, ∑ t ∈ U, b z t) = links c g L (happy f U) (happy f U) := by
    simp only [links,happy,Finset.sum_filter,b,Finset.sum_ite_irrel,Finset.sum_const_zero]
  have j : (∑ z ∈ U, ∑ t ∈ U, w t z) = ∑ z ∈ U, ∑ t ∈ U, w z t := Finset.sum_comm
  have k : (∑ z ∈ U, ∑ t ∈ U, w z t) =
      ∑ z ∈ U, (f z - 1)*deg c g L U z := by
    simp only [w,deg,Finset.mul_sum]
  simp only [val,Finset.sum_add_distrib]
  rw [e,j,k,two_mul]

def hot (c : Coloring 33) (g : Color) (B L : Mask 33) (x : Vertex 33)
    (P : List (Vertex 33)) (b : Bool) := shore (happy (wt c g P x) (exterior B P)) L b

def ice (c : Coloring 33) (g : Color) (B L : Mask 33) (x : Vertex 33)
    (P : List (Vertex 33)) (b : Bool) :=
  shore ((exterior B P).filter fun z => ¬0 < wt c g P x z) L b

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem charge :
    let U := exterior B P
    let X := hot c g B L x P true
    let Y := hot c g B L x P false
    let A := ∑ z ∈ U, count c g P z
    let J := ∑ z ∈ U, extra c g x z
    5*(A+J) + links c g L X Y ≤ P.length/2 * (#U+loss c g L U) + 5*(#X+#Y) := by
  intro U X Y A J
  let f := wt c g P x
  let V := happy f U
  let h := P.length/2
  have cap (i) (hi : i ∈ U) : f i-1 ≤ h := by
    have d := t.seed.countBound hi
    have l := t.len
    unfold f wt extra h
    unfold Seed.threshold at d
    split at d <;> split <;> omega
  have pointwise (i) (hi : i ∈ U) :
      5*(f i-1) ≤ (f i-1) + (f i-1)*deg c g L U i + h*(4-deg c g L U i) := by
    have m := Nat.mul_le_mul_right (4-deg c g L U i) (cap i hi)
    have n := Nat.mul_le_mul_left (f i-1) (show 4 ≤ deg c g L U i + (4-deg c g L U i) by omega)
    rw [Nat.mul_add] at n
    omega
  have sum := sum_le_sum pointwise
  simp only [sum_add_distrib,← mul_sum] at sum
  have ids : (∑ i ∈ U, (f i-1)) + (#X+#Y) = A+J := by
    have eq : #V = #X+#Y := by
      obtain ⟨ap,u⟩ := splitShore V L
      exact (congrArg Finset.card u.symm).trans (card_union_of_disjoint ap)
    rw [←eq]
    unfold V happy A J
    rw [card_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold f wt;split <;> omega
  have paid' := t.paid
  dsimp only at paid'
  rw [billSum] at paid'
  have cuts : links c g L V V=2*links c g L X Y := acrossSum c g L V
  change 2*(∑ z ∈ U, (f z-1)) +
    (2*(∑ z ∈ U,(f z-1)*deg c g L U z) + links c g L V V) ≤ P.length * #U at paid'
  have len : P.length=2*h := by have := t.len;unfold h;omega
  rw [len,Nat.mul_assoc] at paid'
  change _ ≤ h*(#U + _) + _
  unfold loss
  rw [Nat.mul_add h]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem eraseBound {U : Group} (inc : U ⊆ (verts B).toFinset) (lt : #U < size B) :
    4*size B + 1 + e c g (restrict U) ≤ e c g B + 4*#U := by
  let K := (verts B).toFinset \ U
  have sep : Apart (restrict U) (restrict K) := fun _ m =>
    decide_eq_false fun h => (mem_sdiff.mp h).2 (of_decide_eq_true m)
  have eq : join (restrict U) (restrict K) = B := by
    have b := union_sdiff_of_subset inc
    funext i
    have iff := Finset.ext_iff.mp b i
    simp only [join,Detour.restrict,K]
    apply Bool.eq_iff_iff.mpr
    simp at iff ⊢;tauto
  have sz := size_join sep
  rw [eq,sizeRestrict] at sz
  have opt := t.seed.core.opt
  rw [←eq] at opt
  have bound := bip_deletion opt sep (by omega)
  have total := e_join c g sep
  rw [eq] at total
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem totals :
    let U := exterior B P
    let A := ∑ z ∈ U, count c g P z
    let J := ∑ z ∈ U, extra c g x z
    let C := e c g (restrict P.toFinset)
    let V := links c g L (shore U L true) (shore U L false)
    P.length + #U = size B ∧ e c g B = C+A+V ∧
    4*P.length+1+loss c g L U ≤ C+A ∧
    contacts c x g (verts B) = J+contacts c x g P := by
  intro U A J C V
  let W := P.toFinset
  have sub : W ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (t.seed.sub (List.mem_toFinset.mp m))
  have us : U ⊆ (verts B).toFinset := Finset.sdiff_subset
  have ap : Disjoint U W := Finset.sdiff_disjoint
  have sep : Apart (restrict U) (restrict W) := fun _ m =>
    decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  have eq : join (restrict U) (restrict W) = B := by
    funext i
    cases h : B i <;> by_cases m : i ∈ P
    · exact False.elim (Bool.false_ne_true (h.symm.trans (mem_verts.mp (t.seed.sub m))))
    all_goals simp [join,Detour.restrict,U,W,exterior,h,m]
  have len : size (restrict W) = P.length := (sizeRestrict _).trans
    (List.toFinset_card_of_nodup t.seed.nd)
  have sizeEq := size_join sep
  rw [eq,len,sizeRestrict] at sizeEq
  have cutEq : cut c g (restrict U) (restrict W) = A := by
    rw [t.seed.cutLinks ap us sub]
    apply Finset.sum_congr rfl
    intro i m
    rw [pathCount c g i t.seed.nd]
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,
      fun p => ⟨p.1,t.seed.acrossCore (List.mem_toFinset.mp (us m)) (List.mem_toFinset.mp (sub p.1))
        (fun h => Finset.disjoint_left.mp ap m (h.symm ▸ p.1)) p.2,p.2⟩⟩
  have total := e_join c g sep
  rw [eq,t.seed.induced us,cutEq] at total
  change e c g B = V+C+A at total
  refine ⟨by omega,by omega,?_,?_⟩
  · let Z := U.filter fun i => deg c g L U i < 4
    let T := U \ Z
    have zs : Z ⊆ U := filter_subset ..
    have ts : T ⊆ U := sdiff_subset
    have lengths : #T + #Z=#U := card_sdiff_add_card_eq_card zs
    have q := t.len
    have cut := t.eraseBound (ts.trans us) (by omega)
    have id : loss c g L U + links c g L Z U = 4*#Z := by
      have small : (∑ i ∈ Z, (4-deg c g L U i)) = loss c g L U := by
        apply sum_subset zs
        intro i hi hn
        exact Nat.sub_eq_zero_of_le (le_of_not_gt fun e => hn (mem_filter.mpr ⟨hi,e⟩))
      rw [← small,Nat.mul_comm 4,← Nat.nsmul_eq_mul,←sum_const]
      unfold links
      rw [←sum_add_distrib]
      exact sum_congr rfl fun i hi => Nat.sub_add_cancel (Nat.le_of_lt (mem_filter.mp hi).2)
    have dis : Disjoint Z T := disjoint_sdiff
    have un : Z ∪ T=U := union_sdiff_of_subset zs
    have whole := linksSplit c g L dis
    rw [un,acrossSum c g L U,acrossSum c g L T,←t.seed.induced (ts.trans us)] at whole
    have eqz := linksAdd c g L dis Z
    rw [un,linksSym c g L U Z,linksSym c g L T Z] at eqz
    unfold V at *
    omega
  · have cnt (D : List (Vertex 33)) (nd : D.Nodup) :
        contacts c x g D = ∑ z ∈ D.toFinset, extra c g x z := by
      unfold contacts
      rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (nd.filter _),
        List.toFinset_filter,card_filter]
      exact sum_congr rfl fun i _ => by simp [extra,c.symmetric x i]
    rw [cnt _ (distinctVerts _),cnt _ t.seed.nd,← sdiff_union_of_subset sub]
    exact sum_union ap
end Trial
end Erdos556.Nine.Large
end

-- NineLargeSeed
section
namespace Erdos556.Nine

open Core Repair Detour Detour.Start

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {U V X Y : Group} {a d i j x y : Vertex 33} {P : List (Vertex 33)}

namespace LargeSeed

open Price

private def exteriorOrder (q : Nat) := 27-q
private def test27 (q X Y : Nat) : Prop :=
  r q ≤ X → Price.y q ≤ Y → X+Y ≤ exteriorOrder q → T q ≤ h q*X + H q*Y →
  3*((exteriorOrder q-mx q X-my q Y)*(exteriorOrder q-mx q X-my q Y)) +
    8*min (X*(Y-Price.y q)) (Y*(X-r q)) + 4*((H q-1)*exteriorOrder q) + 12*(X+Y) <
  12*(137-h q*H q) + 12*((X-mx q X)*(Y-my q Y))

private instance (q X Y : Nat) : Decidable (test27 q X Y) := by unfold test27; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem allRows : ∀ q : Fin 3, ∀ X Y : Fin 24, test27 (q.val+4) X.val Y.val := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem square (a b : Nat) : 4*(a*b) ≤ (a+b)*(a+b) := by
  rcases Nat.le_total a b with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w b]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem blocked27 {q m X Y u v A E Z : Nat}
    (ql : 4 ≤ q) (qh : q ≤ 6) (hi : q+m = 27)
    (parts : m = X+u+Y+v)
    (left : r q ≤ X) (right : Price.y q ≤ Y)
    (floor : T q ≤ A) (cap : A ≤ h q*X + H q*Y)
    (profit : 137-h q*H q ≤ A+E+Z)
    (positive : E ≤ min (X*(Y-Price.y q)) (Y*(X-r q)))
    (zero : Z ≤ u*v+u*(Y-my q Y)+(X-mx q X)*v)
    (contact : 3*A+E ≤ (H q-1)*m + 3*(X+Y)) : False := by
  have row : test27 q X Y := by
    have t := allRows ⟨q-4,by omega⟩ ⟨X,by omega⟩ ⟨Y,by omega⟩
    change test27 (q-4+4) X Y at t
    rwa [Nat.sub_add_cancel ql] at t

  have mn : m = exteriorOrder q := by unfold exteriorOrder; omega
  specialize row left right (by omega) (floor.trans cap)
  let d := mx q X + my q Y
  have eq : u+(X-mx q X)+(v+(Y-my q Y)) = m-d := by
    unfold d mx my
    omega
  have sq := square (u+(X-mx q X)) (v+(Y-my q Y))
  rw [eq,Nat.add_mul,Nat.mul_add u,Nat.mul_add (X-mx q X)] at sq
  have a : m - mx q X - my q Y = m - d := by unfold d; omega
  rw [←mn,a] at row
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem coreEdges (s : Seed c g B L R P x y) (dense : 137 ≤ e c g B) :
    let U := exterior B P
    let A := ∑ i ∈ U, count c g P i
    P.length + U.card = size B ∧ Price.T P.length ≤ A ∧
    137 - Price.h P.length*Price.H P.length ≤ A + links c g L (shore U L true) (shore U L false) := by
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
    rw [Seed.threshold,k] at v
    exact v
  exact Nat.add_le_add (bd true) (bd false)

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
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem notBlocked (s : Seed c g B L R P x y)
    (hi : size B = 27) (dense : 137 ≤ e c g B) : False := by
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
  obtain ⟨len,floor,total⟩ := coreEdges s dense
  change P.length + U.card = size B at len
  change 137 - Price.h P.length*Price.H P.length ≤ A + links c g L (shore U L true) (shore U L false) at total
  rw [ed,←Nat.add_assoc] at total
  apply blocked27 (A := A) s.low s.high (by omega) parts
    (s.activeFloor true) (s.activeFloor false) floor (activeCap s) total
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

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem extend27 (s : Setup c g B L R) (hi : size B = 27) (dense : 137 ≤ e c g B)
    (first : x ∈ verts L) {q : Nat} (low : 4 ≤ q) (high : q ≤ 6)
    (p : PathOn c g B x y q) : PathOn c g B x y (q+2) := by
  obtain ⟨P,nd,sub,rfl,hd,tl,ch⟩ := p
  by_contra no
  exact notBlocked ⟨s,mem_verts.mp first,nd,sub,hd,tl,ch,low,high,no⟩ hi dense

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem bridge (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    {z t w : Vertex 33} (mz : z ∈ rest L a d)
    (u : t ∈ N c g (allV R) a) (v : w ∈ N c g (allV R) d)
    (zt : c.color z t = g) (zw : c.color z w = g) : t = w := by
  obtain ⟨zd,h⟩ := Finset.mem_erase.mp mz
  obtain ⟨za,ml⟩ := Finset.mem_erase.mp h
  obtain ⟨mt,at'⟩ := Finset.mem_filter.mp u
  obtain ⟨mw,dw⟩ := Finset.mem_filter.mp v
  by_contra bad
  refine no ⟨[a,t,z,w,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha mt,Ne.symm za,apart s ha mw,ne,(apart s ml mt).symm,bad,
      (apart s hd mt).symm,apart s ml mw,zd,(apart s hd mw).symm]
  · simp [List.cons_subset,inB s ha,inB s hd,inB s ml,inB (Ear.flipSetup s) mt,
      inB (Ear.flipSetup s) mw]
  · simp [at',(c.symmetric _ _).trans zt,zw,(c.symmetric _ _).trans dw]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem largeUnion (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    (small : size L ≤ 16) :
    6 ≤ (N c g (allV R) a ∪ N c g (allV R) d).card := by
  let A := N c g (allV R) a
  let D := N c g (allV R) d
  let T := rest L a d
  by_contra! bad
  have aa : 5 ≤ A.card := deg s ha
  have dd : 5 ≤ D.card := deg s hd
  change (A ∪ D).card < 6 at bad
  have eq : A = D :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₂ := D)) (by omega)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm
  have low : A.card*3 ≤ edges c g A T := by
    rw [←smul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun _ m => remDegree s _ _ (Finset.mem_filter.mp m).1)
  have upper : edges c g T A ≤ T.card := by
    rw [←Nat.mul_one T.card,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro z m
    apply Finset.card_le_one.mpr
    intro t ht w hw
    obtain ⟨u,p⟩ := Finset.mem_filter.mp ht
    obtain ⟨v,q⟩ := Finset.mem_filter.mp hw
    exact bridge s ha hd ne no m u (show w ∈ D by rw [←eq]; exact v) p q
  rw [swap] at low
  have len : T.card+2 = size L := remSize ha hd ne
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem missing (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    {z : Vertex 33} (mz : z ∈ rest L a d) :
    let A := N c g (allV R) a
    let D := N c g (allV R) d
    let Z := N c g (allV R) z
    Z.card + (if size L ≤ 16 then 5 else 4) ≤ size R ∧
    (¬Disjoint Z A → Z.card + D.card ≤ size R + 1) ∧
    (¬Disjoint Z D → Z.card + A.card ≤ size R + 1) := by
  intro A D Z
  have sum : ∀ V, V ⊆ allV R → V.card + Z.card ≤ size R + (Z ∩ V).card := by
    intro V sub
    have e := Finset.card_union_add_card_inter Z V
    have k : (Z ∪ V).card ≤ size R :=
      (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) sub)).trans
        (allSize R).le
    omega
  have ar : A ⊆ allV R := Finset.filter_subset _ _
  have dr : D ⊆ allV R := Finset.filter_subset _ _
  have aa : 5 ≤ A.card := deg s ha
  have dd : 5 ≤ D.card := deg s hd
  have eq : ∀ i ∈ Z ∩ A, ∀ j ∈ Z ∩ D, i = j := by
    intro i m j n
    obtain ⟨p,u⟩ := Finset.mem_inter.mp m
    obtain ⟨q,v⟩ := Finset.mem_inter.mp n
    exact bridge s ha hd ne no mz u v (Finset.mem_filter.mp p).2 (Finset.mem_filter.mp q).2
  have first : ¬Disjoint Z A → Z.card + D.card ≤ size R + 1 := by
    intro hit
    obtain ⟨i,m,u⟩ := Finset.not_disjoint_iff.mp hit
    have e := eq i (Finset.mem_inter.mpr ⟨m,u⟩)
    have k := (Finset.card_le_one (s := Z ∩ D)).mpr
      (fun _ p _ q => (e _ p).symm.trans (e _ q))
    have := sum D dr
    omega
  have last : ¬Disjoint Z D → Z.card + A.card ≤ size R + 1 := by
    intro hit
    obtain ⟨j,m,v⟩ := Finset.not_disjoint_iff.mp hit
    have e := fun i u => eq i u j (Finset.mem_inter.mpr ⟨m,v⟩)
    have k := (Finset.card_le_one (s := Z ∩ A)).mpr
      (fun _ p _ q => (e _ p).trans (e _ q).symm)
    have := sum A ar
    omega
  refine ⟨?_,first,last⟩
  by_cases l : Disjoint Z A
  · have e := sum A ar
    rw [Finset.disjoint_iff_inter_eq_empty.mp l,Finset.card_empty] at e
    split <;> omega
  by_cases r : Disjoint Z D
  · have e := sum D dr
    rw [Finset.disjoint_iff_inter_eq_empty.mp r,Finset.card_empty] at e
    split <;> omega
  split
  · rename_i small
    have big : 6 ≤ (A ∪ D).card := largeUnion s ha hd ne no small
    obtain ⟨i,m,u⟩ := Finset.not_disjoint_iff.mp l
    obtain ⟨j,n,v⟩ := Finset.not_disjoint_iff.mp r
    have t : i ∈ Z ∩ A := Finset.mem_inter.mpr ⟨m,u⟩
    have w : j ∈ Z ∩ D := Finset.mem_inter.mpr ⟨n,v⟩
    have all : ∀ k ∈ Z ∩ (A ∪ D), k = j := by
      intro k mk
      obtain ⟨p,q⟩ := Finset.mem_inter.mp mk
      rcases Finset.mem_union.mp q with a|d
      · exact eq k (Finset.mem_inter.mpr ⟨p,a⟩) _ w
      · exact (eq _ t k (Finset.mem_inter.mpr ⟨p,d⟩)).symm.trans (eq _ t _ w)
    have one := (Finset.card_le_one (s := Z ∩ (A ∪ D))).mpr
      (fun _ p _ q => (all _ p).trans (all _ q).symm)
    have := sum _ (Finset.union_subset ar dr)
    omega
  · have := first l
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem twoRows (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L) :
    let T := rest L a d
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
      ¬Disjoint (N c g (allV R) i) (N c g (allV R) a) ∧
      ¬Disjoint (N c g (allV R) j) (N c g (allV R) d) := by
  intro T
  obtain ⟨u,mu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (deg s ha))
  obtain ⟨v,mv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (deg s hd))
  have del := remDegree s a d (Finset.mem_filter.mp mu).1
  have der := remDegree s a d (Finset.mem_filter.mp mv).1
  obtain ⟨i,mi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) del)
  obtain ⟨j,mj,ne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by decide) der) i
  obtain ⟨ti,ei⟩ := Finset.mem_filter.mp mi
  obtain ⟨tj,ej⟩ := Finset.mem_filter.mp mj
  exact ⟨i,ti,j,tj,ne.symm,Finset.not_disjoint_iff.mpr
    ⟨u,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mu).1,(c.symmetric _ _).trans ei⟩,mu⟩,
    Finset.not_disjoint_iff.mpr
    ⟨v,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mv).1,(c.symmetric _ _).trans ej⟩,mv⟩⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rowCheck : ∀ a b : Fin 28, a.val+b.val ≤ 27 → 5 ≤ a.val → 5 ≤ b.val →
    2*(b.val+1) + (a.val-4)*(b.val - if a.val ≤ 16 then 5 else 4) < 137 := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem four27 (s : Setup c g B L R) (hi : size B = 27) (dense : 137 ≤ e c g B)
    (ha : a ∈ verts L) (hd : d ∈ verts L) (ne : a ≠ d) :
    PathOn c g B a d 5 := by
  have al : a ∈ allV L := List.mem_toFinset.mpr ha
  have dl : d ∈ allV L := List.mem_toFinset.mpr hd
  have pos : 0 < size B := by
    have := List.length_pos_of_mem (inB s al)
    rwa [verts_length] at this
  have split := s.split
  obtain ⟨_,l,r⟩ := s.range.resolve_left (by omega)
  by_contra no
  let T := rest L a d
  obtain ⟨i,mi,j,mj,ij,u,v⟩ := twoRows s al dl
  have left := (missing s al dl ne no mi).2.1 u
  have right := (missing s al dl ne no mj).2.2 v
  let W := (T.erase i).erase j
  have len : W.card = size L - 4 := by
    have a : T.card+2 = size L := remSize al dl ne
    have b : (T.erase i).card + 1 = T.card := Finset.card_erase_add_one mi
    have z : W.card + 1 = (T.erase i).card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ij.symm,mj⟩)
    omega
  have row : edges c g W (allV R) ≤ W.card * (size R - if size L ≤ 16 then 5 else 4) := by
    rw [←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro z m
    have t := (missing s al dl ne no (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase m))).1
    omega
  rw [len] at row
  have eq := total s
  rw [takeOut _ _ _ al,takeOut _ _ _ (Finset.mem_erase.mpr ⟨ne.symm,dl⟩)] at eq
  change e c g B = _ + (_ + edges c g T (allV R)) at eq
  rw [takeOut _ _ _ mi,takeOut _ _ _ (Finset.mem_erase.mpr ⟨ij.symm,mj⟩)] at eq
  have ar : 2*(size R+1) + (size L-4)*(size R - if size L ≤ 16 then 5 else 4) < 137 :=
    rowCheck ⟨size L,by omega⟩ ⟨size R,by omega⟩ (by change size L+size R ≤ 27; omega) l r
  have aboveLimit := s.strict pos
  unfold W T at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem apart3 (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV R)
    (no : ¬PathOn c g B a d 4)
    (u : i ∈ N c g ((allV L).erase a) d) (v : j ∈ N c g ((allV R).erase d) a) :
    c.color i j ≠ g := by
  intro e
  obtain ⟨l,di⟩ := Finset.mem_filter.mp u
  obtain ⟨r,aj⟩ := Finset.mem_filter.mp v
  obtain ⟨ia,il⟩ := Finset.mem_erase.mp l
  obtain ⟨jd,jr⟩ := Finset.mem_erase.mp r
  refine no ⟨[a,j,i,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha jr,Ne.symm ia,apart s ha hd,(apart s il jr).symm,jd,apart s il hd]
  · simp [List.cons_subset,inB s ha,inB s il,inB (Ear.flipSetup s) jr,inB (Ear.flipSetup s) hd]
  · simp [aj,(c.symmetric _ _).trans e,(c.symmetric _ _).trans di]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem apart5 (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV R)
    (no : ¬PathOn c g B a d 4) (long : ¬PathOn c g B a d 6)
    (u : i ∈ reach c g ((allV L).erase a) (N c g ((allV R).erase d) a))
    (v : j ∈ reach c g ((allV R).erase d) (N c g ((allV L).erase a) d)) :
    c.color i j ≠ g := by
  intro e
  obtain ⟨l,p,mp⟩ := Finset.mem_filter.mp u
  obtain ⟨r,q,mq⟩ := Finset.mem_filter.mp v
  obtain ⟨ia,il⟩ := Finset.mem_erase.mp l
  obtain ⟨jd,jr⟩ := Finset.mem_erase.mp r
  obtain ⟨pa,ip⟩ := Finset.mem_filter.mp mp
  obtain ⟨qd,jq⟩ := Finset.mem_filter.mp mq
  have miss := apart3 s ha hd no qd pa
  have iq : i ≠ q := fun k => miss (k ▸ ip)
  have pj : p ≠ j := fun k => miss ((c.symmetric _ _).trans (k.symm ▸ jq))
  obtain ⟨t,ap⟩ := Finset.mem_filter.mp pa
  obtain ⟨m,dq⟩ := Finset.mem_filter.mp qd
  obtain ⟨pd,pr⟩ := Finset.mem_erase.mp t
  obtain ⟨qa,ql⟩ := Finset.mem_erase.mp m
  refine long ⟨[a,p,i,j,q,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha pr,Ne.symm ia,apart s ha jr,Ne.symm qa,apart s ha hd,
      (apart s il pr).symm,pj,(apart s ql pr).symm,pd,apart s il jr,iq,
      apart s il hd,(apart s ql jr).symm,jd,apart s ql hd]
  · simp [List.cons_subset,inB s ha,inB s il,inB s ql,inB (Ear.flipSetup s) pr,
      inB (Ear.flipSetup s) jr,inB (Ear.flipSetup s) hd]
  · simp [ap,(c.symmetric _ _).trans ip,e,jq,(c.symmetric _ _).trans dq]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem grow (s : Setup c g B L R) (ha : a ∈ allV L) (d : Vertex 33) :
    let U := (allV L).erase a
    let A := N c g ((allV R).erase d) a
    4 ≤ A.card ∧ 4 ≤ (reach c g U A).card := by
  intro U A
  have n := loseOne c g (allV R) a d
  have o := deg s ha
  have l : 4 ≤ A.card := by unfold A; omega
  obtain ⟨p,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) l)
  have t := (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2
  have h := deg (Ear.flipSetup s) t
  have k := loseOne c g (allV L) p a
  have sub : N c g U p ⊆ reach c g U A := by
    intro i mi
    obtain ⟨li,e⟩ := Finset.mem_filter.mp mi
    exact Finset.mem_filter.mpr ⟨li,p,Finset.mem_filter.mpr ⟨m,(c.symmetric _ _).trans e⟩⟩
  exact ⟨l,le_trans (by unfold U; omega) (Finset.card_le_card sub)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem unreachable (c : Coloring 33) (g : Color) {U V : Group} :
    ∀ i ∈ U \ reach c g U V, ∀ j ∈ V, c.color i j ≠ g := by
  intro i mi j mj e
  obtain ⟨m,no⟩ := Finset.mem_sdiff.mp mi
  exact no (Finset.mem_filter.mpr ⟨m,j,Finset.mem_filter.mpr ⟨mj,e⟩⟩)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem noEdges (h : ∀ i ∈ U, ∀ j ∈ V, c.color i j ≠ g) : edges c g U V = 0 := by
  apply Finset.sum_eq_zero
  intro i m
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_of_forall_notMem (fun j t =>
    h _ m j (Finset.mem_filter.mp t).1 (Finset.mem_filter.mp t).2)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem layerArithmetic {a b c d u v : Nat}
    (la : 4 ≤ a) (lb : 4 ≤ b) (lc : 4 ≤ c) (ld : 4 ≤ d)
    (hi : 2+a+b+c+d+u+v ≤ 27) :
    1+a+b+c*a+b*d+c*v+u*d+u*v ≤ 4*(2+a+b+c+d+u+v)+4 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le la
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le lc
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ld
  have small : ∀ x y : Fin 10, x.val+y.val ≤ 9 → x.val*y.val ≤ 20 := by decide +kernel
  have cap : (c+b+u)*(a+d+v) ≤ 20 :=
    small ⟨c+b+u,by omega⟩ ⟨a+d+v,by omega⟩ (by change c+b+u+(a+d+v) ≤ 9; omega)
  simp only [Nat.add_mul,Nat.mul_add] at cap ⊢
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem layers {A D : Group} (asub : A ⊆ V) (dsub : D ⊆ U)
    (no : ∀ i ∈ D, ∀ j ∈ A, c.color i j ≠ g)
    (long : ∀ i ∈ reach c g U A, ∀ j ∈ reach c g V D, c.color i j ≠ g)
    (la : 4 ≤ A.card) (ld : 4 ≤ D.card) (ls : 4 ≤ (reach c g U A).card)
    (lt : 4 ≤ (reach c g V D).card) (hi : 2+U.card+V.card ≤ 27) :
    1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card)+4 := by
  let S := reach c g U A
  let T := reach c g V D
  let W := (U \ S) \ D
  let Z := (V \ T) \ A
  have su : S ⊆ U := Finset.filter_subset _ _
  have tv : T ⊆ V := Finset.filter_subset _ _
  have ds : D ⊆ U \ S := by
    intro i m
    refine Finset.mem_sdiff.mpr ⟨dsub m,?_⟩
    intro h
    obtain ⟨_,j,t⟩ := Finset.mem_filter.mp h
    exact no _ m _ (Finset.mem_filter.mp t).1 (Finset.mem_filter.mp t).2
  have at' : A ⊆ V \ T := by
    intro j m
    refine Finset.mem_sdiff.mpr ⟨asub m,?_⟩
    intro h
    obtain ⟨_,i,t⟩ := Finset.mem_filter.mp h
    exact no _ (Finset.mem_filter.mp t).1 _ m ((c.symmetric _ _).trans (Finset.mem_filter.mp t).2)
  have wa : edges c g W A = 0 :=
    noEdges (fun _ m => unreachable c g _ (Finset.mem_sdiff.mp m).1)
  have dz : edges c g D Z = 0 := by
    rw [swap]
    exact noEdges (fun _ m => unreachable c g _ (Finset.mem_sdiff.mp m).1)
  have st : edges c g S T = 0 := noEdges long
  have da : edges c g D A = 0 := noEdges no
  have left (V : Group) :
      edges c g U V = edges c g W V + edges c g D V + edges c g S V := by
    have e := split c g (show Disjoint (U \ S) S from Finset.sdiff_disjoint) V
    have f := split c g (show Disjoint W D from Finset.sdiff_disjoint) V
    have k : W ∪ D = U \ S := Finset.sdiff_union_of_subset ds
    rw [k] at f
    rw [Finset.sdiff_union_of_subset su,f] at e
    exact e
  have right (U : Group) :
      edges c g U V = edges c g U Z + edges c g U A + edges c g U T := by
    have e := splitRight c g U (show Disjoint (V \ T) T from Finset.sdiff_disjoint)
    have f := splitRight c g U (show Disjoint Z A from Finset.sdiff_disjoint)
    have k : Z ∪ A = V \ T := Finset.sdiff_union_of_subset at'
    rw [k] at f
    rw [Finset.sdiff_union_of_subset tv,f] at e
    exact e
  have l : W.card+D.card+S.card = U.card := by
    rw [show W.card+D.card = (U \ S).card from Finset.card_sdiff_add_card_eq_card ds,
      Finset.card_sdiff_add_card_eq_card su]
  have r : Z.card+A.card+T.card = V.card := by
    rw [show Z.card+A.card = (V \ T).card from Finset.card_sdiff_add_card_eq_card at',
      Finset.card_sdiff_add_card_eq_card tv]
  change 4 ≤ S.card at ls
  change 4 ≤ T.card at lt
  have bound := layerArithmetic (u := W.card) (v := Z.card) la ld ls lt (by omega)
  rw [left,right W,right D,right S,wa,dz,st,da]
  have wz := upper c g W Z
  have wt := upper c g W T
  have dt := upper c g D T
  have sz := upper c g S Z
  have sa := upper c g S A
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem five27 (s : Setup c g B L R) (hi : size B = 27) (dense : 137 ≤ e c g B)
    (ha : a ∈ verts L) (hd : d ∈ verts R) : PathOn c g B a d 6 := by
  by_cases short : PathOn c g B a d 4
  · exact extend27 s hi dense ha (by decide) (by decide) short
  by_contra long
  have al : a ∈ allV L := List.mem_toFinset.mpr ha
  have dr : d ∈ allV R := List.mem_toFinset.mpr hd
  let U := (allV L).erase a
  let V := (allV R).erase d
  let A := N c g V a
  let D := N c g U d
  have eq : 2+U.card+V.card = size B := by
    have l : U.card+1 = size L := (Finset.card_erase_add_one al).trans (allSize _)
    have r : V.card+1 = size R := (Finset.card_erase_add_one dr).trans (allSize _)
    have t := s.split
    omega
  obtain ⟨la,ls⟩ := grow s al d
  obtain ⟨ld,lt⟩ := grow (Ear.flipSetup s) dr a
  have cap : 1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card)+4 :=
    layers (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun _ p _ q => apart3 s al dr short p q)
      (fun _ p _ q => apart5 s al dr short long p q) la ld ls lt (eq.le.trans hi.le)
  have cost := total s
  rw [takeOut _ _ _ al,swap _ _ _ (allV R),takeOut _ _ _ dr,swap _ _ V U] at cost
  have upper : (N c g (allV R) a).card ≤ A.card+1 := loseOne c g (allV R) a d
  change e c g B = (N c g (allV R) a).card + (D.card + edges c g U V) at cost
  have gain := s.strict (by omega)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem exclude27 (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (hi : size B = 27) (dense : 137 ≤ e c g B) : False := by
  have f := Ear.flipSetup s
  have small := s.strictRange avoid
    (fun _ m _ n => extend27 s hi dense m (by decide) (by decide) (five27 s hi dense m n))
    (fun _ m _ n ne => extend27 s hi dense m (by decide) (by decide) (four27 s hi dense m n ne))
    (fun _ m _ n ne => extend27 f hi dense m (by decide) (by decide) (four27 f hi dense m n ne))
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem shares (s : Setup c g B L R) (x : Vertex 33) :
    contacts c x g (verts L) + contacts c x g (verts R) = contacts c x g (verts B) := by
  have perm : (verts B).Perm (verts L ++ verts R) := s.union ▸ verts_join s.ap
  unfold contacts
  rw [perm.countP_eq,List.countP_append]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem disjointOutside (s : Setup c g B L R) :
    (verts (outside B) ++ verts L).Nodup := by
  refine List.nodup_append.mpr ⟨distinctVerts _,distinctVerts _,?_⟩
  rintro i hi j hj rfl
  have eq := mem_verts.mp (inB s (List.mem_toFinset.mpr hj))
  simp [outside,eq] at hi

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cost {σ : Nat} (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (cap : ∀ x ∈ verts (outside B), contacts c x g (verts B) ≤ 4+σ) :
    (12-σ)/2 ≤ size (outside B) := by
  have law := sideLawOfEven (g := g) (by decide : 3 ≤ 4) avoid (even14OfAvoid avoid)
  have floor := correctedAssignment (σ := σ) (by decide : 4 ≤ 4) avoid law
    (by rw [verts_length,verts_length,verts_length,←s.split]; exact outside_count B)
    (disjointOutside s) (disjointOutside (Ear.flipSetup s)) s.fl s.fr
    (fun i hi => (shares s i).le.trans (cap i hi))
  rwa [verts_length] at floor

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem maximizer (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (big : 27 ≤ size B) :
    ∃ x : Vertex 33, B x = false ∧ 5 ≤ contacts c x g (verts B) ∧
      (size B = 32 → 12 ≤ contacts c x g (verts B)) ∧
      352 ≤ 2*e c g B + 2*size (outside B)*contacts c x g (verts B) +
        size (outside B)*(size (outside B)-1) := by
  have M := (s.sizeBounds avoid (even14OfAvoid avoid)).2.2
  have eq := outside_count B
  have nonempty : (allV (outside B)).Nonempty :=
    Finset.card_pos.mp (by rw [allSize]; omega)
  let w := fun x => contacts c x g (verts B)
  obtain ⟨x,hx,hh⟩ := Finset.exists_max_image _ w nonempty
  have out : B x = false := by simpa [allV,outside] using hx
  have bound : ∀ i ∈ verts (outside B), w i ≤ w x := fun i m => hh i (List.mem_toFinset.mpr m)
  have cutBound : cut c g (outside B) B ≤ size (outside B) * w x := by
    rw [cutSum c g (show Apart (outside B) B by simp [Apart,outside]),
      ←List.sum_toFinset _ (distinctVerts _),←allSize,←smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hh
  have de := s.dense
  rw [decompose c g B] at de
  have cap := completeCap c g (outside B)
  have density : 352 ≤ 2*e c g B + 2*size (outside B)*w x +
      size (outside B)*(size (outside B)-1) := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_assoc 2]
    omega
  refine ⟨x,out,?_,?_,density⟩
  · change 5 ≤ w x
    by_contra! h
    have f := cost (σ := 0) s avoid (fun i m => (bound i m).trans (by omega))
    have t : size (outside B) = 6 := by omega
    rw [t] at density
    exact exclude27 s avoid (by omega) (by omega)
  · change size B = 32 → 12 ≤ w x
    intro k
    by_contra! h
    have f := cost (σ := 7) s avoid (fun i m => (bound i m).trans (by omega))
    omega

private structure Far (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (a d : Vertex 33) : Prop where
  s : Setup c g B L R
  ha : a ∈ allV L
  hd : d ∈ allV R
  one : c.color a d ≠ g
  three : ¬PathOn c g B a d 4
  five : ¬PathOn c g B a d 6
  seven : ¬PathOn c g B a d 8

namespace Far

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem short (t : Far c g B L R a d)
    (p : x ∈ allV R) (q : y ∈ allV L)
    (ax : c.color a x = g) (xy : c.color x y = g) (yd : c.color y d = g) : False := by
  have s := t.s
  have h := t.ha
  have k := t.hd
  have ya : y ≠ a := fun e => t.one (e ▸ yd)
  have xd : x ≠ d := fun e => t.one (e ▸ ax)
  refine t.three ⟨[a,x,y,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s h p,ya.symm,apart s h k,(apart s q p).symm,xd,apart s q k]
  · simp [List.cons_subset,inB s h,inB s q,inB (Ear.flipSetup s) p,inB (Ear.flipSetup s) k]
  · simp [ax,xy,yd]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem medium (t : Far c g B L R a d)
    (p : x ∈ allV R) (q : y ∈ allV L) (l : i ∈ allV R) (r : j ∈ allV L)
    (ax : c.color a x = g) (xy : c.color x y = g) (yi : c.color y i = g)
    (ij : c.color i j = g) (jd : c.color j d = g) : False := by
  have s := t.s
  have h := t.ha
  have k := t.hd
  have ay : a ≠ y := fun e => t.short l r (e.symm ▸ yi) ij jd
  have aj : a ≠ j := fun e => t.one (e.symm ▸ jd)
  have xi : x ≠ i := fun e => t.short p r ax (e.symm ▸ ij) jd
  have xd : x ≠ d := fun e => t.one (e ▸ ax)
  have yj : y ≠ j := fun e => t.short p q ax xy (e.symm ▸ jd)
  have id : i ≠ d := fun e => t.short p q ax xy (e ▸ yi)
  refine t.five ⟨[a,x,y,i,j,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s h p,ay,apart s h l,aj,apart s h k,(apart s q p).symm,xi,
      (apart s r p).symm,xd,apart s q l,yj,apart s q k,(apart s r l).symm,id,apart s r k]
  · simp [List.cons_subset,inB s h,inB s q,inB s r,inB (Ear.flipSetup s) p,
      inB (Ear.flipSetup s) l,inB (Ear.flipSetup s) k]
  · simp [ax,xy,yi,ij,jd]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem long (t : Far c g B L R a d) {u v : Vertex 33}
    (p : x ∈ allV R) (q : y ∈ allV L) (l : i ∈ allV R) (r : j ∈ allV L)
    (o : u ∈ allV R) (z : v ∈ allV L)
    (ax : c.color a x = g) (xy : c.color x y = g) (yi : c.color y i = g)
    (ij : c.color i j = g) (ju : c.color j u = g) (uv : c.color u v = g)
    (vd : c.color v d = g) : False := by
  have s := t.s
  have h := t.ha
  have k := t.hd
  have ay : a ≠ y := fun e => t.medium l r o z (e.symm ▸ yi) ij ju uv vd
  have aj : a ≠ j := fun e => t.short o z (e.symm ▸ ju) uv vd
  have av : a ≠ v := fun e => t.one (e.symm ▸ vd)
  have xi : x ≠ i := fun e => t.medium p r o z ax (e.symm ▸ ij) ju uv vd
  have xu : x ≠ u := fun e => t.short p z ax (e.symm ▸ uv) vd
  have xd : x ≠ d := fun e => t.one (e ▸ ax)
  have yj : y ≠ j := fun e => t.medium p q o z ax xy (e.symm ▸ ju) uv vd
  have yv : y ≠ v := fun e => t.short p q ax xy (e.symm ▸ vd)
  have iu : i ≠ u := fun e => t.medium p q l z ax xy yi (e.symm ▸ uv) vd
  have id : i ≠ d := fun e => t.short p q ax xy (e ▸ yi)
  have jv : j ≠ v := fun e => t.medium p q l r ax xy yi ij (e.symm ▸ vd)
  have ud : u ≠ d := fun e => t.medium p q l r ax xy yi ij (e ▸ ju)
  refine t.seven ⟨[a,x,y,i,j,u,v,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s h p,ay,apart s h l,aj,apart s h o,av,apart s h k,(apart s q p).symm,
      xi,(apart s r p).symm,xu,(apart s z p).symm,xd,apart s q l,yj,apart s q o,yv,
      apart s q k,(apart s r l).symm,iu,(apart s z l).symm,id,apart s r o,jv,
      apart s r k,(apart s z o).symm,ud,apart s z k]
  · simp [List.cons_subset,inB s h,inB s q,inB s r,inB s z,inB (Ear.flipSetup s) p,
      inB (Ear.flipSetup s) l,inB (Ear.flipSetup s) o,inB (Ear.flipSetup s) k]
  · simp [ax,xy,yi,ij,ju,uv,vd]

end Far

private def inner (c : Coloring 33) (g : Color) (L R : Mask 33) (a : Vertex 33) :=
  reach c g (allV L) (N c g (allV R) a)

private def ball (c : Coloring 33) (g : Color) (L R : Mask 33) (a : Vertex 33) :=
  reach c g (allV R) (inner c g L R a)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem separatedBalls (t : Far c g B L R a d)
    (mi : i ∈ ball c g L R a) (mj : j ∈ ball c g R L d) : c.color i j ≠ g := by
  intro e
  obtain ⟨ir,y,k⟩ := Finset.mem_filter.mp mi
  obtain ⟨my,iy⟩ := Finset.mem_filter.mp k
  obtain ⟨yl,x,k⟩ := Finset.mem_filter.mp my
  obtain ⟨mx,yx⟩ := Finset.mem_filter.mp k
  obtain ⟨xr,ax⟩ := Finset.mem_filter.mp mx
  obtain ⟨jl,u,k⟩ := Finset.mem_filter.mp mj
  obtain ⟨mu,ju⟩ := Finset.mem_filter.mp k
  obtain ⟨ur,v,k⟩ := Finset.mem_filter.mp mu
  obtain ⟨mv,uv⟩ := Finset.mem_filter.mp k
  obtain ⟨vl,dv⟩ := Finset.mem_filter.mp mv
  exact t.long xr yl ir jl ur vl ax ((c.symmetric _ _).trans yx) ((c.symmetric _ _).trans iy)
    e ju uv ((c.symmetric _ _).trans dv)

private structure Sphere (c : Coloring 33) (g : Color) (M T U V : Group) : Prop where
  left : U ⊆ M
  right : V ⊆ T
  large : 5 ≤ U.card
  cover : ∀ i ∈ U, ∃ j ∈ V, c.color i j = g
  closed : ∀ i ∈ U, ∀ j ∈ T, c.color i j = g → j ∈ V
  protection : ∃ A ⊆ V, 5 ≤ A.card ∧ ∀ i ∈ M, ∀ j ∈ A, c.color i j = g → i ∈ U

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sphere (s : Setup c g B L R) (ha : a ∈ allV L) :
    Sphere c g (allV L) (allV R) (inner c g L R a) (ball c g L R a) := by
  let A := N c g (allV R) a
  have large : 5 ≤ A.card := deg s ha
  have inc : A ⊆ ball c g L R a := by
    intro z mz
    have edge := (Finset.mem_filter.mp mz).2
    have ma : a ∈ inner c g L R a :=
      Finset.mem_filter.mpr ⟨ha,z,Finset.mem_filter.mpr ⟨mz,edge⟩⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mz).1,a,
      Finset.mem_filter.mpr ⟨ma,(c.symmetric _ _).trans edge⟩⟩
  have protect : ∀ i ∈ allV L, ∀ j ∈ A, c.color i j = g → i ∈ inner c g L R a :=
    fun _ mi j mj e => Finset.mem_filter.mpr ⟨mi,j,Finset.mem_filter.mpr ⟨mj,e⟩⟩
  refine ⟨Finset.filter_subset _ _,Finset.filter_subset _ _,?_,?_,?_,A,inc,large,protect⟩
  · obtain ⟨z,mz⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have later := deg (Ear.flipSetup s) (Finset.mem_filter.mp mz).1
    refine later.trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨mi,e⟩ := Finset.mem_filter.mp hi
    exact protect _ mi _ mz ((c.symmetric _ _).trans e)
  · intro i hi
    obtain ⟨_,j,mj⟩ := Finset.mem_filter.mp hi
    exact ⟨j,inc (Finset.mem_filter.mp mj).1,(Finset.mem_filter.mp mj).2⟩
  · intro i hi j hj e
    exact Finset.mem_filter.mpr ⟨hj,i,Finset.mem_filter.mpr ⟨hi,(c.symmetric _ _).trans e⟩⟩

variable {M T W Z : Group}

namespace Sphere

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem order (h : Sphere c g M T U V) : 10 ≤ U.card+V.card := by
  obtain ⟨A,sub,k,_⟩ := h.protection
  have := Finset.card_le_card sub
  have := h.large
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem apartBall (h : Sphere c g M T U V)
    (no : ∀ i ∈ V, ∀ j ∈ W, c.color i j ≠ g) : Disjoint U W := by
  apply Finset.disjoint_left.mpr
  intro i m n
  obtain ⟨j,mj,e⟩ := h.cover i m
  exact no j mj i n ((c.symmetric _ _).trans e)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem flank (h : Sphere c g M T U V) (left : U ⊆ X) (right : V ⊆ Y)
    (inM : X ⊆ M) (inT : Y ⊆ T) (no : ∀ i ∈ V, ∀ j ∈ W, c.color i j ≠ g) :
    4*edges c g X Y ≤ 4*edges c g (X \ U) (Y \ V) +
      (U.card+V.card)*(U.card+V.card) +
      4*((U.card+V.card-10)*((X \ U) \ W).card) := by
  obtain ⟨A,sub,k,protect⟩ := h.protection
  have back : edges c g U (Y \ V) = 0 :=
    noEdges (fun _ m _ n e => (Finset.mem_sdiff.mp n).2
      (h.closed _ m _ (inT (Finset.mem_sdiff.mp n).1) e))
  let P := (X \ U) \ W
  have only : edges c g (X \ U) V = edges c g P V := by
    symm
    apply Finset.sum_subset Finset.sdiff_subset
    intro i m n
    have mw : i ∈ W := by
      by_contra k
      exact n (Finset.mem_sdiff.mpr ⟨m,k⟩)
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem (fun j t =>
      no j (Finset.mem_filter.mp t).1 i mw ((c.symmetric _ _).trans (Finset.mem_filter.mp t).2))
  have cost : edges c g P V ≤ (U.card+V.card-10)*P.card := by
    rw [Nat.mul_comm,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i m
    obtain ⟨mi,ni⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp m).1
    have bound : N c g V i ⊆ V \ A := by
      intro j t
      obtain ⟨mj,e⟩ := Finset.mem_filter.mp t
      exact Finset.mem_sdiff.mpr ⟨mj,fun ma => ni (protect _ (inM mi) _ ma e)⟩
    have wa := Finset.card_sdiff_add_card_eq_card sub
    have wb := Finset.card_le_card bound
    have wc := h.large
    omega
  have lhs := split c g (show Disjoint (X \ U) U from Finset.sdiff_disjoint) Y
  rw [Finset.sdiff_union_of_subset left] at lhs
  have rhs (D : Group) := splitRight c g D (show Disjoint (Y \ V) V from Finset.sdiff_disjoint)
  simp only [Finset.sdiff_union_of_subset right] at rhs
  have sq : 4*edges c g U V ≤ (U.card+V.card)*(U.card+V.card) :=
    (Nat.mul_le_mul_left _ (upper _ _ _ _)).trans (square _ _)
  rw [lhs,rhs U,rhs (X \ U),back,only]
  unfold P at *
  omega

end Sphere

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem remove (s : Setup c g B L R) (left : U ⊆ allV L) (right : V ⊆ allV R)
    (large : 10 ≤ U.card + V.card) :
    4*(U.card+V.card)+edges c g (allV L \ U) (allV R \ V) < e c g B := by
  let A := allV L \ U
  let D := allV R \ V
  have subA : A ⊆ allV L := Finset.sdiff_subset
  have subD : D ⊆ allV R := Finset.sdiff_subset
  have ap : Apart (restrict A) (restrict D) :=
    fun i m => decide_eq_false (fun n => apart s (subA (of_decide_eq_true m)) (subD n) rfl)
  have fl : Free c g (verts (restrict A)) := by
    intro i hi j hj ne
    exact s.fl _ (List.mem_toFinset.mp (subA (of_decide_eq_true (mem_verts.mp hi))))
      _ (List.mem_toFinset.mp (subA (of_decide_eq_true (mem_verts.mp hj)))) ne
  have fr : Free c g (verts (restrict D)) := by
    intro i hi j hj ne
    exact s.fr _ (List.mem_toFinset.mp (subD (of_decide_eq_true (mem_verts.mp hi))))
      _ (List.mem_toFinset.mp (subD (of_decide_eq_true (mem_verts.mp hj)))) ne
  have cost : e c g (join (restrict A) (restrict D)) = edges c g A D := by
    rw [e_join c g ap,freeEdges fl,freeEdges fr,Nat.zero_add,
      cutSum c g ap,←List.sum_toFinset _ (distinctVerts _),vertsRestrict]
    apply Finset.sum_congr rfl
    intro i _
    rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
      ((distinctVerts _).filter _),List.toFinset_filter,vertsRestrict]
    simp only [N,decide_eq_true_eq]
  have eq : size (join (restrict A) (restrict D))+(U.card+V.card) = size B := by
    have l : A.card + U.card = size L :=
      (Finset.card_sdiff_add_card_eq_card left).trans (allSize _)
    have r : D.card + V.card = size R :=
      (Finset.card_sdiff_add_card_eq_card right).trans (allSize _)
    rw [size_join ap,sizeRestrict,sizeRestrict,s.split]
    omega
  have bip := bip_of_parts fl fr
  have lt : phi c g 4 (join (restrict A) (restrict D)) < phi c g 4 B := by
    have best := s.opt.best _ bip
    have least := s.opt.least _ bip
    omega
  unfold phi at lt
  rw [cost] at lt
  change 4*(U.card+V.card)+edges c g A D < e c g B
  omega

private def room (q r w : Nat) : Prop :=
  q ≤ r → q+r+w ≤ 32 → 16*q < q*q + 4*((q-10)*w) →
  q*q+r*r+w*w+4*((r-10)*w) ≤ 16*(q+r+w)

private instance (q r w : Nat) : Decidable (room q r w) := by unfold room; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem roomTable : ∀ i j k : Fin 13, room (10+i.val) (10+j.val) k.val := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem notEnough {q r u v n : Nat}
    (a : 10 ≤ q) (b : 10 ≤ r) (ord : q ≤ r) (bound : q+r+(u+v) ≤ 32)
    (deletion : 16*q < q*q + 4*((q-10)*u))
    (total : 4*n ≤ q*q+r*r+(u+v)*(u+v)+4*((q-10)*u)+4*((r-10)*v))
    (profit : 4*(q+r+(u+v)) < n) : False := by
  have row : room q r (u+v) := by
    have k := roomTable ⟨q-10,by omega⟩ ⟨r-10,by omega⟩ ⟨u+v,by omega⟩
    change room (10+(q-10)) (10+(r-10)) (u+v) at k
    rwa [Nat.add_sub_of_le a,Nat.add_sub_of_le b] at k
  have inc := Nat.mul_le_mul_right u (show q-10 ≤ r-10 by omega)
  have del : 16*q < q*q + 4*((q-10)*(u+v)) := by rw [Nat.mul_add]; omega
  have limit := row ord bound del
  rw [Nat.mul_add (r-10)] at limit
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem ordered (s : Setup c g B L R) (bound : size B ≤ 32)
    (h : Sphere c g (allV L) (allV R) U V)
    (k : Sphere c g (allV R) (allV L) X Y)
    (no : ∀ i ∈ V, ∀ j ∈ Y, c.color i j ≠ g)
    (ord : U.card+V.card ≤ X.card+Y.card) : False := by
  let M := allV L
  let T := allV R
  let A := M \ U
  let D := T \ V
  let W := A \ Y
  let Z := D \ X
  have rev : ∀ j ∈ Y, ∀ i ∈ V, c.color j i ≠ g :=
    fun j mj i mi e => no i mi j mj ((c.symmetric _ _).trans e)
  have subY : Y ⊆ A := fun _ m => Finset.mem_sdiff.mpr
    ⟨k.right m,fun n => Finset.disjoint_left.mp (h.apartBall no) n m⟩
  have subX : X ⊆ D := fun _ m => Finset.mem_sdiff.mpr
    ⟨k.left m,Finset.disjoint_left.mp (k.apartBall rev) m⟩
  have len : U.card+V.card+(X.card+Y.card)+(W.card+Z.card) = size B := by
    have l : A.card + U.card = size L :=
      (Finset.card_sdiff_add_card_eq_card h.left).trans (allSize _)
    have r : D.card + V.card = size R :=
      (Finset.card_sdiff_add_card_eq_card h.right).trans (allSize _)
    have w : W.card + Y.card = A.card := Finset.card_sdiff_add_card_eq_card subY
    have z : Z.card + X.card = D.card := Finset.card_sdiff_add_card_eq_card subX
    rw [s.split]
    omega
  have first : 4*e c g B ≤ 4*edges c g A D + (U.card+V.card)*(U.card+V.card) +
      4*((U.card+V.card-10)*W.card) := by
    rw [total s]
    exact h.flank h.left h.right (Finset.Subset.refl _) (Finset.Subset.refl _) no
  have second : 4*edges c g A D ≤ 4*edges c g Z W + (X.card+Y.card)*(X.card+Y.card) +
      4*((X.card+Y.card-10)*Z.card) := by
    rw [swap _ _ A D]
    have t := k.flank subX subY Finset.sdiff_subset Finset.sdiff_subset
      (W := ∅) (by simp)
    rw [Finset.sdiff_empty] at t
    exact t
  have third : 4*edges c g Z W ≤ (W.card+Z.card)*(W.card+Z.card) := by
    rw [swap]
    exact (Nat.mul_le_mul_left _ (upper _ _ _ _)).trans (square _ _)
  have strict : 4*(U.card+V.card)+edges c g A D < e c g B :=
    remove s h.left h.right h.order
  have pos := h.order
  exact notEnough (u := W.card) (v := Z.card) (n := e c g B)
    pos k.order ord (len.le.trans bound) (by omega) (by omega) (by rw [len]; exact s.strict (by omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem near (t : Far c g B L R a d) (bound : size B ≤ 32) : False := by
  have h := sphere t.s t.ha
  have k := sphere (Ear.flipSetup t.s) t.hd
  rcases Nat.le_total
      ((inner c g L R a).card+(ball c g L R a).card)
      ((inner c g R L d).card+(ball c g R L d).card) with e|e
  · exact ordered t.s bound h k (fun _ m _ n => separatedBalls t m n) e
  · exact ordered (Ear.flipSetup t.s) bound k h
      (fun _ m _ n f => separatedBalls t n m ((c.symmetric _ _).trans f)) e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem fan (s : Setup c g B L R) (bound : size R ≤ 16)
    (sub : U ⊆ allV L) (hd : d ∈ allV R)
    (only : ∀ i ∈ U, ∀ j ∈ U, ∀ p ∈ allV R, c.color i p = g → c.color j p = g →
       i ≠ j → p = d) : U.card ≤ 3 := by
  let V := (allV R).erase d
  have lo : U.card*4 ≤ edges c g U V := by
    rw [←smul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro i m
    have p := deg s (sub m)
    have q := loseOne c g (allV R) i d
    unfold V
    omega
  have hi : edges c g V U ≤ V.card*1 := by
    rw [←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p mp
    obtain ⟨pd,mr⟩ := Finset.mem_erase.mp mp
    apply Finset.card_le_one.mpr
    intro i mi j mj
    obtain ⟨li,pi⟩ := Finset.mem_filter.mp mi
    obtain ⟨lj,pj⟩ := Finset.mem_filter.mp mj
    by_contra ne
    exact pd (only i li j lj p mr ((c.symmetric _ _).trans pi) ((c.symmetric _ _).trans pj) ne)
  have count : V.card+1 = size R := (Finset.card_erase_add_one hd).trans (allSize _)
  rw [swap] at lo
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem completeHits (s : Setup c g B L R) (l : size L ≤ 16) (r : size R ≤ 16)
    (al : U ⊆ allV L) (dr : V ⊆ allV R)
    (nu : U.Nonempty) (nv : V.Nonempty)
    (cross : ∀ i ∈ U, ∀ j ∈ V, c.color i j = g)
    (no : ∀ i ∈ U, ∀ j ∈ V, ¬PathOn c g B i j 4) : U.card + V.card ≤ 4 := by
  have one (a : Vertex 33) (ma : a ∈ U) (d : Vertex 33) (md : d ∈ V)
      (i : Vertex 33) (il : i ∈ allV L) (p : Vertex 33) (pr : p ∈ allV R)
      (ap : c.color a p = g) (ip : c.color i p = g) (id : c.color i d = g)
      (ne : a ≠ i) : p = d := by
    have ha := al ma
    have hd := dr md
    by_contra bad
    refine no a ma d md ⟨[a,p,i,d],?_,?_,rfl,rfl,rfl,?_⟩
    · simp [apart s ha pr,ne,apart s ha hd,(apart s il pr).symm,bad,apart s il hd]
    · simp [List.cons_subset,inB s ha,inB s il,inB (Ear.flipSetup s) pr,inB (Ear.flipSetup s) hd]
    · simp [ap,(c.symmetric _ _).trans ip,id]
  obtain ⟨a,ma⟩ := nu
  obtain ⟨d,md⟩ := nv
  have cu := fan s r al (dr md) (fun i mi j mj p mp ip jp ne =>
    one i mi d md j (al mj) p mp ip jp (cross j mj d md) ne)
  have cv := fan (Ear.flipSetup s) l dr (al ma) (by
    intro u mu v mv p mp up vp ne
    by_contra bad
    exact ne (one a ma v mv p mp u (dr mu) (cross a ma u mu)
      ((c.symmetric _ _).trans up) ((c.symmetric _ _).trans vp) (Ne.symm bad)))
  by_contra! overflow
  obtain ⟨i,mi,j,mj,ne⟩ := Finset.one_lt_card.mp (show 1 < U.card by omega)
  obtain ⟨u,mu,v,mv,uv⟩ := Finset.one_lt_card.mp (show 1 < V.card by omega)
  exact uv (one i mi v mv j (al mj) u (dr mu) (cross i mi u mu)
    (cross j mj u mu) (cross j mj v mv) ne)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem contactsCard (c : Coloring 33) (g : Color) (x : Vertex 33) (L : Mask 33) :
    contacts c x g (verts L) = (N c g (allV L) x).card := by
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _),List.toFinset_filter]
  simp only [N,allV,decide_eq_true_eq]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem hit (s : Setup c g B L R) (out : B x = false)
    (many : 5 ≤ contacts c x g (verts B)) : (N c g (allV R) x).Nonempty := by
  by_contra empty
  have miss : Miss c g x R :=
    fun i m e => empty ⟨i,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,e⟩⟩
  have cap : contacts c x g (verts B) ≤ 4 := by
    rw [←s.union] at out ⊢
    exact missedShorePrice (s.union.symm ▸ s.opt) s.fl s.fr out miss
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shortEar (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (out : B x = false) (many : 5 ≤ contacts c x g (verts B)) :
    ∃ q : Nat, (q=4 ∨ q=6) ∧ ∃ a ∈ verts L, ∃ d ∈ verts R,
      c.color x a = g ∧ c.color d x = g ∧ PathOn c g B a d q := by
  let U := N c g (allV L) x
  let V := N c g (allV R) x
  have al : U ⊆ allV L := Finset.filter_subset _ _
  have dr : V ⊆ allV R := Finset.filter_subset _ _
  have nu : U.Nonempty := hit (Ear.flipSetup s) out many
  have nv : V.Nonempty := hit s out many
  have xa : ∀ a ∈ U, c.color x a = g := fun _ m => (Finset.mem_filter.mp m).2
  have dx : ∀ d ∈ V, c.color d x = g := fun _ m =>
    (c.symmetric _ _).trans (Finset.mem_filter.mp m).2
  obtain ⟨l,r,b⟩ := s.sizeBounds avoid (even14OfAvoid avoid)
  by_contra bad
  have no (a : Vertex 33) (ha : a ∈ U) (d : Vertex 33) (hd : d ∈ V) (q : Nat)
      (len : q = 4 ∨ q = 6) : ¬ PathOn c g B a d q :=
    fun p => bad ⟨q,len,a,List.mem_toFinset.mp (al ha),d,List.mem_toFinset.mp (dr hd),
      xa a ha,dx d hd,p⟩
  have cross : ∀ i ∈ U, ∀ j ∈ V, c.color i j = g := by
    intro i mi j mj
    by_contra ne
    have eight : ¬ PathOn c g B i j 8 := fun p =>
      avoid (closeEar (W := [x]) p (by simp) (by simpa) rfl rfl rfl (by simp) (dx j mj) (xa i mi))
    exact near ⟨s,al mi,dr mj,ne,no i mi j mj 4 (.inl rfl),no i mi j mj 6 (.inr rfl),eight⟩ b
  have lim := completeHits s l r al dr nu nv cross (fun _ m _ n => no _ m _ n 4 (.inl rfl))
  rw [←shares s x,contactsCard,contactsCard] at many
  unfold U V at lim
  omega

end LargeSeed

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem largeSeed (s : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ Core.size B) :
    ∃ x : Vertex 33, B x=false ∧ 5 ≤ Repair.contacts c x g (Core.verts B) ∧
      (Core.size B=32 → 12 ≤ Repair.contacts c x g (Core.verts B)) ∧
      352 ≤ 2*Core.e c g B + 2*Core.size (outside B)*Repair.contacts c x g (Core.verts B) +
        Core.size (outside B)*(Core.size (outside B)-1) ∧
      ∃ q : Nat, (q=4 ∨ q=6) ∧ ∃ a ∈ Core.verts L, ∃ d ∈ Core.verts R,
        c.color x a=g ∧ c.color d x=g ∧ PathOn c g B a d q := by
  obtain ⟨x,out,many,last,budget⟩ := LargeSeed.maximizer s avoid big
  exact ⟨x,out,many,last,budget,LargeSeed.shortEar s avoid out many⟩

end Erdos556.Nine
end

-- OddTeenRound
section
namespace Erdos556.OddTeenRound
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddSmallRound

variable {m k : ℕ} {c : Coloring m}

def budget (k s : ℕ) : ℕ :=
  if s=0 then 240+20*(k-12)
  else if 5*k ≤ s then
    min (if k=12 then 79 else if k=13 then 90 else if k=14 then 101 else 113) (k+2+(k-2)*(6*k-s))
  else 120+35*(k-12)

private def fee (k x : ℕ) := budget k (if x=0 then 0 else 4*k+x)
private def score (k x : ℕ) := Erdos556.OddSmallRound.value k x + 4*fee k x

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

private def slack (k : ℕ) := if k≤13 then 12 else if k=14 then 22 else 44

private def check (k : ℕ) : Bool :=
  (List.range (2*k+1)).all fun x => (List.range (x+1)).all fun y =>
    decide (score k x + score k y + best k (min y (4*k+10-(x+y))) + slack k ≤ 4*k*(8*k+1))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem checked : ∀ k ∈ [12,13,14,15], check k = true := by
  rw [← List.all_eq_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem arithmetic {x y z : ℕ} (hk : 12 ≤ k) (up : k ≤ 15)
    (a : x ≤ 2*k) (b : y ≤ x) (d : z ≤ y) (sz : x+y+z ≤ 4*k+10) :
    score k x + score k y + score k z < 4*k*(8*k+1) := by
  have h := checked k (by simp;omega)
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := of_decide_eq_true (List.all_eq_true.mp p y (List.mem_range.mpr (by omega)))
  have v : score k z ≤ best k (min y (4*k+10-(x+y))) := le_best (by omega)
  have pos : 0 < slack k := by unfold slack;split_ifs <;> decide
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem size (c : Coloring m)
    {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    {A B C : Finset (Vertex m)} {s t u : Vertex m → Bool}
    (sa : Low.Bip (c.colourGraph i) A s)
    (tb : Low.Bip (c.colourGraph j) B t)
    (uc : Low.Bip (c.colourGraph g) C u) :
    Finset.card A + #B + #C ≤ 2*m+8 := by
  let U := A ∩ B
  let v := fun x => (s x,t x,u x)
  have dist : Set.InjOn v ↑(U ∩ C : Finset (Vertex m)) := by
    intro x hx y hy e
    have a : s x=s y ∧ t x=t y ∧ u x=u y := by simpa [v] using e
    obtain ⟨xv,xc⟩ := mem_inter.mp hx
    obtain ⟨yv,yc⟩ := mem_inter.mp hy
    obtain ⟨xa,xb⟩ := mem_inter.mp xv
    obtain ⟨ya,yb⟩ := mem_inter.mp yv
    by_contra ne
    rcases Erdos556.OddSmallRound.allThree i j g ij ig jg (c.color x y) with h|h|h
    · exact sa x xa y ya ⟨ne,h⟩ a.1
    · exact tb x xb y yb ⟨ne,h⟩ a.2.1
    exact uc x xc y yc ⟨ne,h⟩ a.2.2
  have sm : #(U ∩ C) ≤ 8 := by
    rw [← card_image_of_injOn dist]
    exact (card_le_univ _).trans (by decide)
  have a : #(A ∪ B) ≤ m := (card_le_univ _).trans (by simp)
  have b : #(U ∪ C) ≤ m := (card_le_univ _).trans (by simp)
  have p : #(A ∪ B) + #U = #A + #B := card_union_add_card_inter A B
  have q := card_union_add_card_inter U C
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ofGain (hk : 12 ≤ k) (up : k ≤ 15) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (gain : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ∃ B : Finset (Vertex m), strict (c.colourGraph g) k B ∧
        ¬OddBlock.OddIn (c.colourGraph g) B ∧
        edges (c.colourGraph g) H + k * #B ≤ edges (c.colourGraph g) B + k * #H +
          budget k #B) : False := by
  have cores (g : Color) : ∃ B : Finset (Vertex m), ∃ s : Vertex m → Bool,
      Low.Bip (c.colourGraph g) B s ∧ #B ≤ 6*k ∧ (B = ∅ ∨ 4*k < #B) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        k * #(univ \ B) + budget k #B := by
    let G := c.colourGraph g
    obtain ⟨H,_,hs,opt⟩ := optimize G univ k
    obtain ⟨B,st,free,lo⟩ := gain g H hs
    obtain ⟨s,col⟩ := OddBip.bipOfNoOdd _ free
    have a := Low.bipartitePaths (by omega : 10 ≤ k) up eq avoid st col
    refine ⟨B,s,col,a.1,?_,?_⟩
    · by_cases z : B = ∅
      · exact Or.inl z
      right
      have p := st ∅ (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr z))
      rw [card_empty,Nat.mul_zero] at p
      have t := OddBlock.mantel G free
      by_contra! small
      have u := Nat.mul_le_mul_right (#B) small
      rw [Nat.mul_assoc] at u
      unfold G at t
      omega
    · have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
      rw [Nat.mul_add] at t
      unfold G at opt
      omega
  choose B s side upper order pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := Erdos556.OddSmallRound.arrange fun a => #(B a)
  have edgesAll := Erdos556.OddSmallRound.edgeTotal c ij ig jg eq
  have sum := size c ij ig jg (side i) (side j) (side g)
  have left (a : Color) :
      4*edges (c.colourGraph a) univ ≤ score k (#(B a)-4*k) + 4*k*m := by
    have h := Erdos556.OddSmallRound.individual c (side a)
    have p := Erdos556.OddSmallRound.sumCross (B a) (s a)
    have q := Erdos556.OddSmallRound.balance (order a)
    have f := pay a
    have e : fee k (#(B a)-4*k) = budget k #(B a) := by
      unfold fee
      congr 1
      rcases order a with z|big
      · simp [z]
      split <;> omega
    unfold score
    rw [e]
    omega
  have le (a : Color) : #(B a)-4*k ≤ 2*k := by have := upper a;omega
  have total : #(B i)-4*k + (#(B j)-4*k) + (#(B g)-4*k) ≤ 4*k+10 := by
    have := le i;have := le j;have := le g
    omega
  have ar := arithmetic hk up (le i) (Nat.sub_le_sub_right h₁ (4*k))
    (Nat.sub_le_sub_right h₂ (4*k)) total
  rw [← eq] at ar
  have p := left i
  have q := left j
  have r := left g
  omega

end Erdos556.OddTeenRound
end

-- OddSmallRange
section
namespace Erdos556.OddSmall.Low
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {P Q : List V} {s : V → Bool}

variable {k : ℕ}

namespace Initial
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem windowRange (p : Initial G S x y P) (b : Bip G S s) (long : 17 ≤ P.length)
    {z : V} (hz : z ∈ S \ P.toFinset) :
    d G (P.take (P.length-5)).toFinset z ≤ 2 := by
  let T := P.take (P.length-5)
  let C := N G T.toFinset z
  have pos (v : V) (hv : v ∈ C) : ∃ i : Fin P.length, i.val < P.length-5 ∧ P.get i = v := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_filter.mp hv).1)
    unfold T at hi e
    rw [List.length_take] at hi
    rw [List.getElem_take] at e
    exact ⟨⟨i,by omega⟩,by simp;omega,e⟩
  have space {i j : Fin P.length} (a : P.get i ∈ C) (d : P.get j ∈ C) (lt : i.val < j.val) :
      j.val = i.val+2 ∨ P.length ≤ j.val-i.val+7 := by
    obtain ⟨zs,out⟩ := mem_sdiff.mp hz
    have nz : z ∉ P := fun h => out (List.mem_toFinset.mpr h)
    have za : G.Adj z (P.get i) := (mem_filter.mp a).2
    have zd : G.Adj z (P.get j) := (mem_filter.mp d).2
    have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
      (by simpa using za.symm) (by simpa using zd) (by simp)
    have adj : j.val ≠ i.val+1 := by
      intro eq
      obtain ⟨_,sub,ch,_,_⟩ := p.path
      have ed : G.Adj (P.get i) (P.get j) := by
        simpa only [List.get_eq_getElem,←eq] using ch.getElem i.val (by omega)
      have mi := sub _ (P.get_mem i)
      have mj := sub _ (P.get_mem j)
      have u := b _ zs _ mi za
      have v := b _ zs _ mj zd
      have w := b _ mi _ mj ed
      revert u v w
      cases s z <;> cases s (P.get i) <;> cases s (P.get j) <;> simp
    simp only [List.length_cons,List.length_nil] at cap
    omega
  change #C ≤ 2
  by_cases h : C.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  let J := univ.filter fun i : Fin P.length => P.get i ∈ C ∧ i.val < P.length-5
  have hj : J.Nonempty := by
    obtain ⟨u,m⟩ := h
    obtain ⟨i,hi,rfl⟩ := pos _ m
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,m,hi⟩⟩
  obtain ⟨i,mi,min⟩ := exists_min_image J Fin.val hj
  have ci := (mem_filter.mp mi).2.1
  have rest : #(C.erase (P.get i)) ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨vj,vp⟩ := mem_erase.mp hv
    obtain ⟨wj,wp⟩ := mem_erase.mp hw
    obtain ⟨j,jb,rfl⟩ := pos _ vp
    obtain ⟨k,kb,rfl⟩ := pos _ wp
    have ij : i.val < j.val := lt_of_le_of_ne (min j (mem_filter.mpr ⟨mem_univ _,vp,jb⟩))
      (fun e => vj (congrArg P.get (Fin.ext e.symm)))
    have ik : i.val < k.val := lt_of_le_of_ne (min k (mem_filter.mpr ⟨mem_univ _,wp,kb⟩))
      (fun e => wj (congrArg P.get (Fin.ext e.symm)))
    have a := space ci vp ij
    have d := space ci wp ik
    rcases Nat.lt_trichotomy j.val k.val with lt|e|gt
    · have := space vp wp lt; omega
    · exact congrArg P.get (Fin.ext e)
    · have := space wp vp gt; omega
  have := card_erase_add_one ci
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem costRange {C W : Finset V} (st : strict G k S)
    (sub : C ⊆ S) (ws : W ⊆ C) (nz : 0 < #W) :
    k * #W + edges G (C \ W) < edges G C + ∑ z ∈ S \ C, d G W z := by
  have inside := ws.trans sub
  have low := st (S \ W) (Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset,fun e => by have := card_sdiff_add_card_eq_card inside; rw [e] at this;omega⟩)
  have sub' : C \ W ⊆ S \ W := sdiff_subset_sdiff sub (Subset.refl _)
  have eq : (S \ W) \ (C \ W) = S \ C := by
    ext z
    simp only [mem_sdiff]
    have := fun h : z ∈ W => ws h
    tauto
  let U := S \ C
  have shift (A : Finset V) : (∑ x ∈ A, d G U x) = ∑ x ∈ U, d G A x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G A U (fun _ => 1)
  have split : (∑ x ∈ U, d G C x) = (∑ x ∈ U, d G W x) + ∑ x ∈ U, d G (C \ W) x := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun x _ => split_d G ws x)
  rw [split_edges G sub',eq,split_edges G sub,shift,shift,split,
    ←card_sdiff_add_card_eq_card inside,Nat.mul_add] at low
  change k*#W + edges G (C \ W) < edges G C + ∑ x ∈ U, d G W x
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shortRange (p : Initial G S x y P) (b : Bip G S s) (st : strict G k S)
    (cap : #S ≤ 6*k) : P.length ≤ 16 := by
  by_contra! bad
  have big : 17 ≤ P.length := by omega
  let C := P.toFinset
  let W := (P.take (P.length-5)).toFinset
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have wc : W ⊆ C := fun z hz =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  have ws : #W = P.length-5 := by
    unfold W
    rw [List.toFinset_card_of_nodup (p.path.1.sublist (List.take_sublist _ _)),List.length_take]
    omega
  have ext : (∑ z ∈ S \ C, d G W z) ≤ 2*(#S-P.length) := by
    have h := sum_le_sum (s:=S \ C) fun z hz => p.windowRange b big hz
    have eq : #C = P.length := List.toFinset_card_of_nodup p.path.1
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset cs,eq,Nat.mul_comm] at h
    exact h
  have a := costRange st cs wc (by omega)
  have e : edges G C ≤ P.length+20 := p.internal b
  have le : P.length ≤ #S := (List.toFinset_card_of_nodup p.path.1).symm.le.trans (card_le_card cs)
  let D := P.drop (P.length-5)
  have nd : ((P.take (P.length-5)) ++ D).Nodup := by
    simpa [D] using p.path.1
  have dc : D.toFinset ⊆ C \ W := by
    intro x hx
    have m := List.mem_toFinset.mp hx
    exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_of_mem_drop m),
      fun h => (List.nodup_append.mp nd).2.2 x (List.mem_toFinset.mp h) x m rfl⟩
  have cnt : #D.toFinset = 5 := by
    rw [List.toFinset_card_of_nodup (List.nodup_append.mp nd).2.1]
    unfold D
    rw [List.length_drop]
    omega
  have ch : D.IsChain G.Adj := p.path.2.2.1.drop _
  have j : 1 < D.length := by unfold D;rw [List.length_drop];omega
  have low : ∀ z ∈ D.toFinset, 1 ≤ d G (C \ W) z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    apply card_pos.mpr
    cases i with
    | zero => exact ⟨D[1],mem_filter.mpr ⟨dc (List.mem_toFinset.mpr (List.getElem_mem _)),ch.getElem 0 j⟩⟩
    | succ i => exact ⟨D[i],mem_filter.mpr ⟨dc (List.mem_toFinset.mpr (List.getElem_mem _)),(ch.getElem i hi).symm⟩⟩
  have tail := (sum_le_sum low).trans (sum_le_sum_of_subset dc)
  rw [sum_const,smul_eq_mul,Nat.mul_one,cnt,hand] at tail
  have t := Nat.mul_le_mul_left k (show 12 ≤ #W by omega)
  omega

end Initial

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rangeParity (b : Bip G S s) (sub : ∀ z ∈ P, z ∈ S) (ch : P.IsChain G.Adj)
    {v : V} (hd : P.head? = some v) (i : Fin P.length) :
    s (P.get i) = s v ↔ i.val % 2 = 0 := by
  obtain ⟨i,hi⟩ := i
  rw [List.get_eq_getElem]
  change s P[i] = s v ↔ i % 2 = 0
  induction i with
  | zero =>
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd]
    simp
  | succ i ih =>
    have e := b _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getElem_mem _)) (ch.getElem i hi)
    specialize ih (by omega)
    revert e ih
    cases s P[i] <;> cases s P[i+1] <;> cases s v <;> simp <;> omega

section Core
variable {m : ℕ} {c : Coloring m} {g : Color} {S : Finset (Vertex m)}
  {s : Vertex m → Bool}

structure Supply (c : Coloring m) (g : Color) (S : Finset (Vertex m))
    (s : Vertex m → Bool) (k l : ℕ) : Prop where
  bip : Bip (c.colourGraph g) S s
  paths : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ q, l ≤ q → q ≤ 2*k →
      (s x = s y ↔ q % 2=1) → route c g S x y q

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem range15 (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    Supply c g S s k 15 := by
  obtain ⟨size,h⟩ := bipartitePaths hk up ord avoid st b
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
  obtain ⟨P,p⟩ := initial (G:=c.colourGraph g) (S:=S) (x:=x) (y:=y)
    ⟨T,t,by split at z <;> omega⟩
  have key (Q : List (Vertex m)) (q : PathOn (c.colourGraph g) S x y Q)
      (l : 10 ≤ Q.length) (u : Q.length ≤ n+1) : route c g S x y n := by
    induction r : n-Q.length using Nat.strong_induction_on generalizing Q with
    | ind i ih =>
      by_cases short : Q.length ≤ n-2
      · obtain ⟨R,r,e⟩ := extend10 hk up b st lim q l (by omega)
        exact ih (n-R.length) (by omega) R r (by omega) (by omega) rfl
      refine ⟨Q,q,?_⟩
      obtain ⟨_,sub,ch,f,last⟩ := q
      have pr := rangeParity b sub ch f ⟨Q.length-1,by omega⟩
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at last
      simp only [List.get_eq_getElem,last] at pr
      have iff := pr.symm.trans (eq_comm.trans isOdd)
      clear pr isOdd
      rcases iff with ⟨mp,mpr⟩
      by_cases e : n % 2=1
      · have := mpr e;omega
      have := mt mp e
      omega
  exact key P p.path p.long (by have := p.shortRange b st size;omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem range17 (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    Supply c g S s k 17 := by
  have p := range15 hk up ord avoid st b
  exact ⟨b,fun x hx y hy ne q lo => p.paths x hx y hy ne q (by omega)⟩
end Core
end Erdos556.OddSmall.Low
namespace Erdos556.OddSmall.Low
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour

def raise {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) :=
  T ∪ ((univ \ T).filter fun x => 2 ≤ d G T x)

variable {m k l q : ℕ} {c : Coloring m} {g : Color} {S T : Finset (Vertex m)}
  {x y z : Vertex m} {s : Vertex m → Bool}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem backwards (p : route c g S x y q) : route c g S y x q := by
  obtain ⟨P,⟨nd,sub,ch,f,last⟩,e⟩ := p
  exact ⟨P.reverse,⟨by simpa,by simpa,by simpa [List.isChain_reverse,adj_comm] using ch,
    by simpa,by simpa⟩,by simpa⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem prepend (p : route c g S x y q) (az : z ∉ S)
    (a : (c.colourGraph g).Adj z x) : route c g (insert z S) z y (q+1) := by
  obtain ⟨P,⟨nd,sub,ch,f,last⟩,e⟩ := p
  refine ⟨z :: P,⟨List.nodup_cons.mpr ⟨fun h => az (sub _ h),nd⟩,?_,
    ch.cons (by simpa [f] using a),rfl,by simp [List.getLast?_cons,last]⟩,by simp [e]⟩
  intro a ha
  exact mem_insert.mpr ((List.mem_cons.mp ha).imp_right (sub a))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem bigger (p : route c g S x y q) (sub : S ⊆ T) : route c g T x y q := by
  obtain ⟨P,⟨nd,inside,ch,f,last⟩,e⟩ := p
  exact ⟨P,⟨nd,fun a h => sub (inside a h),ch,f,last⟩,e⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Supply.grow (p : Supply c g S s k l) (room : l+1 ≤ 2*k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) :
    ∃ t, Supply c g (raise (c.colourGraph g) S) t k (l+2) := by
  let G := c.colourGraph g
  let R := raise G S
  have sub : S ⊆ R := subset_union_left
  have contacts (x) (hx : x ∈ R) (nx : x ∉ S) (y : Vertex m) :
      ∃ a ∈ S, G.Adj x a ∧ a ≠ y := by
    have h : 2 ≤ #(N G S x) := (mem_filter.mp ((mem_union.mp hx).resolve_left nx)).2
    have lt : #({y} : Finset (Vertex m)) < #(N G S x) := by simp;omega
    obtain ⟨a,ma,na⟩ := exists_mem_notMem_of_card_lt_card lt
    exact ⟨a,(mem_filter.mp ma).1,(mem_filter.mp ma).2,by simpa using na⟩
  have colour (x : Vertex m) :
      ∃ b : Bool, (x ∈ S → b = s x) ∧ (x ∈ R → ∀ a ∈ S, G.Adj x a → b ≠ s a) := by
    by_cases hx : x ∈ S
    · exact ⟨s x,fun _ => rfl,fun _ => p.bip _ hx⟩
    by_cases rx : x ∈ R
    case neg => exact ⟨false,by tauto,by tauto⟩
    obtain ⟨a,ha,ea,_⟩ := contacts x rx hx x
    refine ⟨!s a,by tauto,?_⟩
    intro _ b hb eb eq
    have diff : s a ≠ s b := by rw [←eq];simp
    have ne : a ≠ b := fun h => diff (congrArg s h)
    have r := p.paths _ ha _ hb ne (2*k) (by omega) le_rfl (by simp [diff])
    exact avoid (r.one hx ea.2 eb.2)
  choose t ht using colour
  have old (x) (hx : x ∈ S) := (ht x).1 hx
  have new (x) (hx : x ∈ R) := (ht x).2 hx
  have lift (x) (hx : x ∈ R) (nx : x ∉ S) (y) (hy : y ∈ S)
      (q : ℕ) (lo : l+2 ≤ q) (hi : q ≤ 2*k) (odd : t x = t y ↔ q % 2=1) :
      route c g R x y q := by
    obtain ⟨a,ha,e,ne⟩ := contacts _ hx nx y
    have parity : s a = s y ↔ (q-1) % 2=1 := by
      rw [old y hy] at odd
      have h := new x hx a ha e
      revert h odd
      cases t x <;> cases s a <;> cases s y <;> simp <;> omega
    have r := p.paths _ ha _ hy ne (q-1) (by omega) (by omega) parity
    have v := bigger (prepend r nx e) (insert_subset hx sub)
    rwa [show q-1+1=q by omega] at v
  refine ⟨t,?_,?_⟩
  · intro x hx y hy e eq
    by_cases ax : x ∈ S
    · rw [old x ax] at eq
      exact new _ hy _ ax e.symm eq.symm
    by_cases ay : y ∈ S
    · rw [old y ay] at eq
      exact new _ hx _ ay e eq
    obtain ⟨a,ha,ea,_⟩ := contacts _ hx ax x
    obtain ⟨b,hb,eb,ne⟩ := contacts _ hy ay a
    have same : s a = s b := by
      have l := new _ hx _ ha ea
      have r := new _ hy _ hb eb
      rw [eq] at l
      revert l r
      cases t y <;> cases s a <;> cases s b <;> simp
    have v := p.paths _ ha _ hb ne.symm (2*k-1) (by omega) (by omega) (iff_of_true same (by omega))
    exact avoid (v.two (by omega) ax ay e.ne ea.2 eb.2 e.2)
  intro x hx y hy ne q lo hi odd
  by_cases ax : x ∈ S
  · by_cases ay : y ∈ S
    · rw [old x ax,old y ay] at odd
      exact bigger (p.paths _ ax _ ay ne _ (by omega) hi odd) sub
    exact backwards (lift _ hy ay _ ax q lo hi (eq_comm.trans odd))
  by_cases ay : y ∈ S
  · exact lift _ hx ax _ ay q lo hi odd
  obtain ⟨a,ha,ea,_⟩ := contacts _ hx ax x
  obtain ⟨b,hb,eb,bne⟩ := contacts _ hy ay a
  have parity : s a = s b ↔ (q-2) % 2=1 := by
    have l := new _ hx _ ha ea
    have r := new _ hy _ hb eb
    revert l r odd
    cases t x <;> cases t y <;> cases s a <;> cases s b <;> simp <;> omega
  have r := p.paths _ ha _ hb bne.symm (q-2) (by omega) (by omega) parity
  have np : y ∉ insert x S := by simp [Ne.symm ne,ay]
  have z := prepend (backwards (prepend r ax ea)) np eb
  have v := bigger (backwards z) (insert_subset hy (insert_subset hx sub))
  rwa [show q-2+1+1=q by omega] at v

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Supply.cap (p : Supply c g S s k l) (hk : 4 ≤ k) (room : l+1 ≤ 2*k)
    (ord : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) : #S ≤ 6*k := by
  let L := S.filter fun x => s x = false
  let R := S.filter fun x => s x = true
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact p.bip x a y d ⟨ne,e⟩ (u.trans v.symm)
  have dis : Disjoint L R := disjoint_left.mpr (by
    intro x hx hy
    have eq := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction)
  have uni : L ∪ R = S := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    cases s x <;> simp
  have floor := pathFloor hk ord avoid (blank false) (blank true) dis
    (by
      intro x hx y hy
      rw [uni]
      have ne : x ≠ y := fun h => disjoint_left.mp dis hx (h.symm ▸ hy)
      exact p.paths _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne _ (by omega) le_rfl
        (by simp [(mem_filter.mp hx).2,(mem_filter.mp hy).2]))
    (by
      intro x hx y hy ne
      rw [uni]
      exact p.paths _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne _ (by omega) (by omega)
        (iff_of_true ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (by omega)))
    (by
      intro x hx y hy ne
      rw [uni]
      exact p.paths _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne _ (by omega) (by omega)
        (iff_of_true ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (by omega)))
  rw [uni,card_sdiff_of_subset (subset_univ _)] at floor
  simp only [card_univ,Fintype.card_fin,Vertex] at floor
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem two (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    let G := c.colourGraph g
    let A := raise G S
    (∃ u, Bip G A u) ∧ #(raise G A) ≤ 6*k := by
  have r := range15 hk up ord avoid st b
  obtain ⟨u,t⟩ := r.grow (by omega) avoid
  obtain ⟨_,h⟩ := t.grow (by omega) avoid
  exact ⟨⟨u,t.bip⟩,h.cap (by omega) (by omega) ord avoid⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem three (hk : 11 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    let G := c.colourGraph g
    let A := raise G S
    let B := raise G A
    (∃ u, Bip G A u) ∧ (∃ v, Bip G B v) ∧ #(raise G B) ≤ 6*k := by
  have r := range15 (by omega) up ord avoid st b
  obtain ⟨u,t⟩ := r.grow (by omega) avoid
  obtain ⟨v,z⟩ := t.grow (by omega) avoid
  obtain ⟨_,h⟩ := z.grow (by omega) avoid
  exact ⟨⟨u,t.bip⟩,⟨v,z.bip⟩,h.cap (by omega) (by omega) ord avoid⟩

end Erdos556.OddSmall.Low
end
