import Conjectures.Erdos.P556.OddEarlyLarge
import Conjectures.Erdos.P556.OddElevenOre
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- NineEarCount
section
namespace Erdos556.Nine.Ear

open Core Repair

variable {c : Coloring 33} {g : Color} {B H L R Z : Mask 33}
variable {n i j : Nat} {v : Nat → Vertex 33} {x a : Vertex 33}

def interiorList (n : Nat) (v : Nat → Vertex 33) : List (Vertex 33) :=
  List.ofFn (fun i : Fin (n-1) => v (i.val+1))

def region (n : Nat) (v : Nat → Vertex 33) : Mask 33 :=
  fun x => decide (x ∈ interiorList n v)

def pos (n : Nat) (v : Nat → Vertex 33) (x : Vertex 33) : Nat :=
  (interiorList n v).idxOf x + 1

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem atPos (m : region n v x = true) :
    0 < pos n v x ∧ pos n v x < n ∧ v (pos n v x) = x := by
  have mem : x ∈ interiorList n v := of_decide_eq_true m
  have h := List.idxOf_lt_length_of_mem mem
  have e := List.getElem_idxOf h
  have len : (interiorList n v).length = n-1 := by simp [interiorList]
  refine ⟨by unfold pos; omega,by unfold pos; omega,?_⟩
  unfold interiorList at h e
  rw [List.getElem_ofFn] at e
  exact e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem inRegion (v : Nat → Vertex 33) (lo : 0 < i) (hi : i < n) :
    region n v (v i) = true := by
  apply decide_eq_true
  exact List.mem_ofFn.mpr ⟨⟨i-1,by omega⟩,by simp [Nat.sub_add_cancel lo]⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem injectionBound {α : Type} {T : List α} {b : Nat} (code : α → Nat)
    (nd : T.Nodup) (bd : ∀ z ∈ T, code z < b)
    (inj : ∀ x ∈ T, ∀ y ∈ T, code x = code y → x = y) : T.length ≤ b := by
  have sub : T.map code ⊆ List.range b := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (bd z hz)
  simpa using (nd.map_on inj).length_le_of_subset sub

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem edgeDistinct (c : Coloring 33) (g : Color) : (edges c g).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact (List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).2)
  · apply (List.nodup_finRange _).pairwise_of_forall_ne
    intro i _ j _ ne p hi hj
    obtain ⟨x,_,eq⟩ := List.mem_map.mp hi
    obtain ⟨y,_,e⟩ := List.mem_map.mp hj
    exact ne (Prod.mk.inj (eq.trans e.symm)).1

namespace Shortest

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem regionSize (h : Shortest c g B H L n v) : size (region n v) = n-1 := by
  let T := interiorList n v
  have eq : T = (List.range (n-1)).map (fun i => v (i+1)) := by
    apply List.ext_getElem
    · simp [T,interiorList]
    intro i hi hj
    simp [T,interiorList,List.getElem_map]
  have nd : T.Nodup := by
    rw [eq]
    apply List.nodup_range.map_on
    intro i hi j hj e
    rw [List.mem_range] at hi hj
    have t := h.inj (i+1) (j+1) (by omega) (by omega) e
    omega
  have p : (verts (region n v)).Perm T := by
    apply (List.perm_ext_iff_of_nodup (distinctVerts _) nd).mpr
    intro x
    simp [region,T]
  rw [← verts_length,p.length_eq,eq,List.length_map,List.length_range]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem regionApart (h : Shortest c g B H L n v) : Apart (region n v) B := by
  intro x hx
  obtain ⟨l,r,e⟩ := atPos hx
  exact e ▸ (h.inside _ l r).1

private def code (n i j : Nat) : Nat :=
  if j = i+1 then i-1 else (n-2) + (j-i-2) + i % 2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem codeBound (h : Shortest c g B H L n v)
    (l : 0 < i) (t : i < j) (r : j < n) (e : c.color (v i) (v j) = g) :
    code n i j < 2*(n-2) ∧ (j = i+1 ∨ (j-i) % 2 = 0) := by
  by_cases a : j = i+1
  · unfold code; rw [if_pos a]; omega
  have ev : (j-i) % 2 = 0 := by
    by_contra ne
    exact h.noOddChord (by omega) (by omega) (by omega) e
  unfold code
  rw [if_neg a]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem codeInjective (h : Shortest c g B H L n v)
    {u w : Nat} (l : 0 < i) (t : i < j) (r : j < n)
    (ll : 0 < u) (tt : u < w) (rr : w < n)
    (e : c.color (v i) (v j) = g) (f : c.color (v u) (v w) = g)
    (same : code n i j = code n u w) : i = u ∧ j = w := by
  have a := (h.codeBound l t r e).2
  have b := (h.codeBound ll tt rr f).2
  unfold code at same
  split_ifs at same <;> try omega
  by_contra bad
  have span : j-i = w-u := by omega
  have cases : i+2 ≤ u ∨ u+2 ≤ i := by omega
  rcases cases with k|k
  · exact h.noDouble (t := j-i) k (by omega) (by omega)
      (by rw [show i+(j-i) = j by omega]; exact e)
      (by rw [show u+(j-i) = w by omega]; exact f)
  · exact h.noDouble (t := j-i) k (by omega) (by omega)
      (by rw [show u+(j-i) = w by omega]; exact f)
      (by rw [show i+(j-i) = j by omega]; exact e)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem regionEdges (h : Shortest c g B H L n v) :
    e c g (region n v) ≤ 2*(n-2) := by
  let T := (edges c g).filter (inside (region n v))
  let l := fun q : Vertex 33 × Vertex 33 => min (pos n v q.1) (pos n v q.2)
  let r := fun q : Vertex 33 × Vertex 33 => max (pos n v q.1) (pos n v q.2)
  have data : ∀ q ∈ T, 0 < l q ∧ l q < r q ∧ r q < n ∧
      c.color (v (l q)) (v (r q)) = g ∧
      min (v (l q)) (v (r q)) = q.1 ∧ max (v (l q)) (v (r q)) = q.2 := by
    rintro ⟨x,y⟩ m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    simp only [edges,List.mem_filter,decide_eq_true_eq] at a
    simp only [inside,Bool.and_eq_true] at b
    obtain ⟨u,w,x'⟩ := atPos b.1
    obtain ⟨t,z,y'⟩ := atPos b.2
    have ne : pos n v x ≠ pos n v y :=
      fun e => a.2.1.ne (x'.symm.trans ((congrArg v e).trans y'))
    unfold l r
    by_cases q : pos n v x < pos n v y
    · simp only [min_eq_left q.le,max_eq_right q.le,x',y']
      exact ⟨u,q,z,a.2.2,min_eq_left a.2.1.le,max_eq_right a.2.1.le⟩
    · have s : pos n v y < pos n v x := by omega
      simp only [min_eq_right s.le,max_eq_left s.le,x',y']
      exact ⟨t,s,w,(c.symmetric _ _).trans a.2.2,min_eq_right a.2.1.le,max_eq_left a.2.1.le⟩
  rw [e,List.countP_eq_length_filter]
  refine injectionBound (fun q => code n (l q) (r q)) ((edgeDistinct c g).filter _) ?_ ?_
  · intro q hq
    obtain ⟨u,t,w,e,_⟩ := data _ hq
    exact (h.codeBound u t w e).1
  · intro q hq z hz eq
    obtain ⟨a,b,d,e,m,t⟩ := data _ hq
    obtain ⟨f,i,j,k,o,p⟩ := data _ hz
    obtain ⟨x,y⟩ := h.codeInjective a b d f i j e k eq
    rw [x,y] at m t
    exact Prod.ext (m.symm.trans o) (t.symm.trans p)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem fromOutside (h : Shortest c g B H L n v)
    (zp : Apart Z (join (region n v) B)) (xz : x ∈ verts Z) :
    B x = false ∧ ∀ s, s ≤ n → v s ≠ x := by
  have p := zp _ (mem_verts.mp xz)
  simp [join] at p
  refine ⟨p.2,?_⟩
  rintro s hs rfl
  by_cases l : s = 0
  · subst s; exact Bool.noConfusion (p.2.symm.trans h.start)
  by_cases r : s = n
  · subst s; exact Bool.noConfusion (p.2.symm.trans h.stop)
  exact Bool.noConfusion (p.1.symm.trans (inRegion v (by omega) (by omega)))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem contactsBound (h : Shortest c g B H L n v)
    (ox : B x = false) (hx : H x = true) (ext : ∀ s, s ≤ n → v s ≠ x)
    (f : Nat → Nat) (b : Nat) (T : Nat → Prop)
    (range : ∀ i, 0 < i → i < n → c.color x (v i) = g → T i)
    (bd : ∀ i, 0 < i → i < n → T i → f i < b)
    (step : ∀ i j, 0 < i → i < j → j < n → T i → T j → f i = f j →
      i+4 ≤ j ∧ (j-i) % 2 = 0) : contacts c x g (verts (region n v)) ≤ b := by
  have inj : ∀ i j, 0 < i → i < n → 0 < j → j < n → c.color x (v i) = g →
      c.color x (v j) = g → f i = f j → ¬ i < j := by
    intro i j il ir jl jr a b eq lt
    have p := step i j il lt jr (range i il ir a) (range j jl jr b) eq
    exact h.noShortcut ox hx ext p.1 jr.le p.2 a b
  rw [contacts,List.countP_eq_length_filter]
  refine injectionBound (fun y => f (pos n v y)) ((distinctVerts _).filter _) ?_ ?_
  · intro y hy
    simp only [List.mem_filter,mem_verts,decide_eq_true_eq] at hy
    obtain ⟨l,r,e⟩ := atPos hy.1
    exact bd _ l r (range _ l r (by rw [e]; exact hy.2))
  · intro y hy z hz eq
    simp only [List.mem_filter,mem_verts,decide_eq_true_eq] at hy hz
    obtain ⟨l,r,e⟩ := atPos hy.1
    obtain ⟨u,w,t⟩ := atPos hz.1
    have a : c.color x (v (pos n v y)) = g := e.symm ▸ hy.2
    have b : c.color x (v (pos n v z)) = g := t.symm ▸ hz.2
    have k := inj _ _ l r u w a b eq
    have k' := inj _ _ u w l r b a eq.symm
    exact e.symm.trans ((congrArg v (show pos n v y = pos n v z by omega)).trans t)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem contactsFour (h : Shortest c g B H L n v)
    (hx : H x = true) (zp : Apart Z (join (region n v) B)) (xz : x ∈ verts Z) :
    contacts c x g (verts (region n v)) ≤ 4 := by
  obtain ⟨ox,ext⟩ := h.fromOutside zp xz
  apply h.contactsBound ox hx ext (fun i => i % 4) 4 (fun _ => True)
  · intros; trivial
  · intros; omega
  · intros; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem contactsHigh (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (long : 6 ≤ n) (hx : H x = true) (zp : Apart Z (join (region n v) B))
    (xz : x ∈ verts Z) (high : 2 ≤ contacts c x g (verts B)) :
    contacts c x g (verts (region n v)) ≤ allowance (n-1) := by
  obtain ⟨ox,ext⟩ := h.fromOutside zp xz
  let U := (verts B).filter (fun a => decide (c.color x a = g))
  rw [contacts,List.countP_eq_length_filter] at high
  change 2 ≤ U.length at high
  have da : 0 < U.length := by omega
  have dd : 1 < U.length := by omega
  have nd : U.Nodup := (distinctVerts _).filter _
  have ne : U[0] ≠ U[1] := fun e => Nat.zero_ne_one ((List.Nodup.getElem_inj_iff nd).mp e)
  have ma := List.getElem_mem da
  have md := List.getElem_mem dd
  simp only [U,List.mem_filter,mem_verts,decide_eq_true_eq] at ma md
  have same : L U[0] = L U[1] := by
    rcases oneSide avoid opp ox with miss|miss
    · have a : L U[0] ≠ true := fun t => miss _ (mem_verts.mpr t) ma.2
      have d : L U[1] ≠ true := fun t => miss _ (mem_verts.mpr t) md.2
      simp [a,d]
    · have a : R U[0] ≠ true := fun t => miss _ (mem_verts.mpr t) ma.2
      have d : R U[1] ≠ true := fun t => miss _ (mem_verts.mpr t) md.2
      have ea : join L R U[0] = true := (congrFun s.union U[0]).trans ma.1
      have ed : join L R U[1] = true := (congrFun s.union U[1]).trans md.1
      simp [join,a,d] at ea ed
      exact ea.trans ed.symm
  have range : ∀ i, 0 < i → i < n → c.color x (v i) = g → i ≤ 2 ∨ n ≤ i+2 := by
    intro i _ _ xi
    by_contra! bad
    exact h.highFar ox hx ext bad.1 bad.2 xi ma.1 md.1 ne ma.2 md.2 same
  unfold allowance
  split
  · apply h.contactsBound ox hx ext (fun i => i % 4) _ _ range <;> intros <;> omega
  · apply h.contactsBound ox hx ext (fun i => i % 2) _ _ range <;> intros <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem interiorBound (h : Shortest c g B H L n v)
    {T : List (Vertex 33 × Vertex 33)} (nd : T.Nodup)
    (data : ∀ q ∈ T, 1 < pos n v q.1 ∧ pos n v q.1+1 < n ∧
      v (pos n v q.1) = q.1 ∧ B q.2 = true ∧ c.color q.1 q.2 = g) :
    T.length ≤ (n-2)/2 := by
  let i := fun q : Vertex 33 × Vertex 33 => pos n v q.1
  have ne : v n ≠ v 0 := fun e => (Nat.ne_of_gt h.pos) (h.inj n 0 le_rfl (by omega) e)
  have info : ∀ q ∈ T, 1 < i q ∧ i q+1 < n ∧ v (i q) = q.1 ∧
      c.color (v (i q)) q.2 = g ∧
      ((q.2 = v 0 ∧ i q % 2 = 0) ∨ (q.2 = v n ∧ (n-i q) % 2 = 0)) := by
    intro q m
    obtain ⟨lo,hi,eq,a,e⟩ := data q m
    have edge : c.color (v (i q)) q.2 = g := by unfold i; rw [eq,e]
    exact ⟨lo,hi,eq,edge,h.interior lo hi a edge⟩
  refine injectionBound (fun q => if q.2 = v 0 then i q/2-1 else (n-i q)/2-1) nd ?_ ?_
  · intro q m
    obtain ⟨l,r,_⟩ := info q m
    split <;> omega
  · intro q mq p mp eq
    obtain ⟨u,w,t,e,a⟩ := info q mq
    obtain ⟨l,r,z,f,b⟩ := info p mp
    rcases a with ⟨a,m⟩|⟨a,m⟩ <;> rcases b with ⟨b,o⟩|⟨b,o⟩
    · rw [if_pos a,if_pos b] at eq
      exact Prod.ext (t.symm.trans ((congrArg v (show i q = i p by omega)).trans z)) (a.trans b.symm)
    · rw [a] at e; rw [b] at f
      exact False.elim (h.commonEnd u w l r e f)
    · rw [a] at e; rw [b] at f
      exact False.elim (h.commonEnd l r u w f e)
    · rw [if_neg (a ▸ ne : q.2 ≠ v 0),if_neg (b ▸ ne : p.2 ≠ v 0)] at eq
      exact Prod.ext (t.symm.trans ((congrArg v (show i q = i p by omega)).trans z)) (a.trans b.symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem regionCut (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (long : 6 ≤ n) : cut c g (region n v) B ≤ 8 + (n-2)/2 := by
  let P := region n v
  let f := fun q : Vertex 33 × Vertex 33 => decide (c.color q.1 q.2 = g)
  let T := (verts P ×ˢ verts B).filter f
  let p := fun q : Vertex 33 × Vertex 33 => decide (pos n v q.1 = 1 ∨ pos n v q.1 = n-1)
  have nd : T.Nodup := by
    apply List.Nodup.filter
    change ((verts P).flatMap (fun i => (verts B).map (fun j => (i,j)))).Nodup
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (distinctVerts B).map (fun _ _ h => (Prod.mk.inj h).2)
    · apply (distinctVerts P).pairwise_of_forall_ne
      intro i _ j _ ne q hi hj
      obtain ⟨x,_,eq⟩ := List.mem_map.mp hi
      obtain ⟨y,_,e⟩ := List.mem_map.mp hj
      exact ne (Prod.mk.inj (eq.trans e.symm)).1
  have sub : T.filter p ⊆ ([v 1,v (n-1)] ×ˢ verts B).filter f := by
    intro q m
    obtain ⟨t,e⟩ := List.mem_filter.mp m
    obtain ⟨a,b⟩ := List.mem_filter.mp t
    rw [List.mem_product] at a
    have eq := (atPos (mem_verts.mp a.1)).2.2
    refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨?_,a.2⟩,b⟩
    rcases of_decide_eq_true e with j|j <;> rw [j] at eq <;> simp [eq]
  have lo : (T.filter p).length ≤ 8 := by
    apply ((nd.filter _).length_le_of_subset sub).trans
    have a := s.price avoid opp (h.inside 1 (by omega) (by omega)).1
    have b := s.price avoid opp (h.inside (n-1) (by omega) (by omega)).1
    rw [←List.countP_eq_length_filter]
    simp [List.product_cons,List.countP_append,List.countP_map,f,Function.comp_def]
    exact Nat.add_le_add a b
  have hi : (T.filter (fun q => !p q)).length ≤ (n-2)/2 := by
    apply h.interiorBound (nd.filter _)
    intro q m
    obtain ⟨m,t⟩ := List.mem_filter.mp m
    obtain ⟨m,e⟩ := List.mem_filter.mp m
    rw [List.mem_product] at m
    obtain ⟨u,w,z⟩ := atPos (mem_verts.mp m.1)
    simp [p] at t
    exact ⟨by omega,by omega,z,mem_verts.mp m.2,of_decide_eq_true e⟩
  rw [cutProduct c g h.regionApart,List.countP_eq_length_filter]
  change T.length ≤ _
  rw [←(List.filter_append_perm p T).length_eq,List.length_append]
  exact Nat.add_le_add lo hi

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem charges (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (long : 6 ≤ n) (zp : Apart Z (join (region n v) B))
    (sub : ∀ x ∈ verts Z, H x = true)
    (missing : e c g B + h₀ (size B) (n-1) ≤ size B * size B / 4) :
    Charges c g B (region n v) Z := by
  refine ⟨by rw [h.regionSize]; omega,by rw [h.regionSize]; exact missing,?_,?_,?_⟩
  · rw [h.regionSize,chords]
    have a := h.regionEdges
    have b := h.regionCut s avoid opp long
    omega
  · intro x m high
    rw [h.regionSize]
    exact h.contactsHigh s avoid opp long (sub _ m) zp m high
  · intro x m _
    exact h.contactsFour (sub _ m) zp m

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem budget (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R)
    (lo : 17 ≤ size B) (hi : size B ≤ 23)
    (long : 6 ≤ n) (zp : Apart Z (join (region n v) B))
    (sub : ∀ x ∈ verts Z, H x = true)
    (missing : e c g B + h₀ (size B) (n-1) ≤ size B * size B / 4) :
    phi c g 4 (join Z (join (region n v) B)) ≤ 42 :=
  earBudget s avoid opp left right lo hi h.regionApart zp
    (h.charges s avoid opp long zp sub missing)

end Shortest
end Erdos556.Nine.Ear
end

-- OddEar
section
namespace Erdos556.OddEar
open Finset SimpleGraph Six Levels OddGeneral OddFinite
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D : Finset V} {v : ℕ → V} {p k r : ℕ}

structure Ear (G : SimpleGraph V) (S D : Finset V) (p : ℕ) (v : ℕ → V) : Prop where
  start : v 0 ∈ D
  stop : v (p+1) ∈ D
  internal : ∀ i, 1 ≤ i → i ≤ p → v i ∈ S \ D
  inj : ∀ i j, i ≤ p+1 → j ≤ p+1 → v i = v j → i = j
  edge : ∀ i, i ≤ p → G.Adj (v i) (v (i+1))

structure Least (G : SimpleGraph V) (S D : Finset V) (r p : ℕ) (v : ℕ → V) : Prop
    extends Ear G S D p v where
  eligible : r ≤ p
  least : ∀ n, r ≤ n → n < p → ∀ w, ¬ Ear G S D n w

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem minimize (h : ∃ n, r ≤ n ∧ ∃ w, Ear G S D n w) :
    ∃ p v, Least G S D r p v := by
  classical
  obtain ⟨le,w,hw⟩ := Nat.find_spec h
  exact ⟨Nat.find h,w,hw,le,fun n hn lt u hu => Nat.find_min h lt ⟨hn,u,hu⟩⟩

namespace Least

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem noCore (e : Least G S D r p v) (hp : 105 ≤ p) (hr : r ≤ 21)
    {i : ℕ} (lo : 21 ≤ i) (hi : i ≤ 52) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
    False := by
  by_cases eq : x = v 0
  · subst x
    let w := fun t : ℕ => if t = 0 then v 0 else v (i+t-1)
    apply e.least (p+1-i) (by omega) (by omega) w
    refine ⟨e.start,?_,?_,?_,?_⟩
    · rw [show w (p+1-i+1) = v (p+1) by unfold w; split; omega; congr 1; omega]
      exact e.stop
    · intro j a b
      unfold w
      rw [if_neg (by omega)]
      exact e.internal _ (by omega) (by omega)
    · intro j t hj ht h
      unfold w at h
      split_ifs at h
      · omega
      · have := e.inj _ _ (by omega) (by omega) h; omega
      · have := e.inj _ _ (by omega) (by omega) h; omega
      · have := e.inj _ _ (by omega) (by omega) h; omega
    · intro j hj
      by_cases h : j = 0
      · simpa [w,h] using a.symm
      unfold w
      rw [if_neg h,if_neg (by omega),show i+(j+1)-1 = i+j-1+1 by omega]
      exact e.edge _ (by omega)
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
theorem bypass (e : Least G S D r p v)
    {i j b : ℕ} (lo : 1 ≤ i) (hi : j ≤ p) (skip : i+b+2 ≤ j) (bit : b ≤ 1)
    (left : r ≤ p-j+i+b+1) (x : V)
    (direct : b = 0 → G.Adj (v i) (v j))
    (via : b = 1 → x ∈ S \ D ∧ (∀ t, t ≤ p+1 → x ≠ v t) ∧
      G.Adj (v i) x ∧ G.Adj x (v j)) : False := by
  let q := p-j+i+b+1
  let idx := fun t : ℕ => if t ≤ i then t else t+(j-(i+b+1))
  let w := fun t => if b = 1 ∧ t = i+1 then x else v (idx t)
  have endpos : idx (q+1) = p+1 := by unfold q idx; split <;> omega
  have up (t : ℕ) (ht : t ≤ q+1) : idx t ≤ p+1 := by
    unfold q at ht; unfold idx; split <;> omega
  apply e.least q left (by unfold q;omega) w
  refine ⟨by simpa [w,idx] using e.start, ?_, ?_, ?_, ?_⟩
  · unfold w
    rw [if_neg (by unfold q;omega),endpos]
    exact e.stop
  · intro t ht le
    unfold w
    split
    · exact (via (by omega)).1
    · apply e.internal
      · unfold idx; split <;> omega
      · unfold idx; unfold q at le; split <;> omega
  · intro a c ha hc eq
    unfold w at eq
    split_ifs at eq
    · omega
    · exact False.elim ((via (by omega)).2.1 (idx c) (up c hc) eq)
    · exact False.elim ((via (by omega)).2.1 (idx a) (up a ha) eq.symm)
    · have z := e.inj _ _ (up _ ha) (up _ hc) eq
      unfold idx at z
      split_ifs at z <;> omega
  · intro t ht
    have end1 : idx (i+b+1) = j := by unfold idx; split <;> omega
    by_cases a : t = i
    · subst t
      unfold w
      rw [if_neg (by omega), show idx i = i by simp [idx]]
      rcases show b = 0 ∨ b = 1 by omega with e0|e1
      · rw [if_neg (by omega),show i+1 = i+b+1 by omega,end1]
        exact direct e0
      rw [if_pos (by omega)]
      exact (via e1).2.2.1
    by_cases c : b = 1 ∧ t = i+1
    · unfold w
      rw [if_pos c,if_neg (by omega),show t+1 = i+b+1 by omega,end1]
      exact (via c.1).2.2.2
    have adj : idx (t+1) = idx t + 1 := by unfold idx; split_ifs <;> omega
    unfold w
    rw [if_neg c,if_neg (by omega),adj]
    exact e.edge _ (by have := up (t+1) (by omega); omega)

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem width (e : Least G S D r p v) (hp : 105 ≤ p) (hr : r ≤ 21)
    {i j : ℕ} (lo : 21 ≤ i) (hi : j ≤ 52) (gap : i+3 ≤ j)
    {x : V} (hx : x ∈ S) (a : G.Adj x (v i)) (b : G.Adj x (v j)) :
    False := by
  have out : x ∉ D := fun xd => e.noCore hp hr lo (by omega) xd a.symm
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
theorem short (e : Least G S D r p v) (hk : 53 ≤ k) (hr : r ≤ 21)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 105 ≤ p := by omega
  let I := Finset.Icc 21 52
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 32 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  have upper (x : V) (hx : x ∈ S) : d G T x ≤ 3 := by
    let J := I.filter fun i => G.Adj x (v i)
    have eq : d G T x = #J := by
      unfold d N T
      rw [filter_image, card_image_of_injOn (tiv.mono (filter_subset ..))]
    rw [eq]
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,m⟩ := exists_min_image J id ne
      obtain ⟨ui,a⟩ := mem_filter.mp hi
      have wi := (mem_Icc.mp ui).1
      have span : J ⊆ {i,i+1,i+2} := by
        intro j hj
        have le : i ≤ j := m j hj
        obtain ⟨uj,b⟩ := mem_filter.mp hj
        have wj := (mem_Icc.mp uj).2
        have n : ¬ i+3 ≤ j := fun g => e.width hp hr wi wj g hx a b
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have upper' := sum_le_sum upper
  rw [sum_const,smul_eq_mul] at upper'
  have eq : (∑ x ∈ T, d G S x) = ∑ x ∈ S, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T S (fun _ => 1)
  let R := T.filter fun x => k < d G S x
  have sizeR : 31 ≤ #R := by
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
end Least

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem close (e : Ear G S D p v) (sd : D ⊆ S) (hp : 1 ≤ p)
    (hδ : ∀ x ∈ D, #D+2 ≤ 2*d G D x)
    {q : ℕ} (lo : 3 ≤ q) (hi : q ≤ #D) : Occurs G S (q+p) := by
  have ne : v (p+1) ≠ v 0 := by
    intro eq
    have := e.inj _ _ le_rfl (by omega) eq
    omega
  obtain ⟨f,fi,fm,f0,fL,fe⟩ := OddPaths.williamson G hδ e.stop e.start ne lo hi
  let g := fun i : ℕ => if h : i < q then f ⟨i,h⟩ else v 0
  let w := fun i : ℕ => if i < q then g i else v (i-q+1)
  have inz (i : ℕ) (h : i < q) : w i = f ⟨i,h⟩ := by simp [w,g,h]
  have out (i : ℕ) (h : q ≤ i) : w i = v (i-q+1) := by simp [w,not_lt.mpr h]
  have outside (i : ℕ) (h : q ≤ i) (len : i < q+p) : w i ∈ S \ D := by
    rw [out i h]
    exact e.internal _ (by omega) (by omega)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i h
    by_cases a : i < q
    · rw [inz i a]; exact sd (fm _)
    exact (mem_sdiff.mp (outside i (by omega) h)).1
  · intro i j li lj eq
    by_cases a : i < q
    · by_cases b : j < q
      · rw [inz _ a,inz _ b] at eq
        exact congrArg Fin.val (fi eq)
      rw [inz _ a] at eq
      exact False.elim ((mem_sdiff.mp (outside j (by omega) lj)).2 (eq ▸ fm _))
    by_cases b : j < q
    · rw [inz _ b] at eq
      exact False.elim ((mem_sdiff.mp (outside i (by omega) li)).2 (eq.symm ▸ fm _))
    rw [out _ (by omega),out _ (by omega)] at eq
    have := e.inj _ _ (by omega) (by omega) eq
    omega
  · intro i hi'
    by_cases a : i+1 < q
    · rw [inz _ (by omega),inz _ a]
      exact fe _ _ rfl
    by_cases b : i < q
    · rw [show i = q-1 by omega,inz _ (by omega),fL,out _ (by omega),
        show q-1+1-q+1 = 1 by omega]
      exact e.edge 0 (by omega)
    rw [out _ (by omega),out _ (by omega),
      show i+1-q+1 = i-q+1+1 by omega]
    exact e.edge _ (by omega)
  · rw [out _ (by omega),inz _ (by omega),f0,show q+p-1-q+1 = p by omega]
    exact e.edge _ le_rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem closeLeast (hk : 53 ≤ k) (size : #S ≤ 8*k+1)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (sd : D ⊆ S) (count : #D+r = 2*k+1) (lo : 2 ≤ r) (hi : r ≤ 21)
    (δ : ∀ x ∈ D, k < d G D x)
    (existsEar : ∃ n, r ≤ n ∧ ∃ w, Ear G S D n w) :
    Occurs G S (2*k+1) := by
  obtain ⟨p,v,e⟩ := minimize existsEar
  have ep := e.eligible
  have short := e.short hk hi size weak
  have len : 2*k+1-p+p = 2*k+1 := by omega
  have hδ (x : V) (hx : x ∈ D) : #D+2 ≤ 2*d G D x := by
    have := δ x hx
    omega
  rw [← len]
  exact close e.toEar sd (by omega) hδ (by omega) (by omega)

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem trim {x : V} {Q : Finset V} {L : List V}
    (e : OddLinkage.Exit G S D x L) (hx : x ∈ Q) :
    ∃ y ∈ Q, ∃ a : List V, OddLinkage.Exit G S D y (y::a) ∧
      (∀ z ∈ a, z ∉ Q) ∧ (y::a) ⊆ L := by
  classical
  have h : ∃ y ∈ L, y ∈ Q := ⟨x,List.mem_of_mem_head? e.head,hx⟩
  clear hx
  induction L generalizing x with
  | nil => simp at h
  | cons u L ih =>
    by_cases rest : ∃ y ∈ L, y ∈ Q
    · have ne : L ≠ [] := by intro a; simp [a] at rest
      have last : (u::L).getLast? = L.getLast? := by cases L <;> simp_all
      let z := L.head ne
      have tail : OddLinkage.Exit G S D z L := by
        refine ⟨List.head?_eq_some_head ne,(List.nodup_cons.mp e.nd).2,e.chain.tail,
          fun v hv => e.inside _ (List.mem_cons_of_mem _ hv),?_,?_⟩
        · rw [← last]; exact e.stop
        · intro v hv vd
          rw [← last]
          exact e.interior v (List.mem_cons_of_mem _ hv) vd
      obtain ⟨y,yq,a,m,n,sub⟩ := ih tail rest
      exact ⟨y,yq,a,m,n,fun _ hv => List.mem_cons_of_mem _ (sub hv)⟩
    have eq := e.head
    simp only [List.head?_cons,Option.some.injEq] at eq
    subst x
    push Not at rest
    obtain ⟨y,hy,hq⟩ := h
    have q : u ∈ Q := by
      rcases List.mem_cons.mp hy with rfl|m
      · exact hq
      exact False.elim (rest y m hq)
    exact ⟨u,q,L,e,rest,fun _ hv => hv⟩

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem longerArc {n : ℕ} (hn : 2 ≤ n) (len : 2*r ≤ n+3)
    {f : Fin n → V} (fi : Function.Injective f)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (i j : Fin n) (ne : i ≠ j) :
    ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ x ∈ L, x ∈ univ.image f) ∧ r ≤ L.length ∧
      L.head? = some (f i) ∧ L.getLast? = some (f j) := by
  let _ : NeZero n := ⟨by omega⟩
  have gen (a b : Fin n) (d : ℕ) (lt : d < n) (eq : a + Fin.ofNat n d = b) :
      ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧
        (∀ x ∈ L, x ∈ univ.image f) ∧ L.length = d+1 ∧
        L.head? = some (f a) ∧ L.getLast? = some (f b) := by
    let g := fun s : Fin (d+1) => f (a + Fin.ofNat n s.val)
    let L := List.ofFn g
    have gl : L.length = d+1 := List.length_ofFn
    have get (t : ℕ) (ht : t < L.length) : L[t] = f (a + Fin.ofNat n t) :=
      List.getElem_ofFn ht
    refine ⟨L,List.nodup_ofFn.mpr ?_,List.isChain_iff_getElem.mpr ?_,?_,gl,?_,?_⟩
    · intro s t e
      have v := congrArg Fin.val (add_left_cancel (fi e))
      change s.val % n = t.val % n at v
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at v
      exact Fin.ext v
    · intro s h
      rw [get,get,EvenCore.ofSucc hn,← add_assoc,← next_eq_add_one hn]
      exact fe _
    · intro x hx
      obtain ⟨t,ht,eqt⟩ := List.getElem_of_mem hx
      rw [← eqt,get]
      exact mem_image_of_mem _ (mem_univ _)
    · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]
      simp
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),get,gl,
        show d+1-1=d by omega,eq]
  let d := (j-i).val
  have lt : d < n := (j-i).isLt
  have eq : i + Fin.ofNat n d = j := by simp [d]
  by_cases h : r ≤ d+1
  · obtain ⟨L,a,b,c,m,u,v⟩ := gen i j d lt eq
    exact ⟨L,a,b,c,by omega,u,v⟩
  have pos : d ≠ 0 := by intro t; rw [t] at eq; simp [ne] at eq
  have rev : j + Fin.ofNat n (n-d) = i := by
    rw [← eq,add_assoc,← EvenCore.ofAdd,Nat.add_sub_of_le lt.le]
    simp
  obtain ⟨L,a,b,c,m,u,v⟩ := gen j i (n-d) (by omega) rev
  exact ⟨L.reverse,List.nodup_reverse.mpr a,
    List.isChain_reverse.mpr (b.imp (fun _ _ e => e.symm)),
    fun x hx => c _ (List.mem_reverse.mp hx),by rw [List.length_reverse];omega,
    by rw [List.head?_reverse,v],by rw [List.getLast?_reverse,u]⟩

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
theorem linkedEar (nc : OddBlock.NoCut G S) (sd : D ⊆ S) (size : 2 ≤ #D)
    {n : ℕ} (hn : 2 ≤ n) (len : 2*r ≤ n+3) (cycle : Occurs G (S \ D) n) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  obtain ⟨f,fi,fm,fe⟩ := cycle
  let Q := univ.image f
  have qs : Q ⊆ S \ D := by
    intro x h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact fm _
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : f i ≠ f j := fi.ne (by simp [i,j])
  obtain ⟨a,b,u,v,dis⟩ := OddLinkage.two G nc sd size (f i) (f j)
    (mem_sdiff.mp (fm i)).1 (mem_sdiff.mp (fm j)).1 ne
  obtain ⟨x,hx,L,ex,lq,la⟩ := trim u (show f i ∈ Q from mem_image_of_mem _ (mem_univ _))
  obtain ⟨y,hy,R,ey,rq,rb⟩ := trim v (show f j ∈ Q from mem_image_of_mem _ (mem_univ _))
  have sep : L.Disjoint R := List.disjoint_left.mpr fun z zl zr =>
    List.disjoint_left.mp dis (la (List.mem_cons_of_mem _ zl)) (rb (List.mem_cons_of_mem _ zr))
  have xy := List.disjoint_iff_ne.mp dis x (la (by simp)) y (rb (by simp))
  obtain ⟨s,_,rfl⟩ := mem_image.mp hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hy
  obtain ⟨P,a1,a2,a3,a4,a5,a6⟩ := longerArc hn len fi fe s t (fun e => xy (congrArg f e))
  exact combine qs (mem_image_of_mem _ (mem_univ s)) (mem_image_of_mem _ (mem_univ t))
    ex ey lq rq sep a1 a2 a3 a4 a5 a6

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem force53 (hk : 53 ≤ k) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S)
    (long : ∃ j, 17 ≤ j ∧ j % 2 = 1 ∧ Occurs G S j) :
    Occurs G S (2*k+1) := by
  by_contra no
  obtain ⟨D,sd,r,count,lo,hi,δ,n,hn,len,cy⟩ :=
    denseAndCycle53 G hk ht size cap h weak long no
  have ear := linkedEar nc sd (by omega) (by omega) len cy
  exact no (closeLeast hk (by omega) weak sd count lo hi δ ear)

end Erdos556.OddEar
end

-- OddLong
section
namespace Erdos556.OddLong
open Finset SimpleGraph Six Levels OddBlock OddLinkage

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S Y T : Finset V} {k n : Nat}

def LongOdd (S : Finset V) := ∃ l : Nat, 17 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem terminal (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ 20) ≤ 1) :
    ∃ n : Nat, ∃ p : Nat → V, 0 < n ∧
      (∀ i, i < n → p i ∈ S) ∧
      (∀ i j, i < n → j < n → p i = p j → i = j) ∧
      (∀ i, i+1 < n → G.Adj (p i) (p (i+1))) ∧
      21 ≤ #((range n).filter fun i => G.Adj (p 0) (p i)) := by
  classical
  let ok := fun L : List V => L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S
  have bound (L : List V) (h : ok L) : L.length ≤ #S := by
    rw [← List.toFinset_card_of_nodup h.1]
    exact card_le_card fun x hx => h.2.2 _ (List.mem_toFinset.mp hx)
  obtain ⟨x,xs,xh⟩ := exists_mem_notMem_of_card_lt_card (show
    #(S.filter fun x => d G S x ≤ 20) < #S by omega)
  have dx : 20 < d G S x := lt_of_not_ge fun e => xh (mem_filter.mpr ⟨xs,e⟩)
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
  obtain ⟨a,r,good,eq,deg⟩ : ∃ a r, ok (a::r) ∧ (a::r).length=m ∧ 21 ≤ d G S a := by
    by_cases hd : 21 ≤ d G S (L.head nz)
    · exact ⟨_,L.tail,by rwa [List.cons_head_tail],by rwa [List.cons_head_tail],hd⟩
    have endhigh : 21 ≤ d G S (L.getLast nz) := by
      by_contra he
      have e := card_le_one.mp low _ (mem_filter.mpr ⟨ol.2.2 _ (List.head_mem nz),
        (by omega : d G S (L.head nz) ≤ 20)⟩) _ (mem_filter.mpr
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

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem chord {p : Nat → V} {i j : Nat}
    (mem : ∀ t, t < n → p t ∈ S)
    (inj : ∀ r s, r < n → s < n → p r = p s → r = s)
    (step : ∀ t, t+1 < n → G.Adj (p t) (p (t+1)))
    (hi : 1 ≤ i) (ij : i < j) (hj : j < n) (a : G.Adj (p 0) (p i))
    (b : G.Adj (p 0) (p j)) : Occurs G S (j-i+2) := by
  let w := fun r : Nat => if r = 0 then p 0 else p (i+r-1)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t ht;unfold w;split <;> exact mem _ (by omega)
  · intro r s hr hs h
    unfold w at h;split_ifs at h <;> have := inj _ _ (by omega) (by omega) h <;> omega
  · intro t ht
    by_cases h : t = 0
    · subst t;simpa [w] using a
    rw [show w t = p (i+t-1) by simp [w,h],
      show w (t+1) = p (i+t-1+1) by simp [w,show i+t-1+1=i+t by omega]]
    exact step _ (by omega)
  · simpa [w,Nat.add_sub_of_le ij.le] using b.symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem big_even (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ 20) ≤ 1)
    (miss : ¬ LongOdd G S) : ∃ l, 32 ≤ l ∧ l % 2 = 0 ∧ Occurs G S l := by
  obtain ⟨n,p,_,mem,inj,step,many⟩ := terminal G size low
  let I := (range n).filter fun i => G.Adj (p 0) (p i)
  have d1 : 1 < n := by
    have e : #I ≤ n := (card_filter_le ..).trans (card_range n).le
    change 21 ≤ #I at many; omega
  have one := step 0 d1
  have cap (i) (h : i ∈ I) (even : i % 2=0) : i ≤ 14 := by
    obtain ⟨r,a⟩ := mem_filter.mp h
    by_contra hh
    exact miss ⟨_,by omega,by omega,chord G mem inj step le_rfl (by omega : 1 < i)
      (mem_range.mp r) one a⟩
  obtain ⟨t,ht,ts⟩ := exists_mem_notMem_of_card_lt_card
    (show #(range 19) < #I by rw [card_range];exact lt_of_lt_of_le (by decide : 19 < 21) many)
  have t19 : 19 ≤ t := by rw [mem_range] at ts;omega
  have to' : t % 2 = 1 := by have := cap t ht;omega
  let J := (range 31).filter fun i => i % 2=1 ∨ 6 ≤ i ∧ i ≤ 14
  have cardJ : #J = 20 := by decide +kernel
  obtain ⟨j,hj,jn⟩ := exists_mem_notMem_of_card_lt_card
    (show #J < #I from cardJ.trans_lt many)
  have oj : j % 2=1 := by
    by_contra h
    have b := cap j hj (by omega)
    have sm : j < 6 := by
      by_contra ge
      exact jn (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr ⟨by omega,b⟩⟩)
    obtain ⟨_,adj⟩ := mem_filter.mp hj
    have pos : 1 ≤ j := by
      by_contra hh
      rw [show j = 0 by omega] at adj
      exact adj.ne rfl
    have cyc := chord G mem inj step pos (by omega : j < t) (mem_range.mp (mem_filter.mp ht).1)
      adj (mem_filter.mp ht).2
    exact miss ⟨_,by omega,by omega,cyc⟩
  have large : 31 ≤ j := by
    by_contra h
    exact jn (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl oj⟩)
  have cyc := chord G mem inj step (by decide : 1 ≤ 1) (by omega : 1 < j)
    (mem_range.mp (mem_filter.mp hj).1) one (mem_filter.mp hj).2
  exact ⟨_,by omega,by omega,cyc⟩

section Arcs
omit [DecidableEq V] [DecidableRel G.Adj]
variable [NeZero n] {v : Fin n → V} {P : List V} {x y : V} {i j : Fin n}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem forward {h : Nat}
    (wide : 32 ≤ n) (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i)))
    (big : 16 ≤ h) (small : h < n) (arrive : i + Fin.ofNat n h = j)
    (head : P.head? = some (v j)) (last : P.getLast? = some (v i))
    (nd : P.Nodup) (chain : P.IsChain G.Adj) (inside : ∀ z ∈ P, z ∈ S)
    (only : ∀ t, v t ∈ P → t = i ∨ t = j) :
    Occurs G S (P.length+h-1) := by
  have nz : P ≠ [] := by intro e; simp [e] at head
  have pos : 0 < P.length := List.length_pos_of_ne_nil nz
  let w := fun r : Nat => if e : r < P.length then P[r] else v (i + Fin.ofNat n (r+1-P.length))
  have atP (r) (hr : r < P.length) : w r = P[r] := dif_pos hr
  have wh : w 0 = v j := by
    obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp head
    rfl
  have arc (r) (hr : P.length ≤ r+1) : w r = v (i + Fin.ofNat n (r+1-P.length)) := by
    by_cases e : r < P.length
    · rw [atP _ e,show r+1-P.length=0 by omega,Fin.ofNat_zero,add_zero]
      rw [List.getLast?_eq_getLast_of_ne_nil nz,List.getLast_eq_getElem] at last
      simpa [show r = P.length-1 by omega] using Option.some.inj last
    exact dif_neg e
  have distinct {a b} (ha : a < n) (hb : b < n)
      (e : i + Fin.ofNat n a = i + Fin.ofNat n b) : a = b := by
    have f := congrArg Fin.val (add_left_cancel e)
    simpa [Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using f
  have away (r s : Nat) (hr : r < P.length) (hs : P.length ≤ s)
      (end' : s < P.length+h-1) (eq : w r = w s) : False := by
    rw [atP _ hr,arc _ (by omega)] at eq
    rcases only (i + Fin.ofNat n (s+1-P.length)) (eq ▸ List.getElem_mem hr) with e|e
    · have f := distinct (a:=s+1-P.length) (b:=0) (by omega) (by omega) (by simpa using e)
      omega
    · have f := distinct (by omega) small (e.trans arrive.symm);omega
  have step (r) (hr : P.length ≤ r+1) :
      G.Adj (w r) (v (i+Fin.ofNat n (r+2-P.length))) := by
    have f := vadj (i + Fin.ofNat n (r+1-P.length))
    rw [next_eq_add_one (by omega),add_assoc,← EvenCore.ofSucc (by omega),
      show r+1-P.length+1=r+2-P.length by omega] at f
    rwa [arc _ hr]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro r _
    by_cases hr : r < P.length
    · rw [atP _ hr];exact inside _ (List.getElem_mem _)
    rw [arc _ (by omega)];exact vs _
  · intro r s hr hs e
    by_cases a : r < P.length
    · by_cases b : s < P.length
      · rw [atP _ a,atP _ b] at e
        exact nd.getElem_inj_iff.mp e
      exact False.elim (away r s a (by omega) hs e)
    by_cases b : s < P.length
    · exact False.elim (away s r b (by omega) hr e.symm)
    rw [arc r (by omega),arc s (by omega)] at e
    have := distinct (by omega) (by omega) (vi e)
    omega
  · intro r _
    by_cases e : r+1 < P.length
    · rw [atP _ (by omega),atP _ e]
      exact chain.getElem _ e
    rw [arc (r+1) (by omega)]
    exact step r (by omega)
  · have f := step (P.length+h-1-1) (by omega)
    rw [show P.length+h-1-1+2-P.length=h by omega,arrive] at f
    rwa [wh]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem move {h : Nat} (le : h < n) (e : i.val+h=j.val ∨ i.val+h=j.val+n) :
    i + Fin.ofNat n h = j := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt le]
  rcases e with e|e <;> simp [e,Nat.mod_eq_of_lt j.isLt]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem parity (wide : 32 ≤ n) (even : n % 2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ LongOdd G S)
    (head : P.head? = some (v j)) (last : P.getLast? = some (v i))
    (nd : P.Nodup) (chain : P.IsChain G.Adj) (inside : ∀ z ∈ P, z ∈ S)
    (only : ∀ t, v t ∈ P → t = i ∨ t = j) (ne : i ≠ j) :
    (j.val+P.length) % 2 = (i.val+1) % 2 := by
  have pos : 2 ≤ P.length := by
    obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp head
    cases a with
    | nil => exact False.elim (ne (vi (Option.some.inj last).symm))
    | cons => simp
  have ineq : i.val ≠ j.val := fun e => ne (Fin.ext e)
  let h := if i.val < j.val then j.val-i.val else j.val+n-i.val
  have ar : 0 < h ∧ h < n ∧ (i.val+h=j.val ∨ i.val+h=j.val+n) := by unfold h;split <;> omega
  by_contra wrong
  by_cases he : 16 ≤ h
  · exact miss ⟨_,by omega,by omega,forward G wide vi vs vadj he ar.2.1
      (move ar.2.1 ar.2.2) head last nd chain inside only⟩
  have rev := forward G wide vi vs vadj (by omega : 16 ≤ n-h) (by omega)
    (move (i:=j) (j:=i) (by omega : n-h < n) (by omega))
    (by rw [List.head?_reverse,last] : P.reverse.head? = some (v i))
    (by rw [List.getLast?_reverse,head]) (List.nodup_reverse.mpr nd)
    (List.isChain_reverse.mpr (chain.imp fun _ _ e => e.symm))
    (fun _ hm => inside _ (List.mem_reverse.mp hm))
    (fun t ht => (only t (List.mem_reverse.mp ht)).symm)
  rw [List.length_reverse] at rev
  exact miss ⟨_,by omega,by omega,rev⟩
end Arcs

section Colouring
omit [DecidableRel G.Adj]
variable {f g : V → Nat} {x y : V} {L : List V}

def cutGraph (f : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x % 2 ≠ f y % 2
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.2 rfl⟩

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem chainMod (a : L.head? = some x) (b : L.getLast? = some y)
    (p : L.IsChain (cutGraph G f).Adj) : (f x + L.length) % 2 = (f y + 1) % 2 := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp a
  induction l generalizing x with
  | nil =>
    have h : x=y := Option.some.inj b
    rw [h];rfl
  | cons z l ih =>
    obtain ⟨⟨_,ne⟩,rest⟩ := List.isChain_cons_cons.mp p
    have h := ih (x:=z) rfl (by rwa [List.getLast?_cons_cons] at b) rest
    rw [List.length_cons];omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem exitCopy (e : Exit (cutGraph G f) T Y x L) (eq : ∀ z ∈ T, g z = f z) :
    Exit (cutGraph G g) T Y x L := by
  refine ⟨e.head,e.nd,?_,e.inside,e.stop,e.interior⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  obtain ⟨a,h⟩ := e.chain.getElem i hi
  refine ⟨a,?_⟩
  rwa [eq _ (e.inside _ (List.getElem_mem _)),eq _ (e.inside _ (List.getElem_mem _))]

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem goodCopy (good : Good (cutGraph G f) T Y) (eq : ∀ z ∈ T, g z = f z) :
    Good (cutGraph G g) T Y := by
  intro u hu v hv hne
  obtain ⟨a,b,ea,eb,d⟩ := good u hu v hv hne
  exact ⟨a,b,exitCopy G ea eq,exitCopy G eb eq,d⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem paint (nd : L.Nodup) (outx : x ∉ L) (outy : y ∉ L)
    (ch : (x::(L++[y])).IsChain G.Adj)
    (eq : (f x+L.length+1) % 2=f y % 2) :
    ∃ g, (∀ z ∉ L, g z = f z) ∧ (x::(L++[y])).IsChain (cutGraph G g).Adj := by
  induction L generalizing x f with
  | nil =>
    refine ⟨f,fun _ _ => rfl,List.IsChain.cons_cons ⟨(List.isChain_cons_cons.mp ch).1,?_⟩
      (by simp)⟩
    simp only [List.length_nil] at eq;omega
  | cons a b ih =>
    obtain ⟨an,bn⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at outx outy
    obtain ⟨xa,tail⟩ := List.isChain_cons_cons.mp ch
    let c := fun z => if z=a then f x+1 else f z
    have ca : c a = f x+1 := by simp [c]
    have cy : c y = f y := by simp [c,outy.1]
    have alt : (c a+b.length+1) % 2=c y % 2 := by
      rw [ca,cy]; rw [List.length_cons] at eq;omega
    obtain ⟨g,gc,ch'⟩ := ih bn an outy.2 tail alt
    refine ⟨g,?_,List.IsChain.cons_cons ⟨xa,?_⟩ ch'⟩
    · intro z hz
      simp only [List.mem_cons,not_or] at hz
      rw [gc _ hz.2];simp [c,hz.1]
    · rw [gc _ outx.2,gc _ an,ca,show c x=f x by simp [c,outx.1]]
      omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem earMod [NeZero n] {v : Fin n → V}
    (wide : 32 ≤ n) (even : n % 2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ LongOdd G S)
    (ts : T ⊆ S) (yt : univ.image v ⊆ T)
    (good : Good (cutGraph G f) T (univ.image v)) (col : ∀ i, f (v i) % 2=i.val % 2)
    (xt : x ∈ T) (yt' : y ∈ T) (ne : x ≠ y) (ear : Ear G T S x y L) :
    (f x+L.length+1) % 2=f y % 2 := by
  obtain ⟨a,b,ea,eb,ds⟩ := good x xt y yt' ne
  have ha : a ≠ [] := by intro e;have := ea.head;simp [e] at this
  have hb : b ≠ [] := by intro e;have := eb.head;simp [e] at this
  obtain ⟨j,_,ja⟩ := mem_image.mp (ea.stop _ (List.getLast?_eq_getLast_of_ne_nil ha))
  obtain ⟨i,_,ib⟩ := mem_image.mp (eb.stop _ (List.getLast?_eq_getLast_of_ne_nil hb))
  have al : a.getLast? = some (v j) := by rw [ja,List.getLast?_eq_getLast_of_ne_nil ha]
  have bl : b.getLast? = some (v i) := by rw [ib,List.getLast?_eq_getLast_of_ne_nil hb]
  have ij : i ≠ j := by
    intro e
    exact List.disjoint_left.mp ds (List.mem_of_mem_getLast? al)
      (List.mem_of_mem_getLast? (e ▸ bl))
  have chain : (a.reverse ++ (L ++ b)).IsChain G.Adj := by
    have ac : a.reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (ea.chain.imp fun _ _ e => e.1.symm)
    have bc : b.IsChain G.Adj := eb.chain.imp fun _ _ e => e.1
    have c : ([x] ++ (L ++ [y])).IsChain G.Adj := ear.chain
    obtain ⟨_,d,e⟩ := List.isChain_append.mp c
    obtain ⟨r,_,s⟩ := List.isChain_append.mp d
    apply ac.append (r.append bc (by rw [eb.head];exact s))
    rw [List.getLast?_reverse,ea.head,List.head?_append,eb.head]
    simpa only [List.getLast?_singleton,List.head?_append,List.head?_cons] using e
  have away : a.reverse.Disjoint L := List.disjoint_left.mpr fun z hz hl =>
    (mem_sdiff.mp (ear.outside z hl)).2 (ea.inside _ (List.mem_reverse.mp hz))
  have away' : L.Disjoint b := List.disjoint_left.mpr fun z hl hz =>
    (mem_sdiff.mp (ear.outside z hl)).2 (eb.inside _ hz)
  have dis : a.reverse.Disjoint b := List.disjoint_left.mpr fun _ hm =>
    List.disjoint_left.mp ds (List.mem_reverse.mp hm)
  have nd := (List.nodup_reverse.mpr ea.nd).append (ear.nd.append eb.nd away')
    (List.disjoint_append_right.mpr ⟨away,dis⟩)
  have inside : ∀ z ∈ a.reverse ++ (L ++ b), z ∈ S := by
    intro z hz
    simp only [List.mem_append,List.mem_reverse] at hz
    rcases hz with h|h|h
    · exact ts (ea.inside _ h)
    · exact (mem_sdiff.mp (ear.outside _ h)).1
    · exact ts (eb.inside _ h)
  have only : ∀ t, v t ∈ a.reverse ++ (L ++ b) → t=i ∨ t=j := by
    intro t ht
    have m : v t ∈ univ.image v := mem_image_of_mem _ (mem_univ t)
    simp only [List.mem_append,List.mem_reverse] at ht
    rcases ht with h|h|h
    · exact Or.inr (vi (Option.some.inj ((ea.interior _ h m).symm.trans al)))
    · exact False.elim ((mem_sdiff.mp (ear.outside _ h)).2 (yt m))
    · exact Or.inl (vi (Option.some.inj ((eb.interior _ h m).symm.trans bl)))
  have par := parity G wide even vi vs vadj miss
    (by rw [List.head?_append,List.head?_reverse,al];rfl :
      (a.reverse ++ (L ++ b)).head?=some (v j))
    (by rw [List.getLast?_append,List.getLast?_append,bl];rfl)
    nd chain inside only ij
  rw [List.length_append,List.length_append,List.length_reverse] at par
  have ca := chainMod G ea.head al ea.chain
  have cb := chainMod G eb.head bl eb.chain
  have ci := col i
  have cj := col j
  omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem notCut (odd : OddIn G S)
    (proper : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x % 2 ≠ f y % 2) : False := by
  obtain ⟨l,hl,par,v,_,vs,adj⟩ := odd
  let a : Fin l := ⟨0,by omega⟩
  have alt (i : Fin l) := proper _ (vs i) _ (vs (next i)) (adj i)
  have val (i : Nat) (hi : i < l) : f (v ⟨i,hi⟩) % 2=(f (v a)+i) % 2 := by
    induction i with
    | zero => rfl
    | succ r ih =>
      have q : r < l := by omega
      have t := alt ⟨r,q⟩
      rw [show next (⟨r,q⟩ : Fin l)=⟨r+1,hi⟩ from Fin.ext (next_val_of_lt hi)] at t
      have := ih q
      omega
  have last := val (l-1) (by omega)
  have h := alt ⟨l-1,by omega⟩
  rw [show next (⟨l-1,by omega⟩ : Fin l)=a from Fin.ext (next_val_of_last
    (by change l-1+1=l;omega))] at h
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem force [NeZero n] (wide : 32 ≤ n) (even : n % 2=0)
    (ring : Occurs G S n) (odd : OddIn G S) (nc : NoCut G S) : LongOdd G S := by
  classical
  by_contra miss
  obtain ⟨v,vi,vs,vadj⟩ := ring
  let Y := univ.image v
  have size : 2 ≤ #Y := by
    unfold Y;rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin];omega
  have sub : Y ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vs _
  let P := fun T => Y ⊆ T ∧ ∃ f : V → Nat,
    Good (cutGraph G f) T Y ∧ ∀ i, f (v i) % 2=i.val % 2
  let c := fun x => if e : ∃ i, v i=x then e.choose.val else 0
  have py : P Y := by
    refine ⟨Subset.refl _,c,fun u hu w hw uw =>
      ⟨[u],[w],root _ hu,root _ hw,by simp [uw.symm]⟩,?_⟩
    intro i
    have e : ∃ j, v j=v i := ⟨i,rfl⟩
    simp only [c,dif_pos e,vi e.choose_spec]
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,f,good,col⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    apply notCut G (f:=f) odd
    intro x hx y hy xy
    have ear : Ear G S S x y [] := ⟨by simp,by simp [xy],by simp⟩
    have par := earMod G wide even vi vs vadj miss (Subset.refl _) yt good col hx hy xy.ne ear
    simp only [List.length_nil] at par;omega
  obtain ⟨u,ut,w,wt,uw,L,np,h⟩ := cross G nc t (size.trans (card_le_card yt)) e
  have par := earMod G wide even vi vs vadj miss t yt good col ut wt uw h
  have out (r) (hr : r ∈ T) : r ∉ L :=
    fun m => (mem_sdiff.mp (h.outside _ m)).2 hr
  obtain ⟨g,eq,chain⟩ := paint G h.nd (out _ ut) (out _ wt) h.chain par
  have same : ∀ r ∈ T, g r = f r := fun _ hr => eq _ (out _ hr)
  let U := T ∪ L.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (h.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear : Ear (cutGraph G g) T U u w L := ⟨h.nd,chain,fun z hz =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hz),
      (mem_sdiff.mp (h.outside _ hz)).2⟩⟩
  have gu := extend _ (goodCopy G good same) tu yt ut wt uw ear (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have gc : ∀ i, g (v i) % 2=i.val % 2 := fun i => by
    rw [same _ (yt (mem_image_of_mem _ (mem_univ i))),col]
  have equal := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,g,gu,gc⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have al : a ∈ L := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr al)
  exact out a (equal.symm ▸ au) al
end Colouring

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem long (hk : 20 ≤ k) (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S) :
    ∃ l : Nat, 17 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l := by
  have size := odd_size G odd
  have b : #(S.filter fun x => d G S x ≤ 20) ≤ 1 :=
    le_trans (card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (mem_filter.mp hx).2.trans hk⟩) low
  by_contra miss
  obtain ⟨n,hn,even,ring⟩ := big_even G (by omega) b miss
  have : NeZero n := ⟨by omega⟩
  exact miss (force G hn even ring odd nc)

end Erdos556.OddLong
end
