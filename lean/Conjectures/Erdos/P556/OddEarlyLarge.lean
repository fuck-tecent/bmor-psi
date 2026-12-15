import Conjectures.Erdos.P556.GraphBridge
import Conjectures.Erdos.P556.OddElevenOre
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- NineEarGeometry
section
namespace Erdos556.Nine.Ear

open Core Repair

variable {c : Coloring 33} {g : Color} {B H L : Mask 33}
variable {n i j t : Nat} {v : Nat → Vertex 33} {x a : Vertex 33}

structure Wrong (c : Coloring 33) (g : Color) (B H L : Mask 33)
    (n : Nat) (v : Nat → Vertex 33) : Prop where
  pos : 0 < n
  start : B (v 0) = true
  stop : B (v n) = true
  parity : L (v 0) = L (v n) ↔ n % 2 = 1
  inside : ∀ i, 0 < i → i < n → B (v i) = false ∧ H (v i) = true
  inj : ∀ i j, i ≤ n → j ≤ n → v i = v j → i = j
  edge : ∀ i, i < n → c.color (v i) (v (i+1)) = g

structure Shortest (c : Coloring 33) (g : Color) (B H L : Mask 33)
    (n : Nat) (v : Nat → Vertex 33) : Prop extends Wrong c g B H L n v where
  minimal : ∀ q, q < n → ∀ w, ¬ Wrong c g B H L q w

namespace Shortest

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem detour (h : Shortest c g B H L n v) {q : Nat}
    (short : q < n) (par : q % 2 = n % 2) (p : Nat → Nat)
    (start : p 0 = 0) (stop : p q = n)
    (range : ∀ i, i ≤ q → p i ≤ n)
    (inj : ∀ i j, i ≤ q → j ≤ q → p i = p j → i = j)
    (edge : ∀ i, i < q → c.color (v (p i)) (v (p (i+1))) = g) :
    False := by
  have pos : 0 < q := by
    by_contra! a
    have p0 : q = 0 := by omega
    rw [p0,start] at stop
    omega
  apply h.minimal q short (fun i => v (p i))
  refine ⟨pos,by rw [start]; exact h.start,by rw [stop]; exact h.stop,
    by rw [start,stop,par]; exact h.parity,?_,?_,edge⟩
  · intro i lo hi
    have r := range i hi.le
    have a : p i ≠ 0 := fun e => (Nat.ne_of_gt lo) (inj i 0 hi.le (by omega) (e.trans start.symm))
    have b : p i ≠ n := fun e => (Nat.ne_of_lt hi) (inj i q hi.le le_rfl (e.trans stop.symm))
    exact h.inside _ (by omega) (by omega)
  · intro i j hi hj e
    exact inj i j hi hj (h.inj _ _ (range i hi) (range j hj) e)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem noOddChord (h : Shortest c g B H L n v)
    (gap : i+2 ≤ j) (bound : j ≤ n) (odd : (j-i) % 2 = 1) :
    c.color (v i) (v j) ≠ g := by
  intro chord
  let p := fun a : Nat => if a ≤ i then a else j+(a-i-1)
  refine h.detour (q := n-j+i+1) (by omega) (by omega) p ?_ ?_ ?_ ?_ ?_
  · simp [p]
  · unfold p; split <;> omega
  · intro a ha; unfold p; split <;> omega
  · intro a b ha hb e; unfold p at e; split_ifs at e <;> omega
  · intro a ha
    by_cases m : a = i
    · subst a; simpa [p] using chord
    have step : p (a+1) = p a + 1 := by unfold p; split_ifs <;> omega
    rw [step]
    apply h.edge
    unfold p; split <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem noDouble (h : Shortest c g B H L n v)
    (gap : i+2 ≤ j) (span : 2 ≤ t) (bound : j+t ≤ n)
    (a : c.color (v i) (v (i+t)) = g) (b : c.color (v j) (v (j+t)) = g) :
    False := by
  by_cases side : i+t ≤ j
  · let p := fun z : Nat => if z ≤ i then z else
      if z ≤ j-t+1 then z+t-1 else z+2*t-2
    refine h.detour (q := n-2*t+2) (by omega) (by omega) p ?_ ?_ ?_ ?_ ?_
    · simp [p]
    · unfold p; split_ifs <;> omega
    · intro z hz; unfold p; split_ifs <;> omega
    · intro u w hu hw e; unfold p at e; split_ifs at e <;> omega
    · intro z hz
      by_cases l : z = i
      · rw [show p z = i by unfold p; split_ifs <;> omega,
          show p (z+1) = i+t by unfold p; split_ifs <;> omega]
        exact a
      by_cases r : z = j-t+1
      · rw [show p z = j by unfold p; split_ifs <;> omega,
          show p (z+1) = j+t by unfold p; split_ifs <;> omega]
        exact b
      rw [show p (z+1) = p z+1 by unfold p; split_ifs <;> omega]
      apply h.edge
      unfold p; split_ifs <;> omega
  · let u := i+1+(i+t-j)
    let p := fun z : Nat => if z ≤ i then z else
      if z ≤ u then i+t-(z-i-1) else z+2*(j-i)-2
    have l : i+1 ≤ u := by unfold u; omega
    have r : u+1 + 2*(j-i) = j+t+2 := by unfold u; omega
    refine h.detour (q := n-2*(j-i)+2) (by omega) (by omega) p ?_ ?_ ?_ ?_ ?_
    · simp [p]
    · unfold p; split_ifs <;> omega
    · intro z hz; unfold p; split_ifs <;> omega
    · intro x y hx hy e; unfold p at e; split_ifs at e <;> omega
    · intro z hz
      by_cases f : z = i
      · rw [show p z = i by unfold p; split_ifs <;> omega,
          show p (z+1) = i+t by unfold p; split_ifs <;> omega]
        exact a
      by_cases e : z = u
      · rw [show p z = j by unfold p; split_ifs <;> omega,
          show p (z+1) = j+t by unfold p; split_ifs <;> omega]
        exact b
      by_cases mid : i < z ∧ z < u
      · rw [c.symmetric,show p z = p (z+1)+1 by unfold p; split_ifs <;> omega]
        apply h.edge
        unfold p; split_ifs <;> omega
      rw [show p (z+1) = p z+1 by unfold p; split_ifs <;> omega]
      apply h.edge
      unfold p; split_ifs <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem noShortcut (h : Shortest c g B H L n v)
    (ox : B x = false) (hx : H x = true) (ext : ∀ s, s ≤ n → v s ≠ x)
    (gap : i+4 ≤ j) (bound : j ≤ n) (even : (j-i) % 2 = 0)
    (a : c.color x (v i) = g) (b : c.color x (v j) = g) : False := by
  let q := n-j+i+2
  let p := fun u : Nat => if u ≤ i then u else j+(u-i-2)
  let w := fun u : Nat => if u = i+1 then x else v (p u)
  have l : w 0 = v 0 := by simp [w,p]
  have r : w q = v n := by
    rw [show w q = v (p q) by unfold w; rw [if_neg (by unfold q; omega)]]
    congr 1
    unfold p q
    split <;> omega
  have range : ∀ u, u ≤ q → p u ≤ n := by
    intro u hu
    unfold q at hu
    unfold p
    split <;> omega
  unfold q at *
  apply h.minimal (n-j+i+2) (by omega) w
  refine ⟨by omega,by rw [l]; exact h.start,by rw [r]; exact h.stop,?_,?_,?_,?_⟩
  · rw [l,r,h.parity]; omega
  · intro u s e
    unfold w
    split
    · exact ⟨ox,hx⟩
    · apply h.inside <;> unfold p <;> split <;> omega
  · intro u z hu hz eq
    unfold w at eq
    split_ifs at eq
    · omega
    · exact False.elim (ext _ (range z hz) eq.symm)
    · exact False.elim (ext _ (range u hu) eq)
    · have t := h.inj _ _ (range u hu) (range z hz) eq
      unfold p at t
      split_ifs at t <;> omega
  · intro u hu
    by_cases a1 : u = i
    · subst u
      simpa [w,p] using (c.symmetric (v i) x).trans a
    by_cases a2 : u = i+1
    · subst u
      simpa [w,p,show i+1+1-i-2=0 by omega,show ¬ i+1+1 ≤ i by omega] using b
    simp only [w,if_neg a2,if_neg (show u+1 ≠ i+1 by omega)]
    rw [show p (u+1) = p u + 1 by unfold p; split_ifs <;> omega]
    exact h.edge _ (by unfold p; split <;> omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem reverse (h : Shortest c g B H L n v) :
    Shortest c g B H L n (fun i => v (n-i)) := by
  refine ⟨⟨h.pos,by simpa using h.stop,by simpa using h.start,?_,?_,?_,?_⟩,h.minimal⟩
  · simp only [Nat.sub_zero,Nat.sub_self,eq_comm (a := L (v n)),h.parity]
  · intro i l r
    exact h.inside _ (by omega) (by omega)
  · intro i j hi hj eq
    have e := h.inj _ _ (by omega) (by omega) eq
    omega
  · intro i hi
    rw [c.symmetric,show n-i = n-(i+1)+1 by omega]
    exact h.edge _ (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem prefixParity (h : Shortest c g B H L n v)
    (ia : 0 < i) (short : i+t < n) (ma : B a = true) (ne : v 0 ≠ a)
    (link : (t = 1 ∧ c.color (v i) a = g) ∨
      (t = 2 ∧ B x = false ∧ H x = true ∧ (∀ j, j ≤ n → v j ≠ x) ∧
        c.color x (v i) = g ∧ c.color x a = g)) :
    (L (v 0) = L a ↔ (i+t) % 2 = 0) := by
  have small : t = 1 ∨ t = 2 := link.elim (fun l => .inl l.1) (fun r => .inr r.1)
  have fresh : ∀ j, j ≤ i → v j ≠ a := by
    intro j hj
    by_cases e : j = 0
    · exact e.symm ▸ ne
    · intro q
      have miss := (h.inside j (by omega) (by omega)).1
      rw [q,ma] at miss
      contradiction
  let w := fun j : Nat => if j ≤ i then v j else if j = i+t then a else x
  have s : w 0 = v 0 := by simp [w]
  have e : w (i+t) = a := by simp [w,show ¬ i+t ≤ i by omega]
  by_contra bad
  apply h.minimal (i+t) short w
  refine ⟨by omega,by rw [s]; exact h.start,by rw [e]; exact ma,?_,?_,?_,?_⟩
  · rw [s,e]
    by_cases b : L (v 0) = L a <;> simp [b] at bad ⊢ <;> omega
  · intro j l r
    unfold w
    split_ifs
    · exact h.inside j l (by omega)
    · omega
    · exact ⟨(link.resolve_left (by rintro ⟨q,_⟩; omega)).2.1,
        (link.resolve_left (by rintro ⟨q,_⟩; omega)).2.2.1⟩
  · intro j k hj hk eq
    have nx : t = 2 → ∀ z, z ≤ n → v z ≠ x :=
      fun u => (link.resolve_left (by rintro ⟨q,_⟩; omega)).2.2.2.1
    have ax : t = 2 → a ≠ x := by
      intro u eq
      have miss := (link.resolve_left (by rintro ⟨q,_⟩; omega)).2.1
      rw [←eq,ma] at miss
      contradiction
    unfold w at eq
    split_ifs at eq
    · exact h.inj _ _ (by omega) (by omega) eq
    · exact False.elim (fresh _ (by omega) eq)
    · exact False.elim (nx (by omega) _ (by omega) eq)
    · exact False.elim (fresh _ (by omega) eq.symm)
    · omega
    · exact False.elim (ax (by omega) eq)
    · exact False.elim (nx (by omega) _ (by omega) eq.symm)
    · exact False.elim (ax (by omega) eq.symm)
    · omega
  · intro j hj
    by_cases l : j < i
    · simp only [w,if_pos l.le,if_pos (show j+1 ≤ i by omega)]
      exact h.edge _ (by omega)
    rcases link with ⟨rfl,d⟩|⟨rfl,_,_,_,d,f⟩
    · have q : j = i := by omega
      subst j
      simpa [w] using d
    · by_cases q : j = i
      · subst j; simpa [w] using (c.symmetric _ _).trans d
      · have r : j = i+1 := by omega
        subst j; simpa [w,show ¬i+1+1 ≤ i by omega] using f

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem twoPrefixes (h : Shortest c g B H L n v)
    (il : t < i) (ir : i+t < n) (ma : B a = true)
    (link : (t = 1 ∧ c.color (v i) a = g) ∨
      (t = 2 ∧ B x = false ∧ H x = true ∧ (∀ j, j ≤ n → v j ≠ x) ∧
        c.color x (v i) = g ∧ c.color x a = g)) : a = v 0 ∨ a = v n := by
  by_contra! ne
  have l := h.prefixParity (by omega) ir ma ne.1.symm link
  have link' : (t = 1 ∧ c.color (v (n-(n-i))) a = g) ∨
      (t = 2 ∧ B x = false ∧ H x = true ∧ (∀ j, j ≤ n → v (n-j) ≠ x) ∧
        c.color x (v (n-(n-i))) = g ∧ c.color x a = g) := by
    rw [show n-(n-i) = i by omega]
    rcases link with l|⟨q,e,f,ext,b,d⟩
    · exact .inl l
    · exact .inr ⟨q,e,f,fun j _ => ext _ (by omega),b,d⟩
  have r := h.reverse.prefixParity (by omega : 0 < n-i) (by omega : n-i+t < n) ma
    (by simpa using ne.2.symm) link'
  rw [Nat.sub_zero] at r
  have par := h.parity
  cases u : L (v 0) <;> cases z : L (v n) <;> cases b : L a <;>
    simp [u,z,b] at l r par <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem interior (h : Shortest c g B H L n v)
    (il : 1 < i) (ir : i+1 < n) (ma : B a = true)
    (link : c.color (v i) a = g) :
    (a = v 0 ∧ i % 2 = 0) ∨ (a = v n ∧ (n-i) % 2 = 0) := by
  rcases h.twoPrefixes (x := a) il ir ma (.inl ⟨rfl,link⟩) with t|t
  · subst a
    refine .inl ⟨rfl,?_⟩
    by_contra! e
    exact h.noOddChord (i := 0) (j := i) (by omega) (by omega) (by omega)
      ((c.symmetric _ _).trans link)
  · subst a
    refine .inr ⟨rfl,?_⟩
    by_contra! e
    exact h.noOddChord (i := i) (j := n) (by omega) (by omega) (by omega) link

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem commonEnd (h : Shortest c g B H L n v)
    (il : 1 < i) (ir : i+1 < n) (jl : 1 < j) (jr : j+1 < n)
    (a : c.color (v i) (v 0) = g) (b : c.color (v j) (v n) = g) : False := by
  have ne : v 0 ≠ v n := fun e => Nat.ne_of_lt h.pos (h.inj 0 n (by omega) le_rfl e)
  have ev := ((h.interior il ir h.start a).resolve_right (fun e => ne e.1)).2
  have ew := ((h.interior jl jr h.stop b).resolve_left (fun e => ne e.1.symm)).2
  let q := if i ≤ j then j-i+2 else i-j+2
  let p := fun s => if s = 0 then 0 else if s = q then n else
    if i ≤ j then i+s-1 else i-(s-1)
  have bounds : 2 ≤ q ∧ q < n ∧ q % 2 = n % 2 := by unfold q; split <;> omega
  have config : (i ≤ j ∧ q = j-i+2) ∨ (j < i ∧ q = i-j+2) := by unfold q; split <;> omega
  have range : ∀ s, 0 < s → s < q → 0 < p s ∧ p s < n := by
    intro s hl hr
    unfold p
    split_ifs <;> omega
  have fst : p 0 = 0 := by simp [p]
  have lst : p q = n := by simp [p,show q ≠ 0 by omega]
  refine h.detour bounds.2.1 bounds.2.2 p fst lst ?_ ?_ ?_
  · intro s hs
    by_cases a : s = 0
    · rw [a,fst]; omega
    by_cases e : s = q
    · rw [e,lst]
    exact (range s (by omega) (by omega)).2.le
  · intro s t hs ht eq
    have rs := range s
    have rt := range t
    unfold p at eq
    split_ifs at eq <;> omega
  · intro s hs
    by_cases e : s = 0
    · subst s
      have f : p 1 = i := by
        unfold p
        rw [if_neg (by decide : ¬ (1:Nat) = 0),if_neg (by omega : 1 ≠ q)]
        split <;> simp
      rw [fst,f]
      exact (c.symmetric _ _).trans a
    by_cases z : s+1 = q
    · have l : p s = j := by unfold p; split_ifs <;> omega
      rw [z,lst,l]
      exact b
    have r := range s (by omega) hs
    have t := range (s+1) (by omega) (by omega)
    by_cases m : i ≤ j
    · rw [show p (s+1) = p s + 1 by unfold p; split_ifs <;> omega]
      exact h.edge _ r.2
    · have dec : p s = p (s+1)+1 := by
        unfold p
        simp only [if_neg e,if_neg (Nat.ne_of_lt hs), if_neg (by omega : s+1 ≠ 0),if_neg z,if_neg m]
        have le : s ≤ i := by omega
        omega
      rw [c.symmetric,dec]
      exact h.edge _ t.2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem highFar {d : Vertex 33} (h : Shortest c g B H L n v)
    (ox : B x = false) (hx : H x = true) (ext : ∀ s, s ≤ n → v s ≠ x)
    (il : 2 < i) (ir : i+2 < n) (xi : c.color x (v i) = g)
    (ma : B a = true) (md : B d = true) (ne : a ≠ d)
    (xa : c.color x a = g) (xd : c.color x d = g)
    (same : L a = L d) : False := by
  have ea := h.twoPrefixes il ir ma (.inr ⟨rfl,ox,hx,ext,xi,xa⟩)
  have ed := h.twoPrefixes il ir md (.inr ⟨rfl,ox,hx,ext,xi,xd⟩)
  have ends : L (v 0) = L (v n) ∧ c.color x (v 0) = g ∧ c.color x (v n) = g := by
    rcases ea with rfl|rfl <;> rcases ed with rfl|rfl
    · contradiction
    · exact ⟨same,xa,xd⟩
    · exact ⟨same.symm,xd,xa⟩
    · contradiction
  have odd := h.parity.mp ends.1
  by_cases e : i % 2 = 0
  · exact h.noShortcut ox hx ext (i := 0) (j := i) (by omega) (by omega)
      (by omega) ends.2.1 xi
  · exact h.noShortcut ox hx ext (i := i) (j := n) (by omega) le_rfl
      (by omega) xi ends.2.2

end Shortest

end Erdos556.Nine.Ear
end

-- OddLinkage
section
namespace Erdos556.OddLinkage
open Finset SimpleGraph OddBlock
variable {V : Type} (G : SimpleGraph V)

structure Exit (S Y : Finset V) (x : V) (a : List V) : Prop where
  head : a.head? = some x
  nd : a.Nodup
  chain : a.IsChain G.Adj
  inside : ∀ u ∈ a, u ∈ S
  stop : ∀ u ∈ a.getLast?, u ∈ Y
  interior : ∀ u ∈ a, u ∈ Y → a.getLast? = some u

def Linked (S Y : Finset V) (x y : V) :=
  ∃ a b : List V, Exit G S Y x a ∧ Exit G S Y y b ∧ a.Disjoint b

def Good (S Y : Finset V) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Linked G S Y x y

variable {S T U Y : Finset V} {x y u v : V} {a b L : List V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem root (hx : x ∈ Y) : Exit G Y Y x [x] := by
  constructor <;> simp [hx]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem symm {G : SimpleGraph V} (e : Linked G S Y x y) : Linked G S Y y x := by
  obtain ⟨a,b,ha,hb,ds⟩ := e
  exact ⟨b,a,hb,ha,ds.symm⟩

variable [DecidableEq V]

structure Arm (T U : Finset V) (x u : V) (a : List V) : Prop where
  head : (a ++ [u]).head? = some x
  nd : a.Nodup
  chain : (a ++ [u]).IsChain G.Adj
  outside : ∀ r ∈ a, r ∈ U \ T

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem trivialArm (u : V) : Arm G T U u u [] := by constructor <;> simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem arm_away (p : Arm G T U x u a) (e : Exit G T Y y b) : a.Disjoint b :=
  List.disjoint_left.mpr fun _ hr hb => (mem_sdiff.mp (p.outside _ hr)).2 (e.inside _ hb)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem join (tu : T ⊆ U) (yt : Y ⊆ T) (p : Arm G T U x u a)
    (e : Exit G T Y u b) : Exit G U Y x (a ++ b) := by
  have ne : b ≠ [] := by intro h;have := e.head;simp [h] at this
  have last : (a ++ b).getLast? = b.getLast? := by
    rw [List.getLast?_append,List.getLast?_eq_getLast_of_ne_nil ne];rfl
  refine ⟨?_,List.nodup_append.mpr ⟨p.nd,e.nd,
    List.disjoint_iff_ne.mp (arm_away G p e)⟩,?_,?_,?_,?_⟩
  · rw [List.head?_append,e.head]
    simpa only [List.head?_append,List.head?_cons] using p.head
  · obtain ⟨pc,_,edge⟩ := List.isChain_append.mp p.chain
    apply pc.append e.chain
    rw [e.head]
    exact edge
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact (mem_sdiff.mp (p.outside _ h)).1
    · exact tu (e.inside _ h)
  · rw [last];exact e.stop
  · intro w hw hwy
    rw [last]
    exact e.interior w ((List.mem_append.mp hw).resolve_left
      (fun h => (mem_sdiff.mp (p.outside _ h)).2 (yt hwy))) hwy

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pairArms (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v)
    (p : Arm G T U x u a) (q : Arm G T U y v b) (ds : a.Disjoint b) :
    Linked G U Y x y := by
  obtain ⟨r,s,hr,hs,sep⟩ := good u hu v hv ne
  exact ⟨_,_,join G tu yt p hr,join G tu yt q hs,List.disjoint_append_left.mpr
    ⟨List.disjoint_append_right.mpr ⟨ds,arm_away G p hs⟩,
      List.disjoint_append_right.mpr ⟨(arm_away G q hr).symm,sep⟩⟩⟩

structure Ear (T U : Finset V) (u v : V) (L : List V) : Prop where
  nd : L.Nodup
  chain : (u :: (L ++ [v])).IsChain G.Adj
  outside : ∀ r ∈ L, r ∈ U \ T

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem left (h : Ear G T U u v (a ++ x :: b)) : Arm G T U x u (x :: a.reverse) := by
  have e : ((a ++ [x]) ++ b).Nodup := by simpa using h.nd
  have c : ((u :: (a ++ [x])) ++ (b ++ [v])).IsChain G.Adj := by
    simpa using h.chain
  have rev := c.left_of_append
  have r : (u :: (a ++ [x])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (rev.imp (fun _ _ e => e.symm))
  refine ⟨rfl,?_,?_,?_⟩
  · simpa using (List.nodup_reverse.mpr e.of_append_left)
  · simpa using r
  · intro w hw
    apply h.outside
    simp at hw ⊢;tauto

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem right (h : Ear G T U u v (a ++ x :: b)) : Arm G T U x v (x :: b) := by
  have c : ((u :: a) ++ ((x :: b) ++ [v])).IsChain G.Adj := by simpa using h.chain
  exact ⟨rfl,h.nd.of_append_right,c.right_of_append,
    fun w hw => h.outside _ (List.mem_append_right a hw)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ordered (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v) {m : List V}
    (h : Ear G T U u v (a ++ x :: (m ++ y :: b))) :
    Linked G U Y x y := by
  have e : Ear G T U u v ((a ++ x :: m) ++ y :: b) := by simpa using h
  have ds : (a ++ [x]).Disjoint (m ++ y :: b) := by
    apply List.disjoint_iff_ne.mpr
    exact (List.nodup_append.mp
      (show ((a ++ [x]) ++ (m ++ y :: b)).Nodup by simpa using h.nd)).2.2
  refine pairArms G good tu yt hu hv ne (left G h) (right G e) ?_
  have d := List.disjoint_reverse_left.mpr ((List.disjoint_append_right.mp ds).2)
  simpa using d

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem extend (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v)
    (h : Ear G T U u v L) (cover : ∀ r ∈ U, r ∈ T ∨ r ∈ L) :
    Good G U Y := by
  have one (x y : V) (hx : x ∈ L) (hy : y ∈ T) : Linked G U Y x y := by
    obtain ⟨a,b,e⟩ := List.mem_iff_append.mp hx
    have q := e ▸ h
    by_cases eq : u = y
    · exact pairArms G good tu yt hv hy (by grind) (right G q) (trivialArm G y) (by simp)
    exact pairArms G good tu yt hu hy eq (left G q) (trivialArm G y) (by simp)
  intro x hx y hy xy
  rcases cover x hx with xt|xl <;> rcases cover y hy with yt'|yl
  · exact pairArms G good tu yt xt yt' xy (trivialArm G x) (trivialArm G y) (by simp)
  · exact symm (one _ _ yl xt)
  · exact one _ _ xl yt'
  · obtain ⟨a,b,e⟩ := List.mem_iff_append.mp xl
    rw [e] at yl h
    rcases List.mem_append.mp yl with ya|yb
    · obtain ⟨p,m,rfl⟩ := List.mem_iff_append.mp ya
      exact symm (ordered G good tu yt hu hv ne (a:=p) (m:=m) (b:=b) (by simpa using h))
    · obtain ⟨m,r,rfl⟩ := List.mem_iff_append.mp ((List.mem_cons.mp yb).resolve_left xy.symm)
      exact ordered G good tu yt hu hv ne h

def Reach (T S : Finset V) (u x : V) :=
  ∃ a : List V, Arm G T S x u a ∧ a ≠ []

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cross (nc : NoCut G S) (ts : T ⊆ S) (big : 2 ≤ #T) (proper : T ≠ S) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ L : List V, L ≠ [] ∧ Ear G T S u v L := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #T by omega)
  have small := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ts,proper⟩)
  have e : T.erase w ∪ (S \ T) = S.erase w := by
    ext x
    simp only [mem_union,mem_erase,mem_sdiff]
    grind
  have dn : (S \ T).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset ts]; omega)
  have sep : Disjoint (T.erase w) (S \ T) := disjoint_sdiff.mono_left (erase_subset ..)
  obtain ⟨u,ut,x,xs,ux⟩ := nc w (ts hw) _ _ (card_pos.mp (by rw [card_erase_of_mem hw];omega)) dn sep e
  have um := (mem_erase.mp ut).2
  let R := (S \ T).filter (Reach G T S u)
  have xr : x ∈ R := mem_filter.mpr ⟨xs,[x],⟨rfl,by simp,by simp [ux.symm],
    by simpa using xs⟩,by simp⟩
  have rs : R ⊆ S.erase u := by
    intro a ha
    have p := mem_sdiff.mp (mem_filter.mp ha).1
    exact mem_erase.mpr ⟨fun e => p.2 (e.symm ▸ um),p.1⟩
  obtain ⟨z,zt,zu⟩ := exists_mem_ne big u
  have zf : z ∈ S.erase u \ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨zu,ts zt⟩,
    fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 zt⟩
  obtain ⟨a,ar,b,br,ab⟩ := nc u (ts um) _ _ ⟨x,xr⟩ ⟨z,zf⟩ disjoint_sdiff
    (union_sdiff_of_subset rs)
  obtain ⟨L,p,nl⟩ := (mem_filter.mp ar).2
  obtain ⟨be,bn⟩ := mem_sdiff.mp br
  obtain ⟨bu,bs⟩ := mem_erase.mp be
  obtain ⟨r,t,rfl⟩ := List.exists_cons_of_ne_nil nl
  have ra : r = a := Option.some.inj p.head
  subst r
  have bt : b ∈ T := by
    by_contra hn
    have b0 : b ∈ S \ T := mem_sdiff.mpr ⟨bs,hn⟩
    have out (w) (hw : w ∈ a :: t) : w ∈ R := by
      obtain ⟨s,d,e⟩ := List.mem_iff_append.mp hw
      refine mem_filter.mpr ⟨p.outside _ hw,w :: d,⟨rfl,?_,?_,?_⟩,by simp⟩
      · exact (show (s ++ w :: d).Nodup from e ▸ p.nd).of_append_right
      · have q := p.chain
        rw [e,List.append_assoc] at q
        exact q.right_of_append
      · intro v hv;apply p.outside;rw [e];exact List.mem_append_right s hv
    exact bn (mem_filter.mpr ⟨b0,b :: a :: t,
      ⟨rfl,List.nodup_cons.mpr ⟨fun h => bn (out _ h),p.nd⟩,
        List.IsChain.cons_cons ab.symm p.chain,by
          intro z hz; rcases List.mem_cons.mp hz with rfl|h
          · exact b0
          · exact p.outside _ h⟩,by simp⟩)
  refine ⟨u,um,b,bt,bu.symm,(a :: t).reverse,by simp,
    ⟨List.nodup_reverse.mpr p.nd,?_,fun w hw => p.outside _ (List.mem_reverse.mp hw)⟩⟩
  have h : (b :: ((a :: t) ++ [u])).IsChain G.Adj :=
    List.IsChain.cons_cons ab.symm p.chain
  have r : (b :: ((a :: t) ++ [u])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)
  simpa using r

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem two (nc : NoCut G S) (sub : Y ⊆ S) (size : 2 ≤ #Y) (x y : V)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : Linked G S Y x y := by
  classical
  let P := fun T => Y ⊆ T ∧ Good G T Y
  have py : P Y := ⟨Subset.refl _,fun u hu v hv uv =>
    ⟨[u],[v],root G hu,root G hv,by simp [uv.symm]⟩⟩
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,good⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    exact good _ hx _ hy ne
  obtain ⟨u,ut,v,vt,uv,L,np,h⟩ := cross G nc t (size.trans (card_le_card yt)) e
  let U := T ∪ L.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (h.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear : Ear G T U u v L := ⟨h.nd,h.chain,fun w hw =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hw),
      (mem_sdiff.mp (h.outside _ hw)).2⟩⟩
  have gu := extend G good tu yt ut vt uv ear (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have eq := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,gu⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have al : a ∈ L := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr al)
  exact False.elim ((mem_sdiff.mp (h.outside _ al)).2 (eq.symm ▸ au))

end Erdos556.OddLinkage
end

-- OddBipParity
section
namespace Erdos556.OddSmall.Low

variable {V : Type}

def Bip (G : SimpleGraph V) (S : Finset V) (s : V → Bool) : Prop :=
  ∀ x, x ∈ S → ∀ y, y ∈ S → G.Adj x y → s x ≠ s y

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem oddColours {n : Nat} (hn : 3 ≤ n) (ho : n % 2 = 1) (b : Fin n → Bool)
    (h : ∀ i, b i ≠ b (next i)) : False := by
  have twice : ∀ a c d : Bool, a ≠ c → c ≠ d → d = a := by
    intro a c d
    cases a <;> cases c <;> cases d <;> simp
  let first : Fin n := ⟨0, by omega⟩
  have evenPos (k : Nat) (hk : 2 * k < n) : b ⟨2 * k, hk⟩ = b first := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hprev : 2 * k < n := by omega
      let i : Fin n := ⟨2 * k, hprev⟩
      have h₁ : (next i).val = 2 * k + 1 :=
        next_val_of_lt (i := i) (by dsimp [i]; omega)
      have h₂ : next (next i) = ⟨2 * (k + 1), hk⟩ := by
        apply Fin.ext
        have hstep : (next i).val + 1 < n := by omega
        rw [next_val_of_lt hstep]
        change (next i).val + 1 = 2 * (k + 1)
        omega
      rw [← h₂]
      exact (twice _ _ _ (h i) (h (next i))).trans (ih hprev)
  let last : Fin n := ⟨2 * (n / 2), by omega⟩
  have wrap : next last = first := by
    apply Fin.ext
    exact next_val_of_last (by dsimp [last]; omega)
  apply h last
  rw [wrap]
  exact evenPos (n / 2) last.isLt

variable {G : SimpleGraph V} {S : Finset V} {s : V → Bool}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem noOdd (hs : Bip G S s) {T : Finset V} (ht : T ⊆ S) : ¬ OddBlock.OddIn G T := by
  rintro ⟨n, hn, ho, f, _, hmem, hadj⟩
  exact oddColours hn ho (fun i => s (f i))
    (fun i => hs _ (ht (hmem i)) _ (ht (hmem (next i))) (hadj i))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Bip.noOdd (hs : Bip G S s) : ¬ OddBlock.OddIn G S :=
  Erdos556.OddSmall.Low.noOdd hs (fun ⦃_⦄ hx => hx)

end Erdos556.OddSmall.Low
end

-- OddEarlyLarge
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddBlock

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {k : ℕ}

def SmallCap (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) (S : Finset V) :=
  ∀ T ⊆ S, #T ≤ 8*k-7 → ¬OddIn G T → edges G T ≤ k*#T

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem SmallCap.mono (cap : SmallCap G k S) (sub : T ⊆ S) : SmallCap G k T :=
  fun U h => cap U (h.trans sub)

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem keeps (h : ¬OddIn G S) (sub : T ⊆ S) : ¬OddIn G T := by
  rintro ⟨n,hn,odd,f,fi,fm,fe⟩
  exact h ⟨n,hn,odd,f,fi,fun i => sub (fm i),fe⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bestShort (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V] (k : ℕ) :
    ∃ B, ¬OddIn G B ∧ strict G k B ∧ (B = ∅ ∨ 4*k < #B) ∧ #B ≤ 8*k-7 ∧
      ∀ R : Finset V, #R ≤ 8*k-7 → ¬OddIn G R →
        edges G R + k * #B ≤ edges G B + k * #R := by
  classical
  let F := univ.filter fun T : Finset V => #T ≤ 8*k-7 ∧ ¬OddIn G T
  let f := fun T => (edges G T : ℤ) - ↑(k * #T)
  have nil : (∅ : Finset V) ∈ F :=
    mem_filter.mpr ⟨mem_univ _,by simp,fun h => by have := odd_size G h; simp at this⟩
  obtain ⟨A,ha,max⟩ := exists_max_image F f ⟨_,nil⟩
  obtain ⟨B,bs,st,ge⟩ := optimize G A k
  have free := keeps (mem_filter.mp ha).2.2 bs
  have small := (card_le_card bs).trans (mem_filter.mp ha).2.1
  have best (R : Finset V) (sz : #R ≤ 8*k-7) (h : ¬OddIn G R) :
      edges G R + k * #B ≤ edges G B + k * #R := by
    have q := max R (mem_filter.mpr ⟨mem_univ _,sz,h⟩)
    unfold f at q;omega
  refine ⟨B,free,st,?_,small,best⟩
  by_cases z : B = ∅
  · exact Or.inl z
  right
  have p := st ∅ (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr z))
  rw [card_empty,Nat.mul_zero] at p
  have t := mantel G free
  by_contra! low
  have u := Nat.mul_le_mul_right (#B) low
  rw [Nat.mul_assoc] at u
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem eraseAverage (pos : 0 < #S) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ z ∈ S, (#S-2)*edges G S ≤ #S*edges G (S.erase z) := by
  obtain ⟨z,hz,low⟩ := exists_min_image S (d G S) (card_pos.mp pos)
  have lim : ∑ _ ∈ S, d G S z ≤ ∑ x ∈ S, d G S x := sum_le_sum low
  rw [sum_const,smul_eq_mul,hand] at lim
  have e := split_edges G (singleton_subset_iff.mpr hz)
  have one : edges G {z}=0 := by simpa [pairs] using bound_edges G {z}
  rw [sdiff_singleton_eq_erase,one,sum_singleton,OddPaths.own_drop,Nat.add_zero] at e
  have c := congrArg (fun n => #S*n) e
  rw [Nat.mul_add] at c
  refine ⟨z,hz,?_⟩
  rw [Nat.sub_mul]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem ratio (lo : 5 ≤ k) (size : 8*k-7 ≤ #S)
    (cap : SmallCap G k S) (b : ¬OddIn G S) :
    edges G S * (8*k-8) ≤ k*#S*(#S-1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : #S ≤ 8*k-7
    · rw [show 8*k-8 = #S-1 by omega]
      exact Nat.mul_le_mul_right _ (cap _ Subset.rfl small b)
    obtain ⟨z,hz,best⟩ := eraseAverage (S:=S) (by omega) G
    have s := erase_subset z S
    have r := ih _ (erase_ssubset hz) (by rw [card_erase_of_mem hz];omega)
      (cap.mono s) (keeps b s)
    rw [card_erase_of_mem hz,Nat.sub_sub] at r
    have a := Nat.mul_le_mul_right (8*k-8) best
    rw [Nat.mul_assoc,Nat.mul_assoc] at a
    have h := a.trans (Nat.mul_le_mul_left #S r)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < #S-2 by omega)
    refine h.trans_eq ?_
    ac_rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem average (lo : 5 ≤ k) (_hi : k ≤ 7) (_size : #S ≤ 8*k+1)
    (big : 8*k-7 < #S) (cap : SmallCap G k S) (b : ¬OddIn G S) :
    edges G S ≤ k*#S*(#S-1)/(8*k-8) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (ratio lo big.le cap b)

end Erdos556.OddEarly
end
