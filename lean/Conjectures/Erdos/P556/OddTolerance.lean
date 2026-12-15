import Conjectures.Erdos.P556.OddBip
import Conjectures.Erdos.P556.OddLong
import Mathlib.Algebra.Order.BigOperators.Group.Finset
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- NinePaths
section
namespace Erdos556.Nine.Detour

def charge (a : Nat) : List Nat → Nat
  | [] => 0
  | [b] => a+b-1
  | b::_::r => a+b-1 + charge a r

def price : List Nat → Nat
  | [] => 0
  | a::r => a-1 + charge a r

def requirement (H u : Nat) : List Nat → Nat
  | [] => 1
  | a::_ => if a = 0 then H else u

def admissible (H : Nat) (s : List Nat) : Prop :=
  (∀ a ∈ s, a ≤ H) ∧ s.IsChain (fun a b => 2 ≤ a+b)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sumLength (s : List Nat) (chain : s.IsChain (fun a b => 2 ≤ a+b)) :
    s.length ≤ s.sum + 1 := by
  induction s using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b t ih =>
    have pair := (List.isChain_cons_cons.mp chain).1
    have small := ih (List.IsChain.tail (List.isChain_cons_cons.mp chain).2)
    simp only [List.length_cons,List.sum_cons]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem shortCost {H u v : Nat} (uh : u ≤ H) (vh : v ≤ H)
    (us : 2 ≤ u) (vs : 2 ≤ v) (hs : H ≤ 3)
    (s : List Nat) (valid : admissible H s)
    (pack : 2*s.sum+1 ≤ u+v+s.length)
    (trim : s.head? = some 0 → s.getLast? = some 0 → 2 ≤ s.length →
      2*s.sum+3 ≤ 2*H+s.length)
    (pair : ∀ a b, s = [a,b] → u ≠ v → a = 0 ∨ b = 0 ∨ a+b ≤ 2)
    (front : requirement H u s ≤ price s)
    (back : requirement H v s.reverse ≤ price s.reverse) : False := by
  have len : s.length ≤ 7 := by have := sumLength s valid.2; omega
  obtain _|⟨a,_|⟨b,_|⟨d,_|⟨e,_|⟨f,_|⟨i,_|⟨j,_|⟨k,t⟩⟩⟩⟩⟩⟩⟩⟩ := s
  · simp [requirement,price] at front
  · simp [admissible,requirement,price,charge] at valid front back pack
    split at front <;> omega
  · specialize pair a b rfl
    simp [admissible,requirement,price,charge] at valid front back pack
    split at front <;> split at back <;> omega
  all_goals
    simp [admissible,requirement,price,charge] at valid front back pack len trim
    first | omega | split at front <;> split at back <;> try omega

variable {V : Type} [DecidableEq V] {U S : Finset V} {w : V → V → Nat}
  {a u : V → Nat} {H : Nat} {side : V → Bool} {x y : V} {P : List V}

structure Walk (S : Finset V) (w : V → V → Nat) (P : List V) : Prop where
  sub : ∀ x ∈ P, x ∈ S
  nd : P.Nodup
  chain : P.IsChain (fun x y => 0 < w x y)

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Walk.mono (p : Walk S w P) (inc : S ⊆ U) : Walk U w P :=
  ⟨fun x m => inc (p.sub x m),p.nd,p.chain⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Walk.bound (p : Walk S w P) : P.length ≤ S.card := by
  rw [←List.toFinset_card_of_nodup p.nd]
  exact Finset.card_le_card (fun _ m => p.sub _ (List.mem_toFinset.mp m))

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Walk.reverse (p : Walk S w P) (sym : ∀ x y, w x y = w y x) : Walk S w P.reverse :=
  ⟨fun x m => p.sub x (List.mem_reverse.mp m),by simpa using p.nd,
    List.isChain_reverse.mpr (p.chain.imp (fun x y t => by rw [sym]; exact t))⟩

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Walk.tail (p : Walk S w P) : Walk S w P.tail :=
  ⟨fun _ m => p.sub _ (List.mem_of_mem_tail m),p.nd.tail,p.chain.tail⟩

structure Packing (U : Finset V) (w : V → V → Nat) (a u : V → Nat)
    (H : Nat) (side : V → Bool) : Prop where
  small : H ≤ 3
  bounds : ∀ x ∈ U, 2 ≤ u x ∧ u x ≤ H ∧ a x ≤ H
  sym : ∀ x y, w x y = w y x
  cross : ∀ x y, 0 < w x y → side x ≠ side y
  value : ∀ x y, 0 < w x y → w x y = a x + a y - 1
  step : ∀ x ∈ U, ∀ y ∈ U, 0 < w x y → u x ≠ u y →
    a x = 0 ∨ a y = 0 ∨ a x + a y ≤ 2
  pack : ∀ P, Walk U w P → ∀ x y, P.head? = some x → P.getLast? = some y →
    2*(P.map a).sum + 1 ≤ u x + u y + P.length

def cap (H : Nat) (u a : V → Nat) (x : V) : Nat :=
  if a x = 0 then H else u x

namespace Packing

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem costTail (h : Packing U w a u H side) (x : V) (Q : List V)
    (chain : Q.IsChain (fun i j => 0 < w i j))
    (flip : ∀ y ∈ Q.head?, side x ≠ side y) :
    (Q.map (w x)).sum ≤ charge (a x) (Q.map a) := by
  have each : ∀ y, w x y ≤ a x + a y - 1 := by
    intro y
    by_cases pos : 0 < w x y
    · exact (h.value _ _ pos).le
    · omega
  induction Q using List.twoStepInduction with
  | nil => simp [charge]
  | singleton y => simpa [charge] using each y
  | cons_cons y z Q ih =>
    have xy := flip y rfl
    have yz := h.cross _ _ (List.isChain_cons_cons.mp chain).1
    have xz : side x = side z := by
      revert xy yz
      cases side x <;> cases side y <;> cases side z <;> simp
    have zero : w x z = 0 := Nat.eq_zero_of_not_pos (fun t => h.cross _ _ t xz)
    have t := (List.isChain_cons_cons.mp chain).2
    have tailCost := ih (List.isChain_cons.mp t).2 (fun j hj =>
      xz ▸ h.cross z j ((List.isChain_cons.mp t).1 j hj))
    simp only [List.map_cons,List.sum_cons,charge,zero,Nat.zero_add]
    exact Nat.add_le_add (each y) tailCost

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cost (h : Packing U w a u H side) (p : Walk S w P)
    (maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length)
    (hd : P.head? = some x) :
    a x - 1 + ∑ y ∈ S, w x y ≤ price (P.map a) := by
  obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp hd
  have eq : ∑ y ∈ S, w x y = ((x :: Q).map (w x)).sum := by
    rw [←List.sum_toFinset _ p.nd]
    symm
    apply Finset.sum_subset (fun _ m => p.sub _ (List.mem_toFinset.mp m))
    intro y hy out
    by_contra! bad
    have path : Walk S w (y::x::Q) := by
      refine ⟨?_,List.nodup_cons.mpr ⟨fun m => out (List.mem_toFinset.mpr m),p.nd⟩,
        List.isChain_cons_cons.mpr ⟨by rw [h.sym]; omega,p.chain⟩⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|t
      · exact hy
      · exact p.sub _ t
    have := maximal _ path
    simp at this
  have zero : w x x = 0 := Nat.eq_zero_of_not_pos (fun t => h.cross _ _ t rfl)
  have t := List.isChain_cons.mp p.chain
  rw [eq,List.map_cons,List.sum_cons,zero,Nat.zero_add,List.map_cons,price]
  exact Nat.add_le_add_left (h.costTail _ _ t.2 (fun y m => h.cross _ _ (t.1 y m))) _

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem coarse (h : Packing U w a u H side) (low : 2 ≤ H) (p : Walk U w P) :
    2*(P.map a).sum + 1 ≤ 2*H + P.length := by
  by_cases e : P = []
  · subst P
    simp
    exact Nat.zero_lt_of_lt (by omega : 1 < 2*H)
  have l := List.head?_eq_some_head e
  have r := List.getLast?_eq_some_getLast e
  have t := h.pack _ p _ _ l r
  have f := h.bounds _ (p.sub _ (List.head_mem e))
  have b := h.bounds _ (p.sub _ (List.getLast_mem e))
  omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem trimmed (h : Packing U w a u H side) (p : Walk U w P)
    (hd : (P.map a).head? = some 0) (tl : (P.map a).getLast? = some 0)
    (big : 2 ≤ (P.map a).length) :
    2*(P.map a).sum + 3 ≤ 2*H + (P.map a).length := by
  cases P with
  | nil => simp at big
  | cons x Q =>
    have ne : Q ≠ [] := by rintro rfl; simp at big
    obtain ⟨R,e⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
    generalize Q.getLast ne = y at e
    subst Q
    have mid : Walk U w R := by
      have t := ((p.tail.reverse h.sym).tail.reverse h.sym)
      simpa using t
    have pos := h.bounds _ (p.sub x (by simp))
    have b : 2*(R.map a).sum + 1 ≤ 2*H + R.length := h.coarse (by omega) mid
    simp at hd
    have last : a y = 0 := by
      rw [←List.head?_reverse] at tl
      simpa using tl
    simp [hd,last]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem light (h : Packing U w a u H side) (sub : S ⊆ U) (ne : S.Nonempty) :
    ∃ x ∈ S, a x - 1 + ∑ y ∈ S, w x y < cap H u a x := by
  classical
  by_contra! heavy
  let F := fun n => ∃ P, Walk S w P ∧ P.length = n
  obtain ⟨z,m⟩ := ne
  have one : F 1 := ⟨[z],⟨by simpa,by simp,by simp⟩,rfl⟩
  have bd := Finset.card_pos.mpr (show S.Nonempty from ⟨z,m⟩)
  obtain ⟨P,p,e⟩ := Nat.findGreatest_spec bd one
  have maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length := by
    intro Q t
    rw [e]
    exact Nat.le_findGreatest t.bound ⟨Q,t,rfl⟩
  have neP : P ≠ [] := by
    have b := Nat.le_findGreatest bd one
    rintro rfl
    simp at e
    omega
  let x := P.head neP
  let y := P.getLast neP
  have l : P.head? = some x := List.head?_eq_some_head neP
  have r : P.getLast? = some y := List.getLast?_eq_some_getLast neP
  have mx : x ∈ S := p.sub _ (List.head_mem neP)
  have my : y ∈ S := p.sub _ (List.getLast_mem neP)
  have f := (heavy _ mx).trans (h.cost p maximal l)
  have b := (heavy _ my).trans (h.cost (p.reverse h.sym) (by simpa)
    (by simpa using r))
  have dx := h.bounds _ (sub mx)
  have dy := h.bounds _ (sub my)
  have valid : admissible H (P.map a) := by
    constructor
    · intro i hi
      obtain ⟨j,t,rfl⟩ := List.mem_map.mp hi
      exact (h.bounds _ (sub (p.sub j t))).2.2
    · apply (List.isChain_map a).mpr
      apply p.chain.imp
      intro i j t
      have v := h.value i j t
      omega
  apply shortCost dx.2.1 dy.2.1 dx.1 dy.1 h.small _ valid
    (by rw [List.length_map]; exact h.pack _ (p.mono sub) _ _ l r)
    (h.trimmed (p.mono sub))
  · intro i j eq diff
    have len : P.length = 2 := by simpa using congrArg List.length eq
    have xx : P = [x,y] := by
      obtain ⟨Q,t⟩ := List.head?_eq_some_iff.mp l
      rw [t] at len r ⊢
      obtain _|⟨q,_|⟨z,Q⟩⟩ := Q <;> simp_all only [List.length_cons,List.length_nil]
      · omega
      · simpa using r
      · omega
    have wxy : 0 < w x y := by
      have c := p.chain
      rw [xx] at c
      exact (List.isChain_cons_cons.mp c).1
    rw [xx] at eq
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
    rw [←eq.1,←eq.2.1]
    exact h.step _ (sub mx) _ (sub my) wxy diff
  · have t : requirement H (u x) (P.map a) = cap H u a x := by
      obtain ⟨Q,e⟩ := List.head?_eq_some_iff.mp l
      rw [e,List.map_cons,requirement,cap]
    rw [t]
    exact f
  · have t : requirement H (u y) (P.reverse.map a) = cap H u a y := by
      obtain ⟨Q,e⟩ := List.head?_eq_some_iff.mp (show P.reverse.head? = some y by simpa using r)
      rw [e,List.map_cons,requirement,cap]
    rw [←List.map_reverse,t]
    exact b

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem weighted (h : Packing U w a u H side) (sub : S ⊆ U) :
    2*(∑ x ∈ S, (a x - 1)) + (∑ x ∈ S, ∑ y ∈ S, w x y) ≤
    2*(∑ x ∈ S, (cap H u a x - 1)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨x,m,c⟩ := h.light sub e
      let T := S.erase x
      have eq : insert x T = S := Finset.insert_erase m
      have out : x ∉ T := Finset.notMem_erase _ _
      have zero : w x x = 0 := Nat.eq_zero_of_not_pos (fun t => h.cross _ _ t rfl)
      have lower := ih T (Finset.erase_ssubset m) ((Finset.erase_subset _ _).trans sub)
      have cost : (∑ y ∈ S, w x y) = ∑ y ∈ T, w x y := by
        rw [←eq,Finset.sum_insert out,zero,Nat.zero_add]
      have inc : (∑ z ∈ S, ∑ y ∈ S, w z y) =
          2*(∑ y ∈ T, w x y) + (∑ z ∈ T, ∑ y ∈ T, w z y) := by
        rw [←eq,Finset.sum_insert out]
        simp only [Finset.sum_insert out,Finset.sum_add_distrib,zero,Nat.zero_add]
        have sym : (∑ y ∈ T, w y x) = ∑ y ∈ T, w x y :=
          Finset.sum_congr rfl (fun _ _ => h.sym _ _)
        rw [sym]
        omega
      rw [cost] at c
      rw [inc,←eq,Finset.sum_insert out,Finset.sum_insert out]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp e]
      simp

end Packing

end Erdos556.Nine.Detour
end

-- OddAggregate
section
namespace Erdos556.OddAggregate
open Finset SimpleGraph Six Levels OddGeneral
abbrev Word := Option Bool × Option Bool × Option Bool
abbrev Point := Bool × Bool × Bool
abbrev Slot := Color × Bool × Bool

def bit (x : Word) (i : Color) := if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2

def star (x : Word) (i : Color) : Prop := bit x i = none
instance (x : Word) (i : Color) : Decidable (star x i) :=
  inferInstanceAs (Decidable (bit x i = none))

def nstar (x : Word) :=
  (if star x 0 then 1 else 0) + (if star x 1 then 1 else 0) + (if star x 2 then 1 else 0 : ℕ)

def wt (x : Word) := match nstar x with
  | 0 => 8
  | 1 => 4
  | 2 => 2
  | _ => 1

def fits (w : Option Bool) (b : Bool) : Bool := w.isNone || w == some b
def val (x : Word) (p : Point) : ℕ :=
  if fits x.1 p.1 && fits x.2.1 p.2.1 && fits x.2.2 p.2.2 then wt x else 0

def meet (a b : Option Bool) : Bool := a.isNone || b.isNone || a == b
def overlaps (x y : Word) : Bool :=
  meet x.1 y.1 && meet x.2.1 y.2.1 && meet x.2.2 y.2.2

def cost (x y : Word) := if overlaps x y then min (wt x) (wt y) else 0

def loss (x y : Word) : ℕ :=
  if overlaps x y then
    if nstar x = 1 ∧ nstar y = 1 ∧ x ≠ y then 2
    else if nstar x = 2 ∧ (nstar y = 1 ∨ nstar y = 2) ∧
      ((!x.1.isNone && y.1.isNone) || (!x.2.1.isNone && y.2.1.isNone) ||
        (!x.2.2.isNone && y.2.2.isNone)) then 1
    else 0
  else 0

def label (e : Slot) : Word :=
  if e.1 = 0 then (none,some e.2.1,some e.2.2)
  else if e.1 = 1 then (some e.2.1,none,some e.2.2)
  else (some e.2.1,some e.2.2,none)

def eight (f : Point → ℕ) :=
  f (true,true,true)+f (true,true,false)+f (true,false,true)+f (true,false,false)+
  f (false,true,true)+f (false,true,false)+f (false,false,true)+f (false,false,false)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem eightSum (f : Point → ℕ) : ∑ p, f p = eight f := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,eight]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem mass : ∀ x : Word, eight (val x) = 8 ∧
    eight (fun p => val x p * val x p) = 8 * wt x ∧ wt x ≤ 8 ∧ nstar x ≤ 3 := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pay : ∀ x y : Word,
    eight (fun p => val x p * val y p) + 8*loss x y ≤ 8 * cost x y := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem strictNoOdd {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Finset V} {k : ℕ} (hk : 53 ≤ k) (size : #H ≤ 8*k+1)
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
  obtain ⟨f,fi,fm,fe⟩ := OddEar.force53 hk ht large cap h w nc seed
  exact avoid ⟨f,fi,fun i => sub (fm i),fe⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem allowed : ∀ x y : Word, ∀ j : Color, overlaps x y = true →
    star x j ∨ star y j ∨ bit x j = bit y j := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem transverse : ∀ x : Word, nstar x = 2 →
    ∃ i : Color, ∀ y : Word, star y i → nstar y ≠ 3 → 1 ≤ loss x y := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem smallLoss : ∀ x : Word, loss x x = 0 := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem slots : ∀ e : Slot, nstar (label e) = 1 ∧
    (∀ i, star (label e) i ↔ i = e.1) ∧
    (∀ f : Slot, label e = label f → e = f) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem oneSlot : ∀ x : Word, nstar x = 1 → ∃ e : Slot, label e = x := by decide +kernel

variable {m k : ℕ} {c : Coloring m}

structure Pack (c : Coloring m) (k : ℕ) where
  B : Color → Finset (Vertex m)
  w : Vertex m → Word
  outside : ∀ i x, star (w x) i ↔ x ∉ B i
  separate : ∀ i x, x ∈ B i → ∀ y, y ∈ B i → (c.colourGraph i).Adj x y →
    bit (w x) i ≠ bit (w y) i
  floor : ∀ i, (3*k)/2 ≤ #((univ : Finset (Vertex m)) \ B i)
  cap : ∀ i, ∀ X ⊆ univ \ B i,
    edges (c.colourGraph i) X + ∑ x ∈ X, d (c.colourGraph i) (B i) x ≤ k * #X

section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype V]

def pair (A B : Finset V) (x y : V) : ℕ :=
  if x ∈ A ∧ y ∈ B ∧ G.Adj x y then 1 else 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pairSum (A B : Finset V) :
    ∑ x, ∑ y, pair G A B x y = ∑ x ∈ A, d G B x := by
  calc
    _ = ∑ x, if x ∈ A then d G B x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A
      · rw [if_pos hx]
        unfold d N
        rw [card_filter,← univ_inter B,← sum_ite_mem]
        simp [pair,hx,ite_and]
      simp [pair,hx]
    _ = _ := by rw [sum_ite_mem,univ_inter]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pairSwap (A B : Finset V) :
    ∑ x, ∑ y, pair G A B x y = ∑ x, ∑ y, pair G B A x y := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [pair,G.adj_comm (u:=y) (v:=x)]
  grind

end

namespace Pack
variable (T : Pack c k)

def levelSet (j : Color) (i : ℕ) :=
  (univ \ T.B j).filter fun x => i < wt (T.w x)

def paid (j : Color) (i : ℕ) (x y : Vertex m) :=
  let A := T.levelSet j i
  let G := c.colourGraph j
  pair G A A x y + pair G A (T.B j) x y + pair G (T.B j) A x y

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem layer (j : Color) (i : ℕ) :
    ∑ x, ∑ y, T.paid j i x y ≤ 2*k*#(T.levelSet j i) := by
  let A := T.levelSet j i
  have h := T.cap j A (filter_subset ..)
  unfold paid
  simp only [sum_add_distrib]
  rw [pairSwap _ (T.B j) (T.levelSet j i),pairSum,pairSum,hand,Nat.mul_assoc]
  unfold A at h; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem payAt (x y : Vertex m) (ne : x ≠ y) (i : ℕ)
    (cheap : i < cost (T.w x) (T.w y)) :
    1 ≤ T.paid (c.color x y) i x y := by
  let j := c.color x y
  have ov : overlaps (T.w x) (T.w y) = true := by
    by_contra n
    simp [cost,n] at cheap
  rw [cost,if_pos ov] at cheap
  have u := lt_min_iff.mp cheap
  have e : (c.colourGraph j).Adj x y := ⟨ne,rfl⟩
  have one : x ∉ T.B j ∨ y ∉ T.B j := by
    rcases allowed _ _ j ov with a|b|d
    · exact .inl ((T.outside j x).mp a)
    · exact .inr ((T.outside j y).mp b)
    by_contra! h
    exact T.separate j x h.1 y h.2 e d
  change 1 ≤ T.paid j i x y
  by_cases a : x ∈ T.B j <;> by_cases b : y ∈ T.B j
  · exact False.elim (one.elim (fun n => n a) (fun n => n b))
  all_goals simp [paid,pair,levelSet,a,b,u.1,u.2,e]

def due (x y : Vertex m) : ℕ := if x = y then 0 else cost (T.w x) (T.w y)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem dueLe (x y : Vertex m) :
    T.due x y ≤ ∑ j : Color, ∑ i ∈ range 8, T.paid j i x y := by
  by_cases e : x = y
  · simp [due,e]
  rw [due,if_neg e]
  let b := cost (T.w x) (T.w y)
  have le : b ≤ 8 := by
    have := (mass (T.w x)).2.2.1
    unfold b cost; split <;> omega
  calc
    b = ∑ _ ∈ range b, 1 := by simp
    _ ≤ ∑ i ∈ range b, T.paid (c.color x y) i x y :=
      sum_le_sum fun i hi => T.payAt x y e i (mem_range.mp hi)
    _ ≤ ∑ i ∈ range 8, T.paid (c.color x y) i x y :=
      sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := single_le_sum (f:=fun j => ∑ i ∈ range 8, T.paid j i x y)
      (fun _ _ => Nat.zero_le _) (mem_univ _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem totalLayers (j : Color) :
    (∑ i ∈ range 8, #(T.levelSet j i)) =
      ∑ x, if star (T.w x) j then wt (T.w x) else 0 := by
  have re (i : ℕ) : T.levelSet j i =
      univ.filter fun x => star (T.w x) j ∧ i < wt (T.w x) := by
    ext x
    simp [levelSet,T.outside]
  simp only [re,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases a : star (T.w x) j
  · simp only [a,true_and,if_true]
    rw [← card_filter]
    have e : (range 8).filter (fun i => i < wt (T.w x)) = range (wt (T.w x)) := by
      ext i; simp; have := (mass (T.w x)).2.2.1; omega
    rw [e,card_range]
  simp [a]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem starCost : ∀ x : Word, (∑ j : Color, if star x j then wt x else 0) =
    nstar x * wt x := by
  intro x
  have u : (univ : Finset Color) = {0,1,2} := by decide
  rw [u]
  simp [nstar,Nat.add_mul,ite_mul,Nat.add_assoc]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem totalDue :
    ∑ x, ∑ y, T.due x y ≤ 2*k*∑ x, nstar (T.w x) * wt (T.w x) := by
  have swap (j : Color) :
      (∑ x, ∑ y, ∑ i ∈ range 8, T.paid j i x y) ≤
      2*k*∑ x, if star (T.w x) j then wt (T.w x) else 0 := by
    rw [← T.totalLayers, mul_sum]
    simp_rw [show ∀ x, (∑ y, ∑ i ∈ range 8, T.paid j i x y) =
      ∑ i ∈ range 8, ∑ y, T.paid j i x y from fun x => sum_comm]
    rw [sum_comm]
    exact sum_le_sum (fun i _ => T.layer j i)
  have all := sum_le_sum (s:=univ) fun j _ => swap j
  rw [← mul_sum, sum_comm (s:=univ) (t:=univ) (f:=fun j x => if star (T.w x) j then wt (T.w x) else 0)] at all
  simp only [starCost] at all
  apply le_trans _ all
  have cost := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => T.dueLe x y
  apply le_trans cost
  rw [sum_comm (f:=fun j x => ∑ y, ∑ i ∈ range 8, T.paid j i x y)]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

def totalLoss := ∑ x, ∑ y, loss (T.w x) (T.w y)
def load (p : Point) := ∑ x, val (T.w x) p

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem capacity :
    m*m + T.totalLoss ≤ (∑ x, wt (T.w x)) + 2*k*∑ x, nstar (T.w x) * wt (T.w x) := by
  have massSum : (∑ p, T.load p) = m*8 := by
    unfold load
    rw [sum_comm]
    have h := sum_const_nat (s:=univ) (f:=fun x => ∑ p, val (T.w x) p)
      (m:=8) (fun x _ => by rw [eightSum];exact (mass _).1)
    simpa using h
  have low : 8*(m*m) ≤ ∑ p, T.load p * T.load p := by
    have h (p : Point) : m*T.load p + m*T.load p ≤ T.load p*T.load p + m*m := by
      rcases le_total m (T.load p) with h|h
      · obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le h
        rw [eq]; grind
      obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le h
      have g : ∀ b : ℕ, (b+r)*b + (b+r)*b ≤ b*b + (b+r)*(b+r) := by intro b; grind
      exact (show ∀ a b : ℕ, a = b+r → a*b+a*b ≤ b*b+a*a from
        fun a b e => by rw [e]; exact g b) m _ eq
    have all := sum_le_sum (s:=univ) fun p _ => h p
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,massSum,sum_const,smul_eq_mul,
      show #(univ : Finset Point) = 8 by decide,Nat.mul_left_comm m m 8] at all
    rw [Nat.mul_comm m 8, Nat.mul_left_comm m 8] at all
    omega
  have per (x y : Vertex m) :
      (∑ p, val (T.w x) p * val (T.w y) p) + 8*loss (T.w x) (T.w y) ≤
        8*(T.due x y + if y = x then wt (T.w x) else 0) := by
    rw [eightSum]
    by_cases h : x = y
    · subst y; simp [due,smallLoss,(mass _).2.1]
    simpa [due,h,Ne.symm h] using pay (T.w x) (T.w y)
  have all := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => per x y
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true] at all
  have eq : (∑ x, ∑ y, ∑ p, val (T.w x) p * val (T.w y) p) = ∑ p, T.load p*T.load p := by
    unfold load
    simp_rw [show ∀ x, (∑ y, ∑ p, val (T.w x) p * val (T.w y) p) =
      ∑ p, ∑ y, val (T.w x) p * val (T.w y) p from fun x => sum_comm]
    rw [sum_comm]
    simp only [sum_mul_sum]
  rw [eq] at all
  have := T.totalDue
  unfold totalLoss
  omega

def group (i : ℕ) := univ.filter fun x => nstar (T.w x) = i

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem price (hk : 1 ≤ k) (x : Word) :
    wt x + 2*k*(nstar x * wt x) + (if nstar x = 0 then 8*k-4 else 0) +
    (if nstar x = 2 then 2 else 0) + (if nstar x = 3 then 2*k+3 else 0) = 8*k+4 := by
  have := (mass x).2.2.2
  rcases show nstar x = 0 ∨ nstar x = 1 ∨ nstar x = 2 ∨ nstar x = 3 by omega with h|h|h|h <;>
    simp [wt,h] <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem allowance (hk : 1 ≤ k) (eq : m = 8*k+1) :
    T.totalLoss + #(T.group 0)*(8*k-4) + #(T.group 2)*2 + #(T.group 3)*(2*k+3) ≤ 3*m := by
  have p := sum_congr (s₁:=(univ : Finset (Vertex m))) rfl fun x _ => price hk (T.w x)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at p
  have tot : m*m + m*3 = 8*(m*k)+m*4 := by
    rw [← Nat.mul_add, show m+3 = 8*k+4 by omega,Nat.mul_add, Nat.mul_left_comm m 8]
  rw [Nat.mul_add #(T.group 3), Nat.mul_left_comm #(T.group 3) 2]
  have a := T.capacity
  unfold group
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem faceCharge : #(T.group 2)*((3*k)/2-#(T.group 3)) ≤ T.totalLoss := by
  have row (x : Vertex m) (h : x ∈ T.group 2) :
      (3*k)/2-#(T.group 3) ≤ ∑ y, loss (T.w x) (T.w y) := by
    obtain ⟨i,forced⟩ := transverse _ (mem_filter.mp h).2
    let A := (univ \ T.B i) \ T.group 3
    have cover : univ \ T.B i ⊆ A ∪ T.group 3 := by
      intro y hy; by_cases d : y ∈ T.group 3
      · exact mem_union_right _ d
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,d⟩)
    have count := (T.floor i).trans ((card_le_card cover).trans (card_union_le ..))
    calc
      _ ≤ ∑ _ ∈ A, 1 := by rw [sum_const,smul_eq_mul,mul_one];omega
      _ ≤ ∑ y ∈ A, loss (T.w x) (T.w y) := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        exact forced _ ((T.outside i y).mpr (mem_sdiff.mp a).2)
          (fun e => b (mem_filter.mpr ⟨mem_univ _,e⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have tot := sum_le_sum row
  rw [sum_const,smul_eq_mul] at tot
  exact tot.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bounds (hk : 53 ≤ k) (eq : m = 8*k+1) :
    T.totalLoss ≤ 24*k+3 ∧ #(T.group 0) ≤ 3 ∧ #(T.group 2) ≤ 18 ∧ #(T.group 3) ≤ 11 := by
  have val := T.allowance (by omega) eq
  have a : #(T.group 0) ≤ 3 := by
    by_contra! bad
    have := Nat.mul_le_mul_right (8*k-4) (show 4 ≤ #(T.group 0) by omega)
    omega
  have b : #(T.group 3) ≤ 11 := by
    by_contra! bad
    have := Nat.mul_le_mul_right (2*k+3) (show 12 ≤ #(T.group 3) by omega)
    omega
  refine ⟨by omega,a,?_,b⟩
  by_contra! bad
  have p := T.faceCharge
  have := Nat.mul_le_mul_right ((3*k)/2-#(T.group 3)) (show 19 ≤ #(T.group 2) by omega)
  omega

end Pack

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sideFloor (hk : 4 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1))
    (j : Color) (B : Finset (Vertex m)) (s : Vertex m → Bool)
    (col : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → s x ≠ s y)
    (cap : ∀ x ∉ B, d (c.colourGraph j) B x ≤ k) :
    (3*k)/2 ≤ #(univ \ B) := by
  let X := univ \ B
  let L := B.filter fun x => s x = false
  let R := B \ L
  have ls : L ⊆ B := filter_subset ..
  have rs : R ⊆ B := sdiff_subset
  have free (A : Finset (Vertex m)) (ab : A ⊆ B)
      (v : Bool) (mono : ∀ x ∈ A, s x = v) : Repair.Free c j A.toList := by
    intro x hx y hy ne e
    have a := mem_toList.mp hx
    have b := mem_toList.mp hy
    exact col x (ab a) y (ab b) ⟨ne,e⟩ ((mono _ a).trans (mono _ b).symm)
  have nd (A : Finset (Vertex m)) (ab : A ⊆ B) : (X.toList ++ A.toList).Nodup := by
    refine List.nodup_append.mpr ⟨X.nodup_toList,A.nodup_toList,?_⟩
    intro x hx y hy h
    subst y
    exact (mem_sdiff.mp (mem_toList.mp hx)).2 (ab (mem_toList.mp hy))
  have degree (A : Finset (Vertex m)) (ab : A ⊆ B) (x : Vertex m) (out : x ∉ B) :
      Repair.contacts c x j A.toList = d (c.colourGraph j) A x := by
    unfold Repair.contacts d N
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (A.nodup_toList.filter _),List.toFinset_filter,toList_toFinset]
    congr 1
    ext y
    rw [mem_filter,mem_filter,decide_eq_true_eq]
    exact ⟨fun p => ⟨p.1,fun e => out (e.symm ▸ ab p.1),p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  have fl := free L ls false (fun x hx => (mem_filter.mp hx).2)
  have fr := free R rs true (by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    simpa [L,a] using b)
  have order : L.toList.length + R.toList.length + X.toList.length = 8*k+1 := by
    have b : #R+#L = #B := card_sdiff_add_card_eq_card ls
    have xs : #X+#B = m := (card_sdiff_add_card_eq_card (subset_univ B)).trans (by simp)
    simp only [length_toList]; omega
  have floor := Repair.correctedAssignment (σ:=0) hk avoid (Repair.sideLawExact hk avoid)
    order (nd L ls) (nd R rs) fl fr (by
      intro x hx
      have out := (mem_sdiff.mp (mem_toList.mp hx)).2
      rw [degree L ls x out,degree R rs x out,← split_d _ ls x]
      exact cap x out)
  simpa only [length_toList,Nat.sub_zero] using floor

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem best {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ B, strict G k B ∧ ∀ X ⊆ univ \ B, edges G X + ∑ x ∈ X, d G B x ≤ k * #X := by
  let f := fun B : Finset V => (edges G B : ℤ) - ↑(k * #B)
  obtain ⟨S,_,max⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨B,_,st,h⟩ := optimize G S k
  refine ⟨B,st,?_⟩
  intro X xs
  have d : Disjoint X B := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (xs hx)).2)
  have m := max (X ∪ B) (mem_univ _)
  have e := split_edges G (show X ⊆ X ∪ B from subset_union_left)
  have rem : (X ∪ B) \ X = B := by
    ext v
    have n : v ∈ B → v ∉ X := fun b x => disjoint_left.mp d x b
    simp; tauto
  rw [rem] at e
  unfold f at m
  rw [card_union_of_disjoint d,Nat.mul_add] at m
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pack (hk : 53 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) :
    Nonempty (Pack c k) := by
  choose B st cap using fun j => best (c.colourGraph j) k
  have no (j : Color) : ¬ OddBlock.OddIn (c.colourGraph j) (B j) := by
    have lim : #(B j) ≤ m := (card_le_univ _).trans (by simp)
    apply strictNoOdd _ hk (by omega) (st j)
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,j,fun _ _ e => fi e,fun i => (fe i).2⟩
  choose side col using fun j => OddBip.bipOfNoOdd _ (no j)
  let b := fun x j => if x ∈ B j then some (side j x) else none
  let w := fun x => (b x 0,b x 1,b x 2)
  have entry (x : Vertex m) (j : Color) : bit (w x) j = b x j := by
    fin_cases j <;> rfl
  refine ⟨⟨B,w,?_,?_,?_,cap⟩⟩
  · intro i x; simp [star,entry,b]
  · intro i x hx y hy e
    simpa [entry,b,hx,hy] using col i x hx y hy e
  · intro i
    apply sideFloor (by omega) eq avoid i (B i) (side i) (col i)
    intro x hx
    have a := cap i {x} (singleton_subset_iff.mpr (by simp [hx]))
    rw [sum_singleton,card_singleton,mul_one] at a
    omega

end Erdos556.OddAggregate
end

-- NineShift
section
namespace Erdos556.Nine.Detour

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {P Q : List (Vertex 33)} {x y : Vertex 33}

structure Seed (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (P : List (Vertex 33)) (x y : Vertex 33) : Prop where
  core : Setup c g B L R
  first : L x = true
  nd : P.Nodup
  sub : P ⊆ verts B
  head : P.head? = some x
  last : P.getLast? = some y
  chain : P.IsChain (fun i j => c.color i j = g)
  low : 4 ≤ P.length
  high : P.length ≤ 6
  blocked : ¬PathOn c g B x y (P.length+2)

def exterior (B : Mask 33) (P : List (Vertex 33)) : Finset (Vertex 33) :=
  (verts B).toFinset \ P.toFinset

def labels (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (z : Vertex 33) :=
  Finset.univ.filter (fun i : Fin P.length => c.color z (P.get i) = g)

def count (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (z : Vertex 33) :=
  (labels c g P z).card

def edge (c : Coloring 33) (g : Color) (L : Mask 33) (P : List (Vertex 33)) (s t : Vertex 33) :=
  if L s ≠ L t ∧ c.color s t = g then count c g P s + count c g P t - 1 else 0

namespace Seed

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem splice (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {i j : Fin Q.length} {a b : Fin P.length} (lt : i.val < j.val)
    (eq : b.val + i.val = a.val + j.val)
    (u : c.color (Q.get i) (P.get a) = g) (v : c.color (Q.get j) (P.get b) = g) :
    False := by
  have ab : a.val < b.val := by omega
  let A := P.take (a.val+1)
  let M := (Q.take (j.val+1)).drop i.val
  let D := P.drop b.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mm : M ⊆ Q := fun _ t => List.mem_of_mem_take (List.mem_of_mem_drop t)
  have md : D ⊆ P := fun _ t => List.mem_of_mem_drop t
  have sep : ∀ z ∈ M, z ∉ P := by
    intro z m n
    exact (Finset.mem_sdiff.mp (q.sub z (mm m))).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro z h k
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨j,hj,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hi e
    unfold D at hj f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj s.nd).mp (e.trans f.symm)
    rw [List.length_take] at hi
    omega
  have na : A.Nodup := s.nd.sublist (List.take_sublist _ _)
  have nd : D.Nodup := s.nd.sublist (List.drop_sublist _ _)
  have nm : M.Nodup := (q.nd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get a) := by
    simp [A,List.getLast?_take]
  have fm : M.head? = some (Q.get i) := by
    simp [M,List.head?_drop,show i.val < j.val+1 by omega]
  have lm : M.getLast? = some (Q.get j) := by
    simp [M,List.getLast?_drop,List.getLast?_take,List.length_take_of_le j.isLt,
      show ¬j.val+1 ≤ i.val by omega]
  have fd : D.head? = some (P.get b) := by
    simp [D,List.head?_drop]
  have chain : Q.IsChain (fun i j => c.color i j = g) := by
    apply q.chain.imp
    intro i j e
    unfold edge at e
    split at e
    · rename_i h; exact h.2
    · omega
  have join : (A ++ M).IsChain (fun i j => c.color i j = g) :=
    List.isChain_append.mpr ⟨s.chain.take _,(chain.take _).drop _,
      by simpa [la,fm] using (c.symmetric _ _).trans u⟩
  apply s.blocked
  refine ⟨(A ++ M) ++ D,?_,?_,?_,?_,?_,?_⟩
  · apply (na.append nm (fun _ a m => sep _ m (ma a))).append nd
    intro z h k
    rcases List.mem_append.mp h with t|t
    · exact dis t k
    · exact sep _ t (md k)
  · intro z h
    rcases List.mem_append.mp h with t|t
    · rcases List.mem_append.mp t with m|m
      · exact s.sub (ma m)
      · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (q.sub z (mm m))).1
    · exact s.sub (md t)
  · simp only [A,M,D,List.length_append,List.length_take,List.length_drop]
    omega
  · simp [List.head?_append,A,List.head?_take,s.head]
  · simp [List.getLast?_append,D,List.getLast?_drop,s.last,show ¬P.length ≤ b.val by omega]
  · exact List.isChain_append.mpr ⟨join,s.chain.drop _,
      by simpa [List.getLast?_append,lm,fd] using v⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem baseCross (s : Seed c g B L R P x y)
    {i j : Vertex 33} (mi : i ∈ verts B) (mj : j ∈ verts B)
    (ne : i ≠ j) (e : c.color i j = g) : L i ≠ L j := by
  intro same
  by_cases h : L i = true
  · exact s.core.fl _ (mem_verts.mpr h) _ (mem_verts.mpr (same.symm.trans h)) ne e
  have u := mem_verts.mp mi
  have t := mem_verts.mp mj
  rw [←s.core.union] at u t
  simp only [join,Bool.or_eq_true] at u t
  exact s.core.fr _ (mem_verts.mpr (u.resolve_left h)) _
    (mem_verts.mpr (t.resolve_left (fun l => h (same.trans l)))) ne e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem parity {T : List (Vertex 33)} {z : Vertex 33}
    (hd : T.head? = some z)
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
private theorem spineParity (s : Seed c g B L R P x y) (i : Fin P.length) :
    L (P.get i) = true ↔ i.val % 2 = 0 := by
  rw [←s.first]
  apply parity s.head
  apply List.isChain_iff_getElem.mpr
  intro i hi
  exact s.baseCross (s.sub (List.getElem_mem _)) (s.sub (List.getElem_mem _))
    (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj s.nd).mp eq))
    (List.isChain_iff_getElem.mp s.chain i hi)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem walkCross (q : Walk (exterior B P) (edge c g L P) Q) :
    Q.IsChain (fun i j => L i ≠ L j) := by
  apply q.chain.imp
  intro i j e
  unfold edge at e
  split at e
  · rename_i t; exact t.1
  · omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem touchParity (s : Seed c g B L R P x y)
    {z : Vertex 33} (mz : z ∈ exterior B P) (j : Fin P.length)
    (m : j ∈ labels c g P z) : L z = true ↔ j.val % 2 = 1 := by
  obtain ⟨t,o⟩ := Finset.mem_sdiff.mp mz
  have ne : z ≠ P.get j := fun e => o (List.mem_toFinset.mpr (e.symm ▸ P.get_mem j))
  have cross := s.baseCross (List.mem_toFinset.mp t) (s.sub (P.get_mem j)) ne
    (Finset.mem_filter.mp m).2
  have also := s.spineParity j
  revert cross also
  cases L z <;> cases L (P.get j) <;> simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem endParity (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t) :
    L t = L z ↔ Q.length % 2 = 1 := by
  have len : 0 < Q.length := by
    obtain ⟨T,e⟩ := List.head?_eq_some_iff.mp hd
    simp [e]
  have e := parity hd (walkCross q) ⟨Q.length-1,by omega⟩
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),Option.some.injEq] at tl
  simp only [List.get_eq_getElem,tl] at e
  rw [e]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem arcSum (nd : Q.Nodup) (f : Vertex 33 → Nat) :
    ∑ i : Fin Q.length, f (Q.get i) = (Q.map f).sum := by
  rw [←List.sum_toFinset _ nd]
  apply Finset.sum_bij (fun i _ => Q.get i)
  · exact fun i _ => List.mem_toFinset.mpr (Q.get_mem i)
  · intro i _ j _ e
    exact Fin.ext ((List.getElem_inj nd).mp e)
  · intro x hx
    obtain ⟨i,e⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    exact ⟨i,Finset.mem_univ _,e⟩
  · intro i _; rfl

private def shift {p r : Nat} (i : Fin r) (j : Fin p) : Nat :=
  j.val + (r-1-i.val)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem shiftInj (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {i k : Fin Q.length} {j l : Fin P.length}
    (a : j ∈ labels c g P (Q.get i)) (b : l ∈ labels c g P (Q.get k))
    (eq : shift i j = shift k l) : i = k ∧ j = l := by
  unfold shift at eq
  rcases Nat.lt_trichotomy i.val k.val with lt|same|gt
  · exact False.elim (s.splice q (a := j) (b := l) lt (by omega)
      (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2)
  · exact ⟨Fin.ext same,Fin.ext (by omega)⟩
  · exact False.elim (s.splice q (a := l) (b := j) gt (by omega)
      (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem shiftParity (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t)
    {i : Fin Q.length} {j : Fin P.length}
    (a : j ∈ labels c g P (Q.get i)) :
    shift i j % 2 = if L t then 1 else 0 := by
  have one := s.touchParity (q.sub _ (Q.get_mem i)) _ a
  have two := parity hd (walkCross q) i
  have three := endParity q hd tl
  unfold shift
  revert one two three
  cases L (Q.get i) <;> cases L z <;> cases L t <;> simp <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shiftSum (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t) :
    2*(Q.map (count c g P)).sum + (if L t then 1 else 0) ≤ P.length + Q.length := by
  let D := Finset.univ.sigma (fun i : Fin Q.length => labels c g P (Q.get i))
  let b := (P.length + Q.length - (if L t then 1 else 0))/2
  have size : D.card = (Q.map (count c g P)).sum := by
    rw [←arcSum q.nd]
    exact Finset.card_sigma _ _
  have bound : D.card ≤ b := by
    rw [←Finset.card_range b]
    apply Finset.card_le_card_of_injOn (fun a => shift a.1 a.2 / 2)
    · rintro ⟨i,j⟩ m
      have u : j ∈ labels c g P (Q.get i) := (Finset.mem_sigma.mp m).2
      have f := s.shiftParity q hd tl u
      apply Finset.mem_range.mpr
      change shift i j / 2 < b
      unfold b shift at *
      omega
    · rintro ⟨i,j⟩ m ⟨k,l⟩ n eq
      have a : j ∈ labels c g P (Q.get i) := (Finset.mem_sigma.mp m).2
      have d : l ∈ labels c g P (Q.get k) := (Finset.mem_sigma.mp n).2
      have f := s.shiftParity q hd tl a
      have g := s.shiftParity q hd tl d
      change shift i j / 2 = shift k l / 2 at eq
      obtain ⟨rfl,rfl⟩ := s.shiftInj q a d (by omega)
      rfl
  rw [size] at bound
  unfold b at bound
  have := s.low
  split_ifs at * <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem edgeSym (c : Coloring 33) (g : Color) (L : Mask 33) (P : List (Vertex 33))
    (i j : Vertex 33) : edge c g L P i j = edge c g L P j i := by
  unfold edge
  simp only [ne_comm (a := L i),c.symmetric i j,Nat.add_comm (count c g P i)]

def threshold (P : List (Vertex 33)) (L : Mask 33) (z : Vertex 33) :=
  if L z then P.length/2 else (P.length+1)/2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem countBound (s : Seed c g B L R P x y)
    {z : Vertex 33} (mz : z ∈ exterior B P) :
    count c g P z ≤ threshold P L z := by
  have q : Walk (exterior B P) (edge c g L P) [z] := ⟨by simpa,by simp,by simp⟩
  have f := s.shiftSum q (z := z) (t := z) rfl rfl
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    List.length_cons,List.length_nil] at f
  unfold threshold
  split_ifs at * <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem packed (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t) :
    2*(Q.map (count c g P)).sum + 1 ≤ threshold P L z + threshold P L t + Q.length := by
  have f := s.shiftSum q hd tl
  have b := s.shiftSum (q.reverse (edgeSym _ _ _ _)) (z := t) (t := z)
    (by simpa using tl) (by simpa using hd)
  rw [List.map_reverse,List.sum_reverse,List.length_reverse] at b
  have p := endParity q hd tl
  unfold threshold
  revert p f b
  cases L t <;> cases L z <;> simp <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem noNext (s : Seed c g B L R P x y)
    {z t : Vertex 33} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (e : 0 < edge c g L P z t)
    {i j : Fin P.length} (zi : i ∈ labels c g P z) (tj : j ∈ labels c g P t) :
    i.val+1 ≠ j.val := by
  have ne : z ≠ t := by
    intro eq
    subst t
    simp [edge] at e
  have q : Walk (exterior B P) (edge c g L P) [z,t] :=
    ⟨by simp [mz,mt],by simp [ne],by simp [e]⟩
  intro eq
  exact s.splice q (i := ⟨0,by simp⟩) (j := ⟨1,by simp⟩)
    (a := i) (b := j) (by simp) (by simpa using eq.symm)
    (Finset.mem_filter.mp zi).2 (Finset.mem_filter.mp tj).2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem far (s : Seed c g B L R P x y) (len : P.length = 5)
    {z t : Vertex 33} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (e : 0 < edge c g L P z t)
    {i j : Fin P.length} (zi : i ∈ labels c g P z) (tj : j ∈ labels c g P t) :
    i.val+3 = j.val ∨ j.val+3 = i.val := by
  have a := s.noNext mz mt e zi tj
  have b := s.noNext mt mz (by rw [edgeSym]; exact e) tj zi
  have p := s.touchParity mz _ zi
  have q := s.touchParity mt _ tj
  have ne : L z ≠ L t := by
    unfold edge at e
    split at e
    · rename_i h; exact h.1
    · omega
  revert p q ne
  cases L z <;> cases L t <;> simp <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem one (s : Seed c g B L R P x y) (len : P.length = 5)
    {z t : Vertex 33} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (e : 0 < edge c g L P z t) (pos : 0 < count c g P t) : count c g P z ≤ 1 := by
  obtain ⟨j,m⟩ := Finset.card_pos.mp pos
  apply Finset.card_le_one.mpr
  intro i a k b
  have u := s.far len mz mt e a m
  have v := s.far len mz mt e b m
  exact Fin.ext (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem packing (s : Seed c g B L R P x y) :
    Packing (exterior B P) (edge c g L P) (count c g P)
      (threshold P L) ((P.length+1)/2) L := by
  have l := s.low
  have r := s.high
  refine ⟨by omega,?_,edgeSym _ _ _ _,?_,?_,?_,?_⟩
  · intro z m
    refine ⟨?_,?_,(s.countBound m).trans ?_⟩ <;> unfold threshold <;> split <;> omega
  · intro i j e
    unfold edge at e
    split at e
    · rename_i h; exact h.1
    · omega
  · intro i j e
    unfold edge at *
    split_ifs at * <;> omega
  · intro z mz t mt e ne
    have len : P.length = 5 := by unfold threshold at ne; split_ifs at ne <;> omega
    by_cases a : count c g P z = 0
    · exact .inl a
    by_cases b : count c g P t = 0
    · exact .inr (.inl b)
    have u := s.one len mz mt e (by omega)
    have v := s.one len mt mz (by rw [edgeSym]; exact e) (by omega)
    omega
  · exact fun _ q _ _ hd tl => s.packed q hd tl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem weighted (s : Seed c g B L R P x y) :
    let U := exterior B P
    let a := count c g P
    let u := threshold P L
    2*(∑ z ∈ U, (a z - 1)) + (∑ z ∈ U, ∑ t ∈ U, edge c g L P z t) ≤
      2*(∑ z ∈ U, (cap ((P.length+1)/2) u a z - 1)) :=
  s.packing.weighted (Finset.Subset.refl _)

end Seed

end Erdos556.Nine.Detour
end

-- OddRounding
section
namespace Erdos556.OddAggregate
open Finset

def blocks (e f : Slot) : Bool := e != f && overlaps (label e) (label f)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem twoLoss : ∀ e f : Slot, blocks e f → loss (label e) (label f) = 2 ∧
    loss (label f) (label e) = 2 := by decide +kernel

def barred (a b c e : Slot) := blocks e a || blocks e b || blocks e c

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem slotTest : ∀ a b c : Slot,
    overlaps (label a) (label b) = false →
    overlaps (label a) (label c) = false →
    overlaps (label b) (label c) = false →
    (∃ i : Color, ∀ e : Slot, e.1 = i → barred a b c e = true) ∨
    (∀ e : Slot, e = a ∨ e = b ∨ e = c ∨ barred a b c e = true) := by
  decide +kernel

namespace Pack
variable {m k : ℕ} {c : Coloring m} (T : Pack c k)

def fiber (e : Slot) := univ.filter fun x => T.w x = label e
def heavy := univ.filter fun e => k < 3 * #(T.fiber e)
def row (x : Vertex m) := ∑ y, loss (T.w x) (T.w y)
def expensive := univ.filter fun x => 2*k < 3*T.row x

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem memFiber {e : Slot} {x : Vertex m} : x ∈ T.fiber e ↔ T.w x = label e := by
  simp [fiber]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem distinctFibers {a b : Slot} (ne : a ≠ b) :
    Disjoint (T.fiber a) (T.fiber b) := by
  rw [disjoint_left]
  intro x u v
  exact ne ((slots a).2.2 b ((T.memFiber.mp u).symm.trans (T.memFiber.mp v)))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem fiberCap (hk : 53 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1)) (a : Slot) :
    #(T.fiber a) ≤ 2*k := by
  by_contra! big
  have cl : Repair.Clique c a.1 (T.fiber a).toList := by
    intro x hx y hy ne
    let j := c.color x y
    have wx := T.memFiber.mp (mem_toList.mp hx)
    have wy := T.memFiber.mp (mem_toList.mp hy)
    by_contra bad
    have s : ¬ star (label a) j := fun h => bad (((slots a).2.1 j).mp h)
    have xb : x ∈ T.B j := by
      by_contra n; exact s (wx ▸ (T.outside j x).mpr n)
    have yb : y ∈ T.B j := by
      by_contra n; exact s (wy ▸ (T.outside j y).mpr n)
    exact T.separate j x xb y yb ⟨ne,rfl⟩ (by rw [wx,wy])
  exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList]; omega))

def other := T.group 0 ∪ T.group 2 ∪ T.group 3

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem fewOther (hk : 53 ≤ k) (eq : m = 8*k+1) : #T.other ≤ 32 := by
  obtain ⟨_,r,q,z⟩ := T.bounds hk eq
  unfold other
  exact (card_union_le ..).trans
    ((Nat.add_le_add_right (card_union_le ..) _).trans (by omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem fromSlot (x : Vertex m) (h : x ∉ T.other) : ∃ e : Slot, x ∈ T.fiber e := by
  have n := (mass (T.w x)).2.2.2
  simp [other,group] at h
  obtain ⟨e,p⟩ := oneSlot _ (by omega : nstar (T.w x) = 1)
  exact ⟨e,T.memFiber.mpr p.symm⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem substantial (hk : 53 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1)) : 2 < #T.heavy := by
  have cover : univ ⊆ T.other ∪ univ.biUnion T.fiber := by
    intro x _
    by_cases p : x ∈ T.other
    · exact mem_union_left _ p
    obtain ⟨e,he⟩ := T.fromSlot x p
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_univ _,he⟩)
  have le := ((card_le_card cover).trans (card_union_le ..)).trans
    (Nat.add_le_add (T.fewOther hk eq) card_biUnion_le)
  rw [card_univ,Fintype.card_fin] at le
  have pay (e : Slot) (_ : e ∈ univ) :
      3 * #(T.fiber e) ≤ k + if e ∈ T.heavy then 5*k else 0 := by
    have := T.fiberCap hk avoid e
    by_cases h : e ∈ T.heavy
    · rw [if_pos h];omega
    rw [if_neg h]
    simp [heavy] at h
    omega
  have all := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,sum_const,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,smul_eq_mul,show #(univ : Finset Slot) = 12 by decide] at all
  by_contra! small
  have := Nat.mul_le_mul_right (5*k) small
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rowCost {x : Vertex m} {a b : Slot} (hx : x ∈ T.fiber a)
    (d : loss (label a) (label b) = 2) :
    #(T.fiber b)*2 ≤ T.row x := by
  have e : (∑ y ∈ T.fiber b, loss (T.w x) (T.w y)) = #(T.fiber b)*2 := by
    apply sum_const_nat
    intro y hy
    rw [T.memFiber.mp hx,T.memFiber.mp hy,d]
  rw [← e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem product (hk : 53 ≤ k) {u v : ℕ} (h : k < 3*u) (g : k < 3*v)
    (p : u*(v*2)+v*(u*2) ≤ 24*k+3) : False := by
  have d := Nat.mul_le_mul (show k+1 ≤ 3*u by omega) (show k+1 ≤ 3*v by omega)
  have f : 52*k+6 ≤ k*k := by
    have := Nat.mul_le_mul_right k hk
    omega
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc 3,
    Nat.mul_left_comm u 3] at d
  rw [← Nat.mul_assoc,← Nat.mul_assoc v,Nat.mul_comm v u] at p
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem matching (hk : 53 ≤ k) (eq : m = 8*k+1)
    {a b : Slot} (ha : a ∈ T.heavy) (hb : b ∈ T.heavy) (ne : a ≠ b) :
    overlaps (label a) (label b) = false := by
  by_contra! h
  have meet : blocks a b = true := by simp [blocks,h,ne]
  obtain ⟨u,v⟩ := twoLoss a b meet
  have x := sum_le_sum (s:=T.fiber a) fun _ hx => T.rowCost hx u
  have y := sum_le_sum (s:=T.fiber b) fun _ hy => T.rowCost hy v
  rw [sum_const,smul_eq_mul] at x y
  have z := Nat.add_le_add x y
  rw [← sum_union (T.distinctFibers ne)] at z
  have total : (∑ s ∈ T.fiber a ∪ T.fiber b, T.row s) ≤ T.totalLoss :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact product hk (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (z.trans (total.trans (T.bounds hk eq).1))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem fewExpensive (hk : 53 ≤ k) (eq : m = 8*k+1) : #T.expensive ≤ 36 := by
  have steps := sum_le_sum (s:=T.expensive) (f:=fun _ => 2*k+1) (g:=fun x => 3*T.row x)
    fun x hx => show 2*k+1 ≤ 3*T.row x from (mem_filter.mp hx).2
  rw [sum_const,smul_eq_mul,← mul_sum] at steps
  have bound : (∑ x ∈ T.expensive, T.row x) ≤ T.totalLoss :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  by_contra! bad
  have h := Nat.mul_le_mul_right (2*k+1) (show 37 ≤ #T.expensive by omega)
  have := (T.bounds hk eq).1
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem expensiveIf {a b : Slot} {x : Vertex m} (hx : x ∈ T.fiber a)
    (hb : b ∈ T.heavy) (h : blocks a b = true) : x ∈ T.expensive := by
  have d := T.rowCost hx (twoLoss _ _ h).1
  have v : k < 3 * #(T.fiber b) := (mem_filter.mp hb).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

include T in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem impossible (hk : 53 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) :
    False := by
  obtain ⟨a,b,d,ha,hb,hd,ab,ad,bd⟩ := two_lt_card_iff.mp (T.substantial hk eq avoid)
  let F := T.other ∪ T.expensive
  have small : #F ≤ 68 := (card_union_le ..).trans
    (Nat.add_le_add (T.fewOther hk eq) (T.fewExpensive hk eq))
  have safe (x : Vertex m) (out : x ∉ F) :
      ∃ e : Slot, x ∈ T.fiber e ∧ barred a b d e = false := by
    have ax : x ∉ T.other := fun h => out (mem_union_left _ h)
    have bx : x ∉ T.expensive := fun h => out (mem_union_right _ h)
    obtain ⟨e,hx⟩ := T.fromSlot x ax
    have n (f : Slot) (h : f ∈ T.heavy) : blocks e f = false := by
      by_contra! pos; exact bx (T.expensiveIf hx h (by simpa using pos))
    exact ⟨e,hx,by simp [barred,n a ha,n b hb,n d hd]⟩
  rcases slotTest a b d (T.matching hk eq ha hb ab)
    (T.matching hk eq ha hd ad) (T.matching hk eq hb hd bd) with ⟨i,no⟩|only
  · have sub : univ \ T.B i ⊆ F := by
      intro x hx
      by_contra out
      obtain ⟨e,mx,safe'⟩ := safe x out
      have z := (T.outside i x).mpr (mem_sdiff.mp hx).2
      rw [T.memFiber.mp mx] at z
      exact Bool.false_ne_true (safe'.symm.trans (no _ (((slots e).2.1 _).mp z).symm))
    have := (T.floor i).trans ((card_le_card sub).trans small)
    omega
  · have sub : univ ⊆ F ∪ (T.fiber a ∪ T.fiber b ∪ T.fiber d) := by
      intro x _
      by_cases f : x ∈ F
      · exact mem_union_left _ f
      obtain ⟨e,hx,n⟩ := safe x f
      apply mem_union_right
      rcases only e with rfl|rfl|rfl|t
      · exact mem_union_left _ (mem_union_left _ hx)
      · exact mem_union_left _ (mem_union_right _ hx)
      · exact mem_union_right _ hx
      · exact False.elim (Bool.false_ne_true (n.symm.trans t))
    have z := T.fiberCap hk avoid
    have t := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add small
      ((card_union_le ..).trans (Nat.add_le_add
        ((card_union_le ..).trans (Nat.add_le_add (z a) (z b))) (z d)))))
    rw [card_univ,Fintype.card_fin] at t
    omega
end Pack

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_odd53 (n : ℕ) (hn : 107 ≤ n) (odd : n % 2 = 1) :
    RamseyCycle n (4*n-3) := by
  intro c
  let k := n/2
  have hk : 53 ≤ k := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  obtain ⟨T⟩ := pack hk eq avoid
  exact T.impossible hk eq avoid

end Erdos556.OddAggregate
end

-- NineContact
section
namespace Erdos556.Nine.Detour

namespace Price

def h (q : Nat) := q/2
def H (q : Nat) := (q+1)/2
def T (q : Nat) := 4*q+1-h q*H q
def r (q : Nat) := 5-H q
def y (q : Nat) := 5-h q
def mx (q X : Nat) := min (r q) (X-1)
def my (q Y : Nat) := min (y q) (Y-1)
def M (q : Nat) := 26-q

def screen (q X Y : Nat) : Prop :=
  r q ≤ X → y q ≤ Y → X+Y ≤ M q → T q ≤ h q*X + H q*Y →
  3*((M q-mx q X-my q Y)*(M q-mx q X-my q Y)) +
    8*min (X*(Y-y q)) (Y*(X-r q)) + 4*((H q-1)*M q) + 12*(X+Y) <
  48*M q + 12*T q + 12*((X-mx q X)*(Y-my q Y))

instance (q X Y : Nat) : Decidable (screen q X Y) := by unfold screen; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem allRows : ∀ q : Fin 3, ∀ X Y : Fin 23, screen (q.val+4) X.val Y.val := by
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
private theorem increase {m n d k : Nat} (mn : m ≤ n) (dm : d ≤ m)
    (gap : 16 ≤ (n-d)+(m-d)) :
    3*((m-d)*(m-d)) + 4*(k*m) + 48*n ≤ 3*((n-d)*(n-d)) + 4*(k*n) + 48*m := by
  have t := Nat.mul_le_mul_left (n-m) gap
  have add : n-d = (m-d)+(n-m) := by omega
  have le := Nat.mul_le_mul_left k mn
  rw [add] at t ⊢
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm (m-d) (n-m)] at t ⊢
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem impossible {q m X Y u v A E Z : Nat}
    (ql : 4 ≤ q) (qh : q ≤ 6) (lo : 17 ≤ q+m) (hi : q+m ≤ 26)
    (parts : m = X+u+Y+v)
    (left : r q ≤ X) (right : y q ≤ Y)
    (floor : T q ≤ A) (cap : A ≤ h q*X + H q*Y)
    (profit : 4*m + T q ≤ A+E+Z)
    (positive : E ≤ min (X*(Y-y q)) (Y*(X-r q)))
    (zero : Z ≤ u*v+u*(Y-my q Y)+(X-mx q X)*v)
    (contact : 3*A+E ≤ (H q-1)*m + 3*(X+Y)) : False := by
  have row : screen q X Y := by
    have t := allRows ⟨q-4,by omega⟩ ⟨X,by omega⟩ ⟨Y,by omega⟩
    change screen (q-4+4) X Y at t
    rwa [Nat.sub_add_cancel ql] at t
  have mn : m ≤ M q := by unfold M; omega
  specialize row left right (by omega) (floor.trans cap)
  let d := mx q X + my q Y
  have bd : d ≤ m ∧ 16 ≤ (M q-d)+(m-d) := by
    unfold d M mx my r y h H
    omega
  have inc := increase mn bd.1 bd.2 (k := H q-1)
  have eq : u+(X-mx q X)+(v+(Y-my q Y)) = m-d := by
    unfold d mx my
    omega
  have sq := square (u+(X-mx q X)) (v+(Y-my q Y))
  rw [eq,Nat.add_mul,Nat.mul_add u,Nat.mul_add (X-mx q X)] at sq
  have a : M q - mx q X - my q Y = M q - d := by unfold d; omega
  rw [a] at row
  omega

end Price

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {P : List (Vertex 33)} {x y z : Vertex 33}

abbrev Group := Finset (Vertex 33)

def arc (c : Coloring 33) (g : Color) (L : Mask 33) (i j : Vertex 33) :=
  if L i ≠ L j ∧ c.color i j = g then 1 else 0

def links (c : Coloring 33) (g : Color) (L : Mask 33) (U V : Group) :=
  ∑ i ∈ U, ∑ j ∈ V, arc c g L i j

def positive (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (U : Group) :=
  U.filter (fun i => 0 < count c g P i)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem arcSym (c : Coloring 33) (g : Color) (L : Mask 33) (i j : Vertex 33) :
    arc c g L i j = arc c g L j i := by
  simp only [arc,ne_comm (a := L i),c.symmetric i j]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem linksSym (c : Coloring 33) (g : Color) (L : Mask 33) (U V : Group) :
    links c g L U V = links c g L V U := by
  unfold links
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => arcSym _ _ _ _ _))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pathCount (c : Coloring 33) (g : Color) (z : Vertex 33) (nd : P.Nodup) :
    count c g P z = (P.toFinset.filter (fun j => c.color z j = g)).card := by
  apply Finset.card_bij (fun i _ => P.get i)
  · intro i m
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (P.get_mem i),(Finset.mem_filter.mp m).2⟩
  · intro i _ j _ h
    exact Fin.ext ((List.getElem_inj nd).mp h)
  · intro t m
    obtain ⟨v,e⟩ := Finset.mem_filter.mp m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp v)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩

namespace Seed

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem acrossCore (s : Seed c g B L R P x y)
    {i j : Vertex 33} (mi : i ∈ verts B) (mj : j ∈ verts B)
    (ne : i ≠ j) (e : c.color i j = g) : L i ≠ L j := by
  intro same
  by_cases h : L i = true
  · exact s.core.fl _ (mem_verts.mpr h) _ (mem_verts.mpr (same.symm.trans h)) ne e
  have u := mem_verts.mp mi
  have t := mem_verts.mp mj
  rw [←s.core.union] at u t
  simp only [join,Bool.or_eq_true] at u t
  exact s.core.fr _ (mem_verts.mpr (u.resolve_left h)) _
    (mem_verts.mpr (t.resolve_left (fun l => h (same.trans l)))) ne e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem degreeSplit (s : Seed c g B L R P x y)
    (mz : z ∈ verts B) :
    5 ≤ (∑ j ∈ exterior B P, arc c g L z j) +
      (∑ j ∈ P.toFinset, arc c g L z j) := by
  let U := exterior B P
  let W := (verts (dropOne B z)).filter (fun j => decide (c.color z j = g))
  have nd : W.Nodup := (distinctVerts _).filter _
  have len : 5 ≤ W.toFinset.card := by
    rw [List.toFinset_card_of_nodup nd]
    simpa only [W,contacts,List.countP_eq_length_filter] using s.core.degree _ mz
  let p := fun j => L z ≠ L j ∧ c.color z j = g
  have sub : W.toFinset ⊆ U.filter p ∪ P.toFinset.filter p := by
    intro j m
    obtain ⟨t,e⟩ := List.mem_filter.mp (List.mem_toFinset.mp m)
    simp [dropOne] at t
    have pj : p j := ⟨s.acrossCore mz (mem_verts.mpr t.1) (Ne.symm t.2)
      (of_decide_eq_true e),of_decide_eq_true e⟩
    by_cases w : j ∈ P.toFinset
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨w,pj⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr (mem_verts.mpr t.1),w⟩,pj⟩)
  have bd := len.trans ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
  simpa only [arc,Finset.sum_boole,Nat.cast_id] using bd

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem exteriorDegree (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) : 2 ≤ ∑ j ∈ exterior B P, arc c g L z j := by
  have bd := s.degreeSplit (List.mem_toFinset.mp (Finset.mem_sdiff.mp mz).1)
  have low : (∑ j ∈ P.toFinset, arc c g L z j) ≤ count c g P z := by
    rw [pathCount c g z s.nd]
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    apply Finset.card_le_card
    intro j m
    obtain ⟨t,_,e⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨t,e⟩
  have cap := (s.packing.bounds _ mz).2.2
  have lim := s.high
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem weightSum (U : Group) (c : Coloring 33) (g : Color) (L : Mask 33)
    (P : List (Vertex 33)) :
    (∑ z ∈ U, ∑ t ∈ U, edge c g L P z t) =
      2*(∑ z ∈ U, (count c g P z - 1)*(∑ t ∈ U, arc c g L z t)) +
      links c g L (positive c g P U) (positive c g P U) := by
  let a := count c g P
  let w := fun z t => (a z - 1)*arc c g L z t
  let b := fun z t => if 0 < a z then if 0 < a t then arc c g L z t else 0 else 0
  have val : ∀ z t, edge c g L P z t = w z t + w t z + b z t := by
    intro z t
    unfold w b a
    rw [arcSym c g L t z]
    unfold edge arc
    split_ifs <;> simp <;> omega
  have e : (∑ z ∈ U, ∑ t ∈ U, b z t) =
      links c g L (positive c g P U) (positive c g P U) := by
    simp only [links,positive,Finset.sum_filter,b,a,Finset.sum_ite_irrel,Finset.sum_const_zero]
  have f : (∑ z ∈ U, ∑ t ∈ U, w t z) = ∑ z ∈ U, ∑ t ∈ U, w z t := Finset.sum_comm
  have k : (∑ z ∈ U, ∑ t ∈ U, w z t) =
      ∑ z ∈ U, (count c g P z - 1)*(∑ t ∈ U, arc c g L z t) := by
    simp only [w,a,Finset.mul_sum]
  simp only [val,Finset.sum_add_distrib]
  rw [e,f,k,two_mul]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem totalContact (s : Seed c g B L R P x y) :
    let U := exterior B P
    let V := positive c g P U
    6*(∑ z ∈ U, count c g P z) + links c g L V V ≤
      2*((Price.H P.length-1)*U.card) + 6*V.card := by
  intro U V
  let a := count c g P
  have id : (∑ z ∈ U, a z) = (∑ z ∈ U, (a z-1)) + V.card := by
    have val : ∀ z, a z = (a z-1) + if 0 < a z then 1 else 0 := by
      intro z; split <;> omega
    have eq := Finset.sum_congr (s₁ := U) rfl (fun z _ => val z)
    rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at eq
    exact eq
  have lower : 2*(∑ z ∈ U, (a z-1)) ≤
      ∑ z ∈ U, (a z-1)*(∑ t ∈ U, arc c g L z t) := by
    rw [Nat.mul_comm,Finset.sum_mul]
    exact Finset.sum_le_sum (fun z mz => Nat.mul_le_mul_left _ (s.exteriorDegree mz))
  have upper : (∑ z ∈ U, (cap ((P.length+1)/2) (threshold P L) a z - 1)) ≤
      (Price.H P.length-1)*U.card := by
    rw [Nat.mul_comm,←smul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro z _
    unfold cap threshold Price.H
    split_ifs <;> omega
  have w := s.weighted
  dsimp only at w
  rw [weightSum] at w
  change 2*(∑ z ∈ U, (a z-1)) +
    (2*(∑ z ∈ U, (a z-1)*(∑ t ∈ U, arc c g L z t)) + links c g L V V) ≤
    2*(∑ z ∈ U, (cap ((P.length+1)/2) (threshold P L) a z - 1)) at w
  change 6*(∑ z ∈ U, a z) + _ ≤ _
  omega

end Seed

end Erdos556.Nine.Detour
end

-- OddTolerance
section
namespace Erdos556.OddAggregate
open Finset SimpleGraph Six Levels OddGeneral
variable {m k : ℕ} {c : Coloring m}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem floorWithLoss {σ : ℕ} (hk : 4 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1))
    (j : Color) (B : Finset (Vertex m)) (s : Vertex m → Bool)
    (col : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → s x ≠ s y)
    (cap : ∀ x ∉ B, d (c.colourGraph j) B x ≤ k+σ) :
    (3*k-σ)/2 ≤ #(univ \ B) := by
  let X := univ \ B
  let L := B.filter fun x => s x = false
  let R := B \ L
  have ls : L ⊆ B := filter_subset ..
  have rs : R ⊆ B := sdiff_subset
  have free (A : Finset (Vertex m)) (ab : A ⊆ B)
      (v : Bool) (mono : ∀ x ∈ A, s x = v) : Repair.Free c j A.toList := by
    intro x hx y hy ne e
    have a := mem_toList.mp hx
    have b := mem_toList.mp hy
    exact col x (ab a) y (ab b) ⟨ne,e⟩ ((mono _ a).trans (mono _ b).symm)
  have nd (A : Finset (Vertex m)) (ab : A ⊆ B) : (X.toList ++ A.toList).Nodup := by
    refine List.nodup_append.mpr ⟨X.nodup_toList,A.nodup_toList,?_⟩
    intro x hx y hy h
    subst y
    exact (mem_sdiff.mp (mem_toList.mp hx)).2 (ab (mem_toList.mp hy))
  have degree (A : Finset (Vertex m)) (ab : A ⊆ B) (x : Vertex m) (out : x ∉ B) :
      Repair.contacts c x j A.toList = d (c.colourGraph j) A x := by
    unfold Repair.contacts d N
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (A.nodup_toList.filter _),List.toFinset_filter,toList_toFinset]
    congr 1
    ext y
    rw [mem_filter,mem_filter,decide_eq_true_eq]
    exact ⟨fun p => ⟨p.1,fun e => out (e.symm ▸ ab p.1),p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  have fl := free L ls false (fun x hx => (mem_filter.mp hx).2)
  have fr := free R rs true (by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    simpa [L,a] using b)
  have order : L.toList.length + R.toList.length + X.toList.length = 8*k+1 := by
    have b : #R+#L = #B := card_sdiff_add_card_eq_card ls
    have xs : #X+#B = m := (card_sdiff_add_card_eq_card (subset_univ B)).trans (by simp)
    simp only [length_toList]; omega
  have floor := Repair.correctedAssignment (σ:=σ) hk avoid (Repair.sideLawExact hk avoid)
    order (nd L ls) (nd R rs) fl fr (by
      intro x hx
      have out := (mem_sdiff.mp (mem_toList.mp hx)).2
      rw [degree L ls x out,degree R rs x out,← split_d _ ls x]
      exact cap x out)
  simpa only [length_toList] using floor

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem ordinaryOptimum {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ B, strict G k B ∧ ∀ X ⊆ univ \ B, edges G X + ∑ x ∈ X, d G B x ≤ k * #X := by
  let f := fun B : Finset V => (edges G B : ℤ) - ↑(k * #B)
  obtain ⟨S,_,max⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨B,_,st,h⟩ := optimize G S k
  refine ⟨B,st,?_⟩
  intro X xs
  have d : Disjoint X B := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (xs hx)).2)
  have m := max (X ∪ B) (mem_univ _)
  have e := split_edges G (show X ⊆ X ∪ B from subset_union_left)
  have rem : (X ∪ B) \ X = B := by
    ext v
    have n : v ∈ B → v ∉ X := fun b x => disjoint_left.mp d x b
    simp; tauto
  rw [rem] at e
  unfold f at m
  rw [card_union_of_disjoint d,Nat.mul_add] at m
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem packOfNoOdd (c : Coloring m) {k : ℕ} (hk : 16 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1))
    (no : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ¬ OddBlock.OddIn (c.colourGraph g) H) :
    Nonempty (Pack c k) := by
  choose B st cap using fun j => ordinaryOptimum (c.colourGraph j) k
  choose side col using fun j => OddBip.bipOfNoOdd _ (no j (B j) (st j))
  let b := fun x j => if x ∈ B j then some (side j x) else none
  let w := fun x => (b x 0,b x 1,b x 2)
  have entry (x : Vertex m) (j : Color) : bit (w x) j = b x j := by
    fin_cases j <;> rfl
  refine ⟨⟨B,w,?_,?_,?_,cap⟩⟩
  · intro i x; simp [star,entry,b]
  · intro i x hx y hy e
    simpa [entry,b,hx,hy] using col i x hx y hy e
  · intro i
    apply floorWithLoss (σ:=0) (by omega) eq avoid i (B i) (side i) (col i)
    intro x hx
    have a := cap i {x} (singleton_subset_iff.mpr (by simp [hx]))
    rw [sum_singleton,card_singleton,mul_one] at a
    omega

namespace Pack
variable (T : Pack c k)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem fiberLimit (hk : 16 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1)) (a : Slot) :
    #(T.fiber a) ≤ 2*k := by
  by_contra! big
  have cl : Repair.Clique c a.1 (T.fiber a).toList := by
    intro x hx y hy ne
    let j := c.color x y
    have wx := T.memFiber.mp (mem_toList.mp hx)
    have wy := T.memFiber.mp (mem_toList.mp hy)
    by_contra bad
    have s : ¬ star (label a) j := fun h => bad (((slots a).2.1 j).mp h)
    have xb : x ∈ T.B j := by
      by_contra n; exact s (wx ▸ (T.outside j x).mpr n)
    have yb : y ∈ T.B j := by
      by_contra n; exact s (wy ▸ (T.outside j y).mpr n)
    exact T.separate j x xb y yb ⟨ne,rfl⟩ (by rw [wx,wy])
  exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList]; omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem vacantOne : ∀ a : Slot,
    #(univ.filter fun e => e ≠ a ∧ blocks e a = false) ≤ 7 := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem vacantTwo : ∀ a b : Slot, overlaps (label a) (label b) = false →
    #(univ.filter fun e => e ≠ a ∧ e ≠ b ∧ blocks e a = false ∧ blocks e b = false) ≤ 4 := by
  decide +kernel

private def threshold (k : ℕ) := if k = 16 then 10 else max 11 (k/2+2)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem thresholdCost (hk : 16 ≤ k) : 24*k+3 < 4*(threshold k * threshold k) := by
  unfold threshold
  split
  · omega
  by_cases large : 21 ≤ k
  · have a : k+3 ≤ 2*max 11 (k/2+2) := by omega
    have p := Nat.mul_le_mul a a
    have b := Nat.mul_le_mul_right k large
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm _ 2] at p
    omega
  have p := Nat.mul_le_mul (le_max_left 11 (k/2+2)) (le_max_left 11 (k/2+2))
  omega

private def large := univ.filter fun e => threshold k ≤ #(T.fiber e)
private def costly := univ.filter fun x => nstar (T.w x) = 1 ∧ 2*threshold k ≤ T.row x
private def excess := T.other ∪ T.costly

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem excessCharge :
    #(T.group 2)*((3*k)/2-#(T.group 3)) + #T.costly * (2*threshold k) ≤ T.totalLoss := by
  have row (x : Vertex m) (h : x ∈ T.group 2) :
      (3*k)/2-#(T.group 3) ≤ ∑ y, loss (T.w x) (T.w y) := by
    obtain ⟨i,forced⟩ := transverse _ (mem_filter.mp h).2
    let A := (univ \ T.B i) \ T.group 3
    have cover : univ \ T.B i ⊆ A ∪ T.group 3 := by
      intro y hy; by_cases d : y ∈ T.group 3
      · exact mem_union_right _ d
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,d⟩)
    have count := (T.floor i).trans ((card_le_card cover).trans (card_union_le ..))
    calc
      _ ≤ ∑ _ ∈ A, 1 := by rw [sum_const,smul_eq_mul,mul_one];omega
      _ ≤ ∑ y ∈ A, loss (T.w x) (T.w y) := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        exact forced _ ((T.outside i y).mpr (mem_sdiff.mp a).2)
          (fun e => b (mem_filter.mpr ⟨mem_univ _,e⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have tot := sum_le_sum row
  rw [sum_const,smul_eq_mul] at tot
  have extra := sum_le_sum (s:=T.costly) (f:=fun _ => 2*threshold k) (g:=T.row)
    fun _ hx => (mem_filter.mp hx).2.2
  rw [sum_const,smul_eq_mul] at extra
  have dis : Disjoint (T.group 2) T.costly := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2.1
    omega
  apply le_trans (Nat.add_le_add tot extra)
  change (∑ x ∈ T.group 2, T.row x) + (∑ x ∈ T.costly, T.row x) ≤ T.totalLoss
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem budget {r q z b : ℕ} (hk : 16 ≤ k)
    (pay : q*((3*k)/2-z)+b*(2*threshold k)+r*(8*k-4)+q*2+z*(2*k+3) ≤ 24*k+3) :
    r+q+z ≤ 16 ∧ r+q+z+b ≤ 23 := by
  have limit : z ≤ 11 := by
    by_contra! bad
    have := Nat.mul_le_mul_right (2*k+3) (show 12 ≤ z by omega)
    omega
  have point := Nat.mul_le_mul_left r (show (3*k)/2-z+2 ≤ 8*k-4 by omega)
  have qcost : (q+r)*((3*k)/2-z+2) + b*(2*threshold k)+z*(2*k+3) ≤ 24*k+3 := by
    rw [Nat.add_mul,Nat.mul_add q];omega
  have other : r+q+z ≤ 16 := by
    by_contra! bad
    have p := Nat.mul_le_mul_right ((3*k)/2-z+2) (show 17-z ≤ q+r by omega)
    rcases show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 by omega with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [Nat.reduceSub] at p; omega)
  refine ⟨other,?_⟩
  have x := Nat.mul_le_mul_left (q+r) (show k+1 ≤ (3*k)/2-z+2+z by omega)
  have y := Nat.mul_le_mul_right z (show q+r ≤ 16 by omega)
  have t := Nat.mul_le_mul_left b (show k+1 ≤ 2*threshold k by unfold threshold;split <;> omega)
  have u := Nat.mul_le_mul_left z (show k+1+16 ≤ 2*k+3 by omega)
  by_contra! bad
  have a := Nat.mul_le_mul_right (k+1) (show 24 ≤ q+r+z+b by omega)
  rw [Nat.mul_add (q+r) _ z] at x
  rw [Nat.mul_add z, Nat.mul_comm z 16] at u
  rw [Nat.add_mul,Nat.add_mul (q+r)] at a
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem bounds16 (hk : 16 ≤ k) (eq : m = 8*k+1) :
    Finset.card T.other ≤ 16 ∧ #T.excess ≤ 23 ∧ T.totalLoss ≤ 24*k+3 := by
  have val := T.allowance (by omega) eq
  have charge := T.excessCharge
  obtain ⟨a,b⟩ := budget (r:=#(T.group 0)) (q:=#(T.group 2)) (z:=#(T.group 3))
    (b:=#T.costly) hk (by omega)
  have p : #T.other ≤ #(T.group 0)+#(T.group 2)+#(T.group 3) :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  exact ⟨p.trans a,(card_union_le ..).trans ((Nat.add_le_add_right p _).trans b),by omega⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem largeDisjoint (hk : 16 ≤ k) (eq : m = 8*k+1)
    {a b : Slot} (ha : a ∈ T.large) (hb : b ∈ T.large) (ne : a ≠ b) :
    overlaps (label a) (label b) = false := by
  by_contra! h
  have meet : blocks a b = true := by simp [blocks,h,ne]
  obtain ⟨u,v⟩ := twoLoss a b meet
  have x := sum_le_sum (s:=T.fiber a) fun _ hx => T.rowCost hx u
  have y := sum_le_sum (s:=T.fiber b) fun _ hy => T.rowCost hy v
  rw [sum_const,smul_eq_mul] at x y
  have z := Nat.add_le_add x y
  rw [← sum_union (T.distinctFibers ne)] at z
  have total : (∑ s ∈ T.fiber a ∪ T.fiber b, T.row s) ≤ T.totalLoss :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have val := z.trans (total.trans (T.bounds16 hk eq).2.2)
  have product := Nat.mul_le_mul (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [← Nat.mul_assoc,← Nat.mul_assoc #(T.fiber b),Nat.mul_comm #(T.fiber b) #(T.fiber a)] at val
  have := thresholdCost hk
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem freeSlot {x : Vertex m} (out : x ∉ T.excess) :
    ∃ e : Slot, x ∈ T.fiber e ∧ ∀ a ∈ T.large, blocks e a = false := by
  obtain ⟨e,hx⟩ := T.fromSlot x (fun h => out (mem_union_left _ h))
  refine ⟨e,hx,?_⟩
  intro a ha
  by_contra! h
  have row := T.rowCost hx (twoLoss e a (by simpa using h)).1
  have lim : threshold k ≤ #(T.fiber a) := (mem_filter.mp ha).2
  apply out
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by rw [T.memFiber.mp hx]; exact (slots e).1,
    by omega⟩)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem lightUnion (L : Finset Slot) (out : ∀ a ∈ L, a ∉ T.large) :
    #(L.biUnion T.fiber) ≤ #L * (threshold k - 1) := by
  apply card_biUnion_le.trans
  apply le_trans _ (le_of_eq (show (∑ _ ∈ L, (threshold k-1)) = #L*(threshold k-1) by
    rw [sum_const,smul_eq_mul]))
  refine sum_le_sum fun a ha => ?_
  have low := out a ha
  simp [large] at low
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem enough (hk : 16 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) : 2 < #T.large := by
  obtain ⟨small,few,_⟩ := T.bounds16 hk eq
  have one : T.large.Nonempty := by
    by_contra bad
    have light := T.lightUnion univ (fun a _ h => bad ⟨a,h⟩)
    have cover : univ ⊆ T.other ∪ univ.biUnion T.fiber := by
      intro x _
      by_cases p : x ∈ T.other
      · exact mem_union_left _ p
      obtain ⟨e,he⟩ := T.fromSlot x p
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_univ _,he⟩)
    have pay := ((card_le_card cover).trans (card_union_le ..)).trans (Nat.add_le_add small light)
    rw [card_univ,Fintype.card_fin,show #(univ : Finset Slot) = 12 by decide] at pay
    unfold threshold at pay
    split at pay <;> omega
  obtain ⟨a,ha⟩ := one
  have second : ∃ b ∈ T.large, b ≠ a := by
    by_contra! only
    let L := univ.filter fun e => e ≠ a ∧ blocks e a = false
    have light := (T.lightUnion L (fun e he h => (mem_filter.mp he).2.1 (only e h))).trans
      (Nat.mul_le_mul_right _ (vacantOne a))
    have cover : univ ⊆ T.excess ∪ (T.fiber a ∪ L.biUnion T.fiber) := by
      intro x _
      by_cases p : x ∈ T.excess
      · exact mem_union_left _ p
      obtain ⟨e,he,out⟩ := T.freeSlot p
      apply mem_union_right
      by_cases d : e = a
      · exact mem_union_left _ (d ▸ he)
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,d,out a ha⟩,he⟩)
    have pay := ((card_le_card cover).trans (card_union_le ..)).trans
      (Nat.add_le_add few ((card_union_le ..).trans (Nat.add_le_add (T.fiberLimit hk avoid a) light)))
    rw [card_univ,Fintype.card_fin] at pay
    unfold threshold at pay
    split at pay <;> omega
  obtain ⟨b,hb,ne⟩ := second
  have dis := T.largeDisjoint hk eq ha hb ne.symm
  by_contra! bad
  have only (e : Slot) (he : e ∈ T.large) (x : e ≠ a) (y : e ≠ b) : False :=
    (two_lt_card_iff.mpr ⟨a,b,e,ha,hb,he,ne.symm,x.symm,y.symm⟩).not_ge bad
  let L := univ.filter fun e => e ≠ a ∧ e ≠ b ∧ blocks e a = false ∧ blocks e b = false
  have light := (T.lightUnion L (fun e he h =>
    only e h (mem_filter.mp he).2.1 (mem_filter.mp he).2.2.1)).trans
      (Nat.mul_le_mul_right _ (vacantTwo a b dis))
  have cover : univ ⊆ T.excess ∪ ((T.fiber a ∪ T.fiber b) ∪ L.biUnion T.fiber) := by
    intro x _
    by_cases p : x ∈ T.excess
    · exact mem_union_left _ p
    obtain ⟨e,he,out⟩ := T.freeSlot p
    apply mem_union_right
    by_cases d : e = a
    · exact mem_union_left _ (mem_union_left _ (d ▸ he))
    by_cases u : e = b
    · exact mem_union_left _ (mem_union_right _ (u ▸ he))
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_filter.mpr
      ⟨mem_univ _,d,u,out a ha,out b hb⟩,he⟩)
  have f := T.fiberLimit hk avoid
  have pay := ((card_le_card cover).trans (card_union_le ..)).trans
    (Nat.add_le_add few ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add (f a) (f b))) light)))
  rw [card_univ,Fintype.card_fin] at pay
  unfold threshold at pay
  split at pay <;> omega

include T in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem impossible16 (hk : 16 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) :
    False := by
  obtain ⟨a,b,d,ha,hb,hd,ab,ad,bd⟩ := two_lt_card_iff.mp (T.enough hk eq avoid)
  let F := T.excess
  have small : #F ≤ 23 := (T.bounds16 hk eq).2.1
  have safe (x : Vertex m) (out : x ∉ F) :
      ∃ e : Slot, x ∈ T.fiber e ∧ barred a b d e = false := by
    obtain ⟨e,hx,n⟩ := T.freeSlot out
    exact ⟨e,hx,by simp [barred,n a ha,n b hb,n d hd]⟩
  rcases slotTest a b d (T.largeDisjoint hk eq ha hb ab)
    (T.largeDisjoint hk eq ha hd ad) (T.largeDisjoint hk eq hb hd bd) with ⟨i,no⟩|only
  · have sub : univ \ T.B i ⊆ F := by
      intro x hx
      by_contra out
      obtain ⟨e,mx,safe'⟩ := safe x out
      have z := (T.outside i x).mpr (mem_sdiff.mp hx).2
      rw [T.memFiber.mp mx] at z
      exact Bool.false_ne_true (safe'.symm.trans (no _ (((slots e).2.1 _).mp z).symm))
    have := (T.floor i).trans ((card_le_card sub).trans small)
    omega
  · have sub : univ ⊆ F ∪ (T.fiber a ∪ T.fiber b ∪ T.fiber d) := by
      intro x _
      by_cases f : x ∈ F
      · exact mem_union_left _ f
      obtain ⟨e,hx,n⟩ := safe x f
      apply mem_union_right
      rcases only e with rfl|rfl|rfl|t
      · exact mem_union_left _ (mem_union_left _ hx)
      · exact mem_union_left _ (mem_union_right _ hx)
      · exact mem_union_right _ hx
      · exact False.elim (Bool.false_ne_true (n.symm.trans t))
    have z := T.fiberLimit hk avoid
    have t := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add small
      ((card_union_le ..).trans (Nat.add_le_add
        ((card_union_le ..).trans (Nat.add_le_add (z a) (z b))) (z d)))))
    rw [card_univ,Fintype.card_fin] at t
    omega
end Pack

end Erdos556.OddAggregate
end
