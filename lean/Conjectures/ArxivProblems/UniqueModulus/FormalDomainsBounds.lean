import Conjectures.ArxivProblems.UniqueModulus.FormalDomainsRetained

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalDomains.Bounds
namespace FormalDomains.Joint
open Finset
noncomputable section

def Cases (n t : ℕ) : Prop :=
  (t=6 ∧ 10 ≤ n ∧ n ≤ 14) ∨ (t=5 ∧ 10 ≤ n ∧ n ≤ 12) ∨ (t=4 ∧ n=10)

def count (link : Bool) (n u v s a b : ℕ) :=
  let w := u+v-s
  cells (u-s) (v-s) s (n-w) fun l i j k =>
    if qualify link n u v w a b l i j k then 1 else 0

theorem kept_count {M : ℕ} {A U V : Finset (ZMod M)}
    (hu : U ⊆ A) (hv : V ⊆ A) (link : Bool) (a b : ℕ) :
    (kept A U V link a b).card = count link A.card U.card V.card (U ∩ V).card a b := by
  have eq := card_union_add_card_inter U V
  have cu := card_sdiff_add_card_inter U V
  have cv := card_sdiff_add_card_inter V U
  rw [inter_comm V U] at cv
  have f := sum_cells hu hv (fun l i j k =>
    if qualify link A.card U.card V.card (U ∪ V).card a b l i j k then 1 else 0)
  rw [kept,card_filter,count]
  rw [show U.card + V.card - (U ∩ V).card = (U ∪ V).card by omega,
    show U.card - (U ∩ V).card = (U\V).card by omega,
    show V.card - (U ∩ V).card = (V\U).card by omega,
    ← card_sdiff_of_subset (union_subset hu hv)]
  exact f

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem lower (n t s : ℕ) (cases : Cases n t) (ov : s ≤ 2) (space : 6+t ≤ n+s) :
    7*2^n < 3*(count (t == 4) n 6 t s 0 0 + 2*count (t == 4) n 6 t s 1 0) := by
  rcases cases with ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ | ⟨rfl,rfl⟩
  · interval_cases n <;> interval_cases s <;> first | omega | decide +kernel
  · interval_cases n <;> interval_cases s <;> first | omega | decide +kernel
  · interval_cases s <;> decide +kernel

theorem kept_lower {M : ℕ} {A U V : Finset (ZMod M)}
    (hu : U ⊆ A) (hv : V ⊆ A) (six : U.card = 6) (cases : Cases A.card V.card)
    (ov : (U ∩ V).card ≤ 2) :
    7*2^A.card < 3*((kept A U V (V.card == 4) 0 0).card +
      2*(kept A U V (V.card == 4) 1 0).card) := by
  have h := card_le_card (union_subset hu hv)
  have f := card_union_add_card_inter U V
  rw [kept_count hu hv,kept_count hu hv,six]
  exact lower _ _ _ cases ov (by omega)

end

end FormalDomains.Joint
end

section
-- FormalDomains.Images
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A D E : Finset (ZMod M)} {c d s u v : ZMod M}
  {F G : Finset (Finset (ZMod M))} {e : ℕ} {x : Grid M} {link : Bool}

def mark (s u : ZMod M) (e : ℕ) (D : Finset (ZMod M)) :=
  tag s (D.val.sum+u) (D.card+e)

def layer (s u : ZMod M) (e : ℕ) (F : Finset (Finset (ZMod M))) := F.image (mark s u e)

structure Sent (A : Finset (ZMod M)) (s u : ZMod M) (e : ℕ) (F : Finset (Finset (ZMod M))) :
    Prop where
  sub : ∀ D ∈ F, D ⊆ A
  rep : ∀ D ∈ F, Retained A s (D.val.sum+u) (D.card+e) e

def reserve (A : Finset (ZMod M)) (c d : ZMod M) (link : Bool) (a b : ℕ) :=
  kept A (outputs A c) (outputs A d) link a b

theorem sent_base (h : Linked A c d link) :
    Sent A (c+d) 0 0 (reserve A c d link 0 0) := by
  constructor
  · exact fun _ hd => (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp hd |>.1
  · intro D hd
    simpa using retained h (by decide : 0+0 ≤ 1) hd

theorem sent_first (h : Linked A c d link) :
    Sent A (c+d) c 1 (reserve A c d link 1 0) := by
  constructor
  · exact fun _ hd => (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp hd |>.1
  · intro D hd
    simpa using retained h (by decide : 1+0 ≤ 1) hd

theorem sent_second (h : Linked A c d link) :
    Sent A (c+d) d 1 (reserve A c d link 0 1) := by
  constructor
  · exact fun _ hd => (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp hd |>.1
  · intro D hd
    simpa using retained h (by decide : 0+1 ≤ 1) hd

namespace Sent

theorem card (a : Sent A s u e F) (valid : Valid A) : (layer s u e F).card = F.card := by
  apply card_image_of_injOn
  intro D hd E he eq
  obtain ⟨len,sum⟩ := (a.rep D hd).unique (a.rep E he) valid eq
  have se : D.val.sum = E.val.sum := add_right_cancel sum
  have le : D.card = E.card := Nat.add_right_cancel len
  exact same_subset (unique_of_valid valid) (a.sub _ hd) (a.sub _ he) (Prod.ext se le)

theorem disjoint (a : Sent A s 0 0 F) (b : Sent A s u 1 G) (valid : Valid A) :
    Disjoint (layer s 0 0 F) (layer s u 1 G) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨E,he,e⟩ := mem_image.mp hy
  obtain ⟨len,sum⟩ := (b.rep _ he).unique (a.rep _ hd) valid e
  obtain ⟨w,hw,sw,cw,dw⟩ := (b.rep _ he).first.initial
  have word := subword_eq_of_valid valid (val_le_iff.mpr (a.sub D hd)) hw
    (by rw [cw,len,add_zero,card_val]) (by rw [sw,sum,add_zero])
  exact dw (by decide) (word.symm ▸ D.nodup)

def pick (s u : ZMod M) (e : ℕ) (F : Finset (Finset (ZMod M))) (x : Grid M) :=
  if h : x ∈ layer s u e F then (mem_image.mp h).choose else ∅

theorem pick_spec (h : x ∈ layer s u e F) :
    pick s u e F x ∈ F ∧ mark s u e (pick s u e F x) = x := by
  rw [pick,dite_eq_left h]
  exact (mem_image.mp h).choose_spec

theorem match_pair (a : Sent A s u 1 F) (b : Sent A s v 1 G) (valid : Valid A)
    (hx : x ∈ layer s u 1 F ∩ layer s v 1 G) :
    (pick s u 1 F x).card = (pick s v 1 G x).card ∧
    disp (pick s u 1 F x) (pick s v 1 G x) = v-u := by
  obtain ⟨hd,de⟩ := pick_spec (mem_inter.mp hx).1
  obtain ⟨he,ee⟩ := pick_spec (mem_inter.mp hx).2
  obtain ⟨len,sum⟩ := (a.rep _ hd).unique (b.rep _ he) valid (de.trans ee.symm)
  exact ⟨Nat.add_right_cancel len,by unfold disp; linear_combination sum⟩

def masks (a : Sent A s u 1 F) (b : Sent A s v 1 G) (valid : Valid A) :
    Masks A (layer s u 1 F ∩ layer s v 1 G) (v-u) where
  left := pick s u 1 F
  right := pick s v 1 G
  first _ hx := a.sub _ (pick_spec (mem_inter.mp hx).1).1
  second _ hx := b.sub _ (pick_spec (mem_inter.mp hx).2).1
  length _ hx := (a.match_pair b valid hx).1
  sum _ hx := (a.match_pair b valid hx).2
  unique := by
    intro x hx y hy eq
    exact (pick_spec (mem_inter.mp hx).1).2.symm.trans
      ((congrArg (mark s u 1) eq).trans (pick_spec (mem_inter.mp hy).1).2)

theorem intersection [NeZero M] (a : Sent A s u 1 F) (b : Sent A s v 1 G) (board : Board A)
    (ne : u ≠ v) : density A (layer s u 1 F ∩ layer s v 1 G) < 1/3 := by
  let m := a.masks b board.valid
  have freeze : m.Frozen ∅ := by intro i hi j hj x hx; simp at hx
  have h := m.count (empty_subset _) freeze
  have k := m.fixed.balanced_strict board m.balanced (sub_ne_zero.mpr ne.symm)
  simp only [card_empty,pow_zero,one_mul,total,pos,neg,sdiff_empty] at h
  exact h.trans_lt k

theorem bound [NeZero M] {T : Finset (Finset (ZMod M))}
    (a : Sent A s 0 0 F) (b : Sent A s u 1 G) (c : Sent A s v 1 T)
    (board : Board A) (short : M < 2^A.card) (ne : u ≠ v) :
    3*(F.card + G.card + T.card) < 7*2^A.card := by
  have cap := card_le_univ (layer s 0 0 F ∪ (layer s u 1 G ∪ layer s v 1 T))
  have dis := disjoint_union_right.mpr ⟨a.disjoint b board.valid,a.disjoint c board.valid⟩
  rw [card_union_of_disjoint dis,a.card board.valid,Fintype.card_prod,ZMod.card,ZMod.card] at cap
  have sum := card_union_add_card_inter (layer s u 1 G) (layer s v 1 T)
  rw [b.card board.valid,c.card board.valid] at sum
  have cross := b.intersection c board ne
  rw [density,div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm] at cross
  have nat : 3*(layer s u 1 G ∩ layer s v 1 T).card < 2^A.card := by exact_mod_cast cross
  omega

end Sent
end
end FormalDomains.Joint
end

section
-- FormalDomains.Link
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d a b x y : ZMod M}

def Common (A : Finset (ZMod M)) (c d x a b : ZMod M) : Prop :=
  a ∈ A ∧ b ∈ A ∧ step c a = x ∧ step d b = x

omit [NeZero M] in
theorem common_inputs (h : x ∈ outputs A c ∩ outputs A d) :
    ∃ a b, Common A c d x a b := by
  obtain ⟨l,r⟩ := mem_inter.mp h
  obtain ⟨a,ha,sa⟩ := mem_image.mp l
  obtain ⟨b,hb,sb⟩ := mem_image.mp r
  exact ⟨a,b,(mem_domain.mp ha).1,(mem_domain.mp hb).1,sa,sb⟩

omit [NeZero M] in
theorem Common.eq (h : Common A c d x a b) : (a-b)+(a-b) = c-d := by
  obtain ⟨_,_,u,v⟩ := h
  unfold step at u v
  linear_combination u - v

omit [NeZero M] in
theorem Common.ne (h : Common A c d x a b) (cd : c ≠ d) : a ≠ b := by
  intro e
  have f := h.eq
  rw [e,sub_self,zero_add] at f
  exact cd (sub_eq_zero.mp f.symm)

omit [NeZero M] in
theorem Common.different (h : Common A c d x a b) {u v : ZMod M}
    (l : Common A c d y u v) (board : Board A) (cd : c ≠ d) (xy : x ≠ y) : a-b ≠ u-v := by
  intro eq
  have same := (board.difference h.1 h.2.1 l.1 l.2.1 (h.ne cd) (l.ne cd) eq).1
  apply xy
  rw [← h.2.2.1,same,l.2.2.1]

theorem overlap (board : Board A) (cd : c ≠ d) :
    (outputs A c ∩ outputs A d).card ≤ 2 := by
  by_contra! gt
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp gt
  obtain ⟨a,b,h⟩ := common_inputs hx
  obtain ⟨p,q,f⟩ := common_inputs hy
  obtain ⟨u,v,g⟩ := common_inputs hz
  have one := double_collision (f.eq.trans h.eq.symm) (f.different h board cd xy.symm)
  have two := double_collision (g.eq.trans h.eq.symm) (g.different h board cd xz.symm)
  have eq : p-q-(a-b) = u-v-(a-b) := ZMod.val_injective M (by omega)
  exact f.different g board cd yz (sub_left_inj.mp eq)

theorem link_four (board : Board A) (short : M < 2^A.card)
    (cd : c ≠ d) (six : (domain A c).card = 6) (four : (domain A d).card = 4)
    (size : A.card = 10) (paths : (starts A c).card ≤ 2) :
    domain A d ⊆ outputs A c := by
  have dis := disjoint_domains board short cd (by omega) (by omega)
  have full : domain A c ∪ outputs A c = A := by
    apply eq_of_subset_of_card_le (union_subset (domain_sub A c) (outputs_sub A c))
    have sum := card_union_add_card_inter (domain A c) (outputs A c)
    rw [outputs_card board,← ends_eq,ends_card board] at sum
    omega
  intro x hx
  have mem : x ∈ A := domain_sub A _ hx
  rw [← full] at mem
  exact (mem_union.mp mem).resolve_left (disjoint_left.mp dis.symm hx)

end
end FormalDomains.Joint
end

section
-- FormalDomains.Main
namespace FormalDomains
open Finset FormalExchange FormalCenters Joint
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d : ZMod M}

theorem two_centers_of_link (board : Board A) (short : M < 2^A.card)
    (hne : c ≠ d) (hc : (domain A c).card = 6)
    (range : Cases A.card (domain A d).card)
    (four : (domain A d).card = 4 → domain A d ⊆ outputs A c) : False := by
  let link := (outputs A d).card == 4
  have extra : Linked A c d link := by
    intro eq
    apply four
    rw [← outputs_card board]
    exact eq_of_beq eq
  have slim := (sent_base extra).bound (sent_first extra) (sent_second extra) board short hne
  unfold reserve at slim
  have same := kept_swap (outputs_sub A c) (outputs_sub A d) link 1 0
  have big := kept_lower (outputs_sub A c) (outputs_sub A d)
    ((outputs_card board c).trans hc) (by rwa [outputs_card board]) (overlap board hne)
  change 7*2^A.card < 3*((kept A (outputs A c) (outputs A d) link 0 0).card +
    2*(kept A (outputs A c) (outputs A d) link 1 0).card) at big
  omega

theorem two_centers (board : Board A) (short : M < 2^A.card)
    (paths : ∀ c, (domain A c).card = 6 → (starts A c).card ≤ 2)
    (hne : c ≠ d) (hc : (domain A c).card = 6)
    (range : ((domain A d).card = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
      ((domain A d).card = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨
      ((domain A d).card = 4 ∧ A.card = 10)) : False := by
  apply two_centers_of_link board short hne hc range
  intro four
  exact link_four board short hne hc four (by omega) (paths c hc)

end

end FormalDomains
end
