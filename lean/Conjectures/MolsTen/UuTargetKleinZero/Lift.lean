import Conjectures.MolsTen.UuTargetKleinZero.Model
import Conjectures.MolsTen.S4UuForcedFarStructure
import Conjectures.MolsTen.S4UnmarkedLevelTwoFar
import Mathlib.Tactic.IntervalCases

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.MolsTen.UuTargetKleinThree and UuTargetKleinFour
by makai891124-prog in goldbach-proofs. The first coordinate has repeated
top colours in this case. Its two remaining matchings must both be tested.
-/

namespace KZero
open KTen
namespace LiftAux

abbrev Point := Lab × Lab
abbrev Levels := Ax → Point → Lab

def norm (a : Ax) : Lab → Lab :=
  if a = 0 then ![2,3,1,0,4,5,6,7,8,9]
  else if a = 1 then ![3,1,0,2,4,5,6,7,8,9]
  else ![2,0,3,1,4,5,6,7,8,9]
def denorm (a : Ax) : Lab → Lab :=
  if a = 0 then ![3,2,0,1,4,5,6,7,8,9]
  else if a = 1 then ![2,1,3,0,4,5,6,7,8,9]
  else ![1,3,0,2,4,5,6,7,8,9]
theorem norm_bij : ∀ a, Function.Bijective (norm a) := by
  intro a
  exact ⟨(show Function.LeftInverse (denorm a) (norm a) from by revert a; decide).injective,
    (show Function.RightInverse (denorm a) (norm a) from by revert a; decide).surjective⟩
def kval (x : Fin 16) (a : Ax) := norm a (kleinVal x a)
def body (L : Levels) (a : Ax) (p : Point) := norm a (L a p)

theorem body_array (L : Levels) (h : IsArray L) : IsArray (body L) := by
  have tr (i : Point → Lab) (a b : Ax)
      (he : Function.Bijective (fun p => (i p, L b p))) :
      Function.Bijective (fun p => (i p, body L b p)) :=
    (Function.Bijective.prodMap (Function.bijective_id) (norm_bij b)).comp he
  exact ⟨fun a => tr Prod.fst a a (h.1 a), fun a => tr Prod.snd a a (h.2.1 a),
    fun a b hab => (Function.Bijective.prodMap (norm_bij a) (norm_bij b)).comp (h.2.2 a b hab)⟩

def block (x : Fin 16) : Point := klein0 x
def marked (p : Point) : Prop := ∃ x : Fin 16, p = block x
instance (p : Point) : Decidable (marked p) := inferInstanceAs (Decidable (∃ x : Fin 16, p = block x))

theorem kval_lt : ∀ x a, (kval x a).val < 4 := by decide
theorem kval_cover : ∀ a b : Ax, a ≠ b → ∀ s t : Mark, ∃ x, kval x a = small s ∧ kval x b = small t := by decide
def sk (l : Lab) : Mark := Fin.ofNat 4 l.val
def uk (l : Lab) : Un := Fin.ofNat 6 (l.val - 4)
theorem sk_eq (l : Lab) (h : l.val < 4) : small (sk l) = l := by
  apply Fin.ext; exact Nat.mod_eq_of_lt h
theorem uk_eq (l : Lab) (h : 4 ≤ l.val) : big (uk l) = l := by
  apply Fin.ext
  change 4 + (l.val - 4) % 6 = l.val
  have hl := l.isLt
  rw [Nat.mod_eq_of_lt (show l.val - 4 < 6 by omega)]
  omega
theorem sk_small (s : Mark) : sk (small s) = s := by
  apply Fin.ext; exact Nat.mod_eq_of_lt s.isLt
theorem uk_big (u : Un) : uk (big u) = u := by
  apply Fin.ext
  change (4 + u.val - 4) % 6 = u.val
  rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt u.isLt]

theorem side_first (a : Ax) : a ≠ a+1 := by revert a; decide
theorem side_second (a : Ax) : a ≠ a+2 := by revert a; decide
theorem side_ne (a : Ax) : a+1 ≠ a+2 := by revert a; decide
theorem all_axes (a : Ax) : ∀ b : Ax, b=a ∨ b=a+1 ∨ b=a+2 := by revert a; decide

variable (B : Levels) (hB : IsArray B) (hK : ∀ x a, B a (block x) = kval x a)

include hB hK in
theorem mark_pair (a b : Ax) (hab : a ≠ b) (p : Point)
    (ha : (B a p).val < 4) (hb : (B b p).val < 4) : marked p := by
  obtain ⟨x, hxa, hxb⟩ := kval_cover a b hab (sk (B a p)) (sk (B b p))
  refine ⟨x, (hB.2.2 a b hab).1 (Prod.ext ?_ ?_)⟩
  · change B a p = B a (block x)
    rw [hK, hxa, sk_eq _ ha]
  · change B b p = B b (block x)
    rw [hK, hxb, sk_eq _ hb]

include hK in
theorem mark_all (p : Point) (h : marked p) (a : Ax) : (B a p).val < 4 := by
  obtain ⟨x, rfl⟩ := h
  rw [hK]
  exact kval_lt x a

def isFar (p : Point) : Prop := 4 ≤ (B 0 p).val ∧ 4 ≤ (B 1 p).val ∧ 4 ≤ (B 2 p).val
instance (p : Point) : Decidable (isFar B p) := inferInstanceAs (Decidable (4 ≤ (B 0 p).val ∧ 4 ≤ (B 1 p).val ∧ 4 ≤ (B 2 p).val))
theorem far_all (p : Point) (hp : isFar B p) (a : Ax) : 4 ≤ (B a p).val := by
  fin_cases a
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2

theorem far_if (p : Point) (h : ∀ a, 4 ≤ (B a p).val) : isFar B p :=
  ⟨h 0, h 1, h 2⟩

include hB hK in
theorem hasBlock (p : Point) :
    (((B 0 p).val < 4 ∧ (B 1 p).val < 4) → (B 2 p).val < 4) ∧
    (((B 0 p).val < 4 ∧ (B 2 p).val < 4) → (B 1 p).val < 4) ∧
    (((B 1 p).val < 4 ∧ (B 2 p).val < 4) → (B 0 p).val < 4) := by
  exact ⟨fun h => mark_all B hK p (mark_pair B hB hK 0 1 (by decide) p h.1 h.2) 2,
    fun h => mark_all B hK p (mark_pair B hB hK 0 2 (by decide) p h.1 h.2) 1,
    fun h => mark_all B hK p (mark_pair B hB hK 1 2 (by decide) p h.1 h.2) 0⟩

def marks : Finset Point := Finset.univ.filter marked
theorem mark_card : marks.card = 16 := by decide
def drow (l : Lab) := (marks.filter (fun p => p.1 = l)).card
def dcol (l : Lab) := (marks.filter (fun p => p.2 = l)).card
def prof (f : Lab → Nat) : Nat × Nat × Nat × Nat :=
    ((Finset.univ.filter (fun x => f x = 1)).card, (Finset.univ.filter (fun x => f x = 2)).card,
     (Finset.univ.filter (fun x => f x = 3)).card, (Finset.univ.filter (fun x => f x = 4)).card)
theorem prof_row : prof drow = (6,2,2,0) := by decide
theorem prof_col : prof dcol = (6,2,2,0) := by decide

def farPoint (p : Place) : Point := (small (row p), small (column p))
theorem farPoint_inj : ∀ p q, farPoint p = farPoint q → p = q := by decide
theorem farPoint_iff (p : Point) : ((drow p.1 = 3 ∧ 2 ≤ dcol p.2) ∨ (drow p.1 = 2 ∧ dcol p.2 = 3)) ↔ ∃ q, p = farPoint q := by
  revert p; decide

include hB hK in
theorem marks_eq : marks = Finset.univ.filter (fun p => (B 0 p).val < 4 ∧ (B 1 p).val < 4 ∧ (B 2 p).val < 4) := by
  ext p
  simp only [marks, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨mark_all B hK p h 0, mark_all B hK p h 1, mark_all B hK p h 2⟩,
    fun h => mark_pair B hB hK 0 1 (by decide) p h.1 h.2.1⟩

include hB hK in
theorem far_iff (p : Point) : isFar B p ↔ ∃ q, p = farPoint q := by
  have H := Conjectures.MolsTen.S4UuForcedFarStructure B hB (hasBlock B hB hK)
  dsimp only at H
  rw [← marks_eq B hB hK] at H
  have eq := (H mark_card prof_row prof_col).2 p
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, isFar, drow, dcol] using eq.trans (farPoint_iff p)

include hB hK in
theorem far_here (p : Place) : isFar B (farPoint p) :=
  (far_iff B hB hK _).2 ⟨p, rfl⟩

def extract (a : Ax) (p : Place) := uk (B a (farPoint p))

include hB hK in
theorem extract_at (a : Ax) (p : Place) : big (extract B a p) = B a (farPoint p) :=
  uk_eq _ (far_all B _ (far_here B hB hK p) a)

include hB hK in
theorem legal : Legal (extract B) := by
  constructor
  · intro a u
    have H := Conjectures.MolsTen.S4UnmarkedLevelTwoFar B hB (hasBlock B hB hK)
    dsimp only at H
    rw [← marks_eq B hB hK] at H
    have hcard := (H mark_card a (big u) (by change 4 ≤ 4 + u.val; omega)).1
    rw [← hcard]
    refine Finset.card_bij (fun p _ => farPoint p) ?_ ?_ ?_
    · intro p hp
      have he := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, far_here B hB hK p⟩, (extract_at B hB hK a p).symm.trans (congrArg big he)⟩
    · exact fun p _ q _ hp => farPoint_inj p q hp
    · intro p hp
      obtain ⟨q,rfl⟩ := (far_iff B hB hK p).1 (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      change uk (B a (farPoint q)) = u
      rw [(Finset.mem_filter.mp hp).2, uk_big]
  · constructor
    · intro a p q hp h
      have he : B a (farPoint p) = B a (farPoint q) :=
        (extract_at B hB hK a p).symm.trans ((congrArg big h).trans (extract_at B hB hK a q))
      exact ⟨fun hrow => hp (farPoint_inj p q ((hB.1 a).1 (Prod.ext (congrArg small hrow) he))),
        fun hcol => hp (farPoint_inj p q ((hB.2.1 a).1 (Prod.ext (congrArg small hcol) he)))⟩
    · intro a b hab p q h
      have he (i : Ax) (h' : extract B i p = extract B i q) : B i (farPoint p) = B i (farPoint q) :=
        (extract_at B hB hK i p).symm.trans ((congrArg big h').trans (extract_at B hB hK i q))
      exact farPoint_inj p q ((hB.2.2 a b hab).1 (Prod.ext (he a (congrArg Prod.fst h)) (he b (congrArg Prod.snd h))))
 
def lineIx (h : Mark) (mid : Bool) : Lab :=
  ⟨h.val / 2 + if mid then 2 else 0, by have hh := h.isLt; split <;> omega⟩
def index (h : Mark) (p : Point) : Lab :=
  if h.val % 2 = 0 then p.1 else p.2
def ins (h : Mark) (l k : Lab) : Point :=
  if h.val % 2 = 0 then (l,k) else (k,l)
theorem index_ins (h : Mark) (l k : Lab) : index h (ins h l k) = l := by
  simp [index, ins]; split <;> rfl
theorem ins_other : ∀ h l k, index (h+1) (ins h l k) = k := by decide
theorem index_inj (h : Mark) (p q : Point) (e₁ : index h p = index h q)
    (e₂ : index (h+1) p = index (h+1) q) : p = q := by
  fin_cases h
  · exact Prod.ext e₁ e₂
  · exact Prod.ext e₂ e₁
  · exact Prod.ext e₁ e₂
  · exact Prod.ext e₂ e₁
include hB in
theorem index_array (a : Ax) (h : Mark) :
    Function.Bijective (fun p : Point => (index h p, B a p)) := by
  unfold index
  by_cases hp : h.val % 2 = 0
  · simpa [hp] using hB.1 a
  · simpa [hp] using hB.2.1 a

include hB in
theorem line_bij (a : Ax) (h : Mark) (l : Lab) :
    Function.Bijective (fun k : Lab => B a (ins h l k)) := by
  constructor
  · intro p q he
    have h' := (index_array B hB a h).1 (Prod.ext (by change index h (ins h l p) = index h (ins h l q); rw [index_ins,index_ins]) he)
    simpa only [ins_other] using congrArg (index (h+1)) h'
  · intro k
    obtain ⟨p,hp⟩ := (index_array B hB a h).2 (l,k)
    let q := index (h+1) p
    have hp₁ : index h p = l := congrArg Prod.fst hp
    have hp₂ : B a p = k := congrArg Prod.snd hp
    have eq : ins h l q = p := index_inj h _ _ ((index_ins h l q).trans hp₁.symm) (ins_other h l q)
    exact ⟨q,congrArg (B a) eq |>.trans hp₂⟩

theorem onLine_iff (h : Mark) (mid : Bool) (p : Place) :
    onLine h mid p ↔ index h (farPoint p) = lineIx h mid := by
  unfold onLine index
  rw [Fin.ext_iff]
  by_cases hh : h.val % 2 = 0 <;> simp [hh, farPoint, small, lineIx]

def gap (a : Ax) (h : Mark) (mid : Bool) (s : Mark) :=
  if mid then s = shade0 a h 0 ∨ s = shade0 a h 1 else s = cap a h
instance (a : Ax) (h : Mark) (mid : Bool) (s : Mark) : Decidable (gap a h mid s) := by unfold gap; infer_instance

theorem no_block_gap : ∀ h mid a s x, gap a h mid s →
    index h (block x) = lineIx h mid → kval x a ≠ small s := by decide

theorem slot_of_gap : ∀ a h mid s k, gap a h mid s →
    ¬ (∃ q : Place, ins h (lineIx h mid) k = farPoint q) →
    (∀ x : Fin 16, ins h (lineIx h mid) k ≠ block x) →
    k.val ≥ 4 := by decide

noncomputable def slot (a : Ax) (h : Mark) (mid : Bool) (s : Mark) : Point :=
  Classical.choose ((index_array B hB a h).2 (lineIx h mid, small s))
theorem slot_line (a : Ax) (h : Mark) (mid : Bool) (s : Mark) :
    index h (slot B hB a h mid s) = lineIx h mid :=
  congrArg Prod.fst (Classical.choose_spec ((index_array B hB a h).2 (lineIx h mid, small s)))
theorem slot_mark (a : Ax) (h : Mark) (mid : Bool) (s : Mark) :
    B a (slot B hB a h mid s) = small s :=
  congrArg Prod.snd (Classical.choose_spec ((index_array B hB a h).2 (lineIx h mid, small s)))
theorem slot_is (a : Ax) (h : Mark) (mid : Bool) (s : Mark) (p : Point)
    (hl : index h p = lineIx h mid) (hm : B a p = small s) :
    p = slot B hB a h mid s :=
  (index_array B hB a h).1 (Prod.ext (hl.trans (slot_line B hB a h mid s).symm)
    (hm.trans (slot_mark B hB a h mid s).symm))
include hB hK in
theorem slot_not_block (a : Ax) (h : Mark) (mid : Bool) (s : Mark) (hs : gap a h mid s) :
    ¬ marked (slot B hB a h mid s) := by
  rintro ⟨x,he⟩
  apply no_block_gap h mid a s x hs ((congrArg (index h) he).symm.trans (slot_line B hB a h mid s))
  rw [← hK, ← he, slot_mark B hB a h mid s]

include hB hK in
theorem slot_site (a : Ax) (h : Mark) (mid : Bool) (s : Mark) (hs : gap a h mid s) :
    4 ≤ (index (h+1) (slot B hB a h mid s)).val := by
  let p := slot B hB a h mid s
  let k := index (h+1) p
  have he : ins h (lineIx h mid) k = p :=
    index_inj h _ _ ((index_ins h (lineIx h mid) k).trans (slot_line B hB a h mid s).symm)
      (ins_other h _ _)
  apply slot_of_gap a h mid s k hs
  · rintro ⟨q,hq⟩
    have ff := far_all B _ (far_here B hB hK q) a
    rw [← hq, he, slot_mark B hB a h mid s] at ff
    exact (Nat.not_lt_of_ge ff) s.isLt
  · intro x hx
    exact slot_not_block B hB hK a h mid s hs ⟨x, he.symm.trans hx⟩

include hB hK in
theorem slot_un (a : Ax) (h : Mark) (mid : Bool) (s : Mark) (hs : gap a h mid s)
    (b : Ax) (hb : a ≠ b) : 4 ≤ (B b (slot B hB a h mid s)).val := by
  by_contra! hu
  apply slot_not_block B hB hK a h mid s hs
  apply mark_pair B hB hK a b hb _ ?_ hu
  rw [slot_mark B hB a h mid s]
  exact s.isLt

def edge (p : Point) (a : Ax) : Edge :=
  (uk (B (a+1) p), uk (B (a+2) p))

theorem edge_mark (a : Ax) (s : Mark) (p : Point)
    (hm : B a p = small s) (h₁ : 4 ≤ (B (a+1) p).val) (h₂ : 4 ≤ (B (a+2) p).val) :
    (fun i => B i p) = arm a s (edge B p a) := by
  funext i
  rcases all_axes a i with rfl | rfl | rfl
  · simpa [arm] using hm
  · simpa [arm, (side_first a).symm,edge] using (uk_eq _ h₁).symm
  · simpa [arm, (side_second a).symm,(side_ne a).symm,edge] using (uk_eq _ h₂).symm

noncomputable def top (a : Ax) (h : Mark) : Edge := edge B (slot B hB a h false (cap a h)) a
noncomputable def mid (a : Ax) (h : Mark) (d : Fin 2) : Edge :=
  edge B (slot B hB a h true (shade0 a h d)) a
theorem shade_gap (a : Ax) (h : Mark) (d : Fin 2) : gap a h true (shade0 a h d) := by revert a h d; decide
theorem shade_ne (a : Ax) (h : Mark) : shade0 a h 0 ≠ shade0 a h 1 := by revert a h; decide

include hB hK in
theorem slot_triple (a : Ax) (h : Mark) (m : Bool) (s : Mark) (hs : gap a h m s) :
    (fun i => B i (slot B hB a h m s)) = arm a s (edge B (slot B hB a h m s) a) :=
  edge_mark B a s _ (slot_mark B hB a h m s) (slot_un B hB hK a h m s hs _ (side_first a))
    (slot_un B hB hK a h m s hs _ (side_second a))

noncomputable def origin (a : Ax) (e : Edge) : Point :=
  Classical.choose ((hB.2.2 (a+1) (a+2) (side_ne a)).2 (big e.1,big e.2))
theorem origin_pair (a : Ax) (e : Edge) :
    (B (a+1) (origin B hB a e), B (a+2) (origin B hB a e)) = (big e.1,big e.2) :=
  Classical.choose_spec ((hB.2.2 (a+1) (a+2) (side_ne a)).2 (big e.1,big e.2))
theorem origin_left (a : Ax) (e : Edge) : B (a+1) (origin B hB a e) = big e.1 :=
  congrArg Prod.fst (origin_pair B hB a e)
theorem origin_right (a : Ax) (e : Edge) : B (a+2) (origin B hB a e) = big e.2 :=
  congrArg Prod.snd (origin_pair B hB a e)
theorem origin_is (a : Ax) (e : Edge) (p : Point)
    (e₁ : B (a+1) p = big e.1) (e₂ : B (a+2) p = big e.2) : p = origin B hB a e :=
  (hB.2.2 (a+1) (a+2) (side_ne a)).1 ((Prod.ext e₁ e₂).trans (origin_pair B hB a e).symm)
theorem origin_edge (a : Ax) (p : Point)
    (e₁ : 4 ≤ (B (a+1) p).val) (e₂ : 4 ≤ (B (a+2) p).val) : p = origin B hB a (edge B p a) :=
  origin_is B hB a _ p (uk_eq _ e₁).symm (uk_eq _ e₂).symm
include hB hK in
theorem slot_origin (a : Ax) (h : Mark) (m : Bool) (s : Mark) (hs : gap a h m s) :
    slot B hB a h m s = origin B hB a (edge B (slot B hB a h m s) a) :=
  origin_edge B hB a _ (slot_un B hB hK a h m s hs _ (side_first a))
    (slot_un B hB hK a h m s hs _ (side_second a))

noncomputable def tint (a : Ax) (e : Edge) : Nat := min 4 (B a (origin B hB a e)).val

include hB hK in
theorem slot_tint (a : Ax) (h : Mark) (m : Bool) (s : Mark) (hs : gap a h m s) :
    tint B hB a (edge B (slot B hB a h m s) a) = s.val := by
  unfold tint
  rw [← slot_origin B hB hK a h m s hs, slot_mark B hB a h m s]
  exact min_eq_right (Nat.le_of_lt s.isLt)

include hB hK in
theorem slot_fresh (a : Ax) (h : Mark) (m : Bool) (s : Mark) (hs : gap a h m s)
    (b : Ax) (hb : a ≠ b) :
    Fresh (extract B) b h m (uk (B b (slot B hB a h m s))) := by
  intro p hp he
  have hline := (onLine_iff h m p).1 hp
  have he' := congrArg big he
  rw [uk_eq _ (slot_un B hB hK a h m s hs b hb), extract_at B hB hK] at he'
  have eq := (index_array B hB b h).1 (Prod.ext ((slot_line B hB a h m s).trans hline.symm) he')
  have hf := far_all B _ (far_here B hB hK p) a
  rw [← eq, slot_mark B hB a h m s] at hf
  exact (Nat.not_lt_of_ge hf) s.isLt

include hB hK in
theorem slots_ne (a b : Ax) (h : Mark) (m : Bool) (s t : Mark)
    (hs : gap a h m s) (_ht : gap b h m t) (hab : a ≠ b ∨ s ≠ t) :
    slot B hB a h m s ≠ slot B hB b h m t := by
  intro eq
  rcases hab with hne | hne
  · have hh :=  slot_un B hB hK a h m s hs b hne
    rw [eq,slot_mark B hB b h m t] at hh
    exact (Nat.not_lt_of_ge hh) t.isLt
  · by_cases he : a = b
    · subst b
      have hh :=  slot_mark B hB a h m s
      rw [eq,slot_mark B hB a h m t] at hh
      exact hne (by simpa only [sk_small] using (congrArg sk hh).symm)
    · have hh :=  slot_un B hB hK a h m s hs b he
      rw [eq,slot_mark B hB b h m t] at hh
      exact (Nat.not_lt_of_ge hh) t.isLt

include hB hK in
theorem slots_fibre_ne (a b i : Ax) (h : Mark) (m : Bool) (s t : Mark)
    (hs : gap a h m s) (ht : gap b h m t) (hab : a ≠ b ∨ s ≠ t)
    (hia : a ≠ i) (hib : b ≠ i) :
    uk (B i (slot B hB a h m s)) ≠ uk (B i (slot B hB b h m t)) := by
  intro he
  apply slots_ne B hB hK a b h m s t hs ht hab
  apply (index_array B hB i h).1
  refine Prod.ext ((slot_line B hB a h m s).trans (slot_line B hB b h m t).symm) ?_
  have eq := congrArg big he
  rwa [uk_eq _ (slot_un B hB hK a h m s hs _ hia), uk_eq _ (slot_un B hB hK b h m t ht _ hib)] at eq

include hB hK in
theorem paint : Paint0 (extract B) (top B hB) (tint B hB) := by
  constructor
  · intro a e; exact Nat.min_le_left _ _
  · intro a e
    constructor
    · intro hc
      have ha : 4 ≤ (B a (origin B hB a e)).val := by simpa [tint] using hc
      have h₁ : 4 ≤ (B (a+1) (origin B hB a e)).val := by
        rw [origin_left B hB a e]
        exact Nat.le_add_right _ _
      have h₂ : 4 ≤ (B (a+2) (origin B hB a e)).val := by
        rw [origin_right B hB a e]
        exact Nat.le_add_right _ _
      have hf : isFar B (origin B hB a e) := far_if B _ (by
        intro b; rcases all_axes a b with rfl|rfl|rfl <;> assumption)
      obtain ⟨p,hp⟩ := (far_iff B hB hK _).1 hf
      refine ⟨p,Prod.ext ?_ ?_⟩
      · have he := origin_left B hB a e
        rw [hp] at he
        simp [extract, he, uk_big]
      · have he := origin_right B hB a e
        rw [hp] at he
        simp [extract, he, uk_big]
    · rintro ⟨p,rfl⟩
      have e₁ := extract_at B hB hK (a+1) p
      have e₂ := extract_at B hB hK (a+2) p
      have eq := origin_is B hB a (extract B (a+1) p, extract B (a+2) p) _ e₁.symm e₂.symm
      unfold tint
      rw [← eq]
      exact min_eq_left (far_all B _ (far_here B hB hK p) a)
  · intro a e g he hcol hside
    have hu : (B a (origin B hB a e)).val = (B a (origin B hB a g)).val := by
      unfold tint at he hcol
      omega
    have eq : B a (origin B hB a e) = B a (origin B hB a g) := Fin.ext hu
    have q₁ := origin_left B hB a e
    have q₂ := origin_right B hB a e
    have r₁ := origin_left B hB a g
    have r₂ := origin_right B hB a g
    have po : origin B hB a e = origin B hB a g := by
      rcases hside with hl | hr
      · apply (hB.2.2 a (a+1) (side_first a)).1 (Prod.ext eq _)
        change B (a+1) (origin B hB a e) = B (a+1) (origin B hB a g)
        rw [q₁, r₁, hl]
      · apply (hB.2.2 a (a+2) (side_second a)).1 (Prod.ext eq _)
        change B (a+2) (origin B hB a e) = B (a+2) (origin B hB a g)
        rw [q₂, r₂, hr]
    rw [po] at q₁ q₂
    exact Prod.ext (by simpa only [uk_big] using congrArg uk (q₁.symm.trans r₁))
      (by simpa only [uk_big] using congrArg uk (q₂.symm.trans r₂))
  · intro a h; exact slot_tint B hB hK a h false (cap a h) rfl
  · intro a h; exact slot_fresh B hB hK a h false (cap a h) rfl _ (side_first a)
  · intro a h; exact slot_fresh B hB hK a h false (cap a h) rfl _ (side_second a)
  · intro a h
    have eq : a+1+1 = a+2 := by revert a; decide
    unfold top edge
    rw [eq]
    exact slots_fibre_ne B hB hK a (a+1) (a+2) h false (cap a h) (cap (a+1) h) rfl rfl
      (Or.inl (side_first a)) (side_second a) (side_ne a)
  · intro a h k he
    have eq : slot B hB a h false (cap a h) = slot B hB a k false (cap a k) :=
      (slot_origin B hB hK a h false (cap a h) rfl).trans
        ((congrArg (origin B hB a) he).trans (slot_origin B hB hK a k false (cap a k) rfl).symm)
    have e₂ : index k (slot B hB a h false (cap a h)) = lineIx k false := by rw [eq,slot_line]
    have geom : ∀ h k p, index h p = lineIx h false → index k p = lineIx k false →
        4 ≤ (index (h+1) p).val → h = k := by decide
    exact geom h k _ (slot_line B hB a h false _) e₂ (slot_site B hB hK a h false (cap a h) rfl)

include hB hK in
theorem middle : Middle0 (extract B) (top B hB) (tint B hB) (mid B hB) := by
  constructor
  · intro a h d; exact slot_tint B hB hK a h true _ (shade_gap a h d)
  · intro a h d; exact slot_fresh B hB hK a h true _ (shade_gap a h d) _ (side_first a)
  · intro a h d; exact slot_fresh B hB hK a h true _ (shade_gap a h d) _ (side_second a)
  · intro a h; exact slots_fibre_ne B hB hK a a (a+1) h true _ _ (shade_gap a h 0) (shade_gap a h 1)
      (Or.inr (shade_ne a h)) (side_first a) (side_first a)
  · intro a h; exact slots_fibre_ne B hB hK a a (a+2) h true _ _ (shade_gap a h 0) (shade_gap a h 1)
      (Or.inr (shade_ne a h)) (side_second a) (side_second a)
  · intro a h d j
    have eq : a+1+1 = a+2 := by revert a; decide
    unfold mid edge
    rw [eq]
    exact slots_fibre_ne B hB hK a (a+1) (a+2) h true _ _ (shade_gap a h d) (shade_gap (a+1) h j)
      (Or.inl (side_first a)) (side_second a) (side_ne a)
  · intro a ⟨h,d⟩ ⟨k,e⟩ he
    have eq : slot B hB a h true (shade0 a h d) = slot B hB a k true (shade0 a k e) :=
      (slot_origin B hB hK a h true _ (shade_gap a h d)).trans
        ((congrArg (origin B hB a) he).trans (slot_origin B hB hK a k true _ (shade_gap a k e)).symm)
    have e₁ : index h (slot B hB a h true (shade0 a h d)) = lineIx h true := slot_line B hB a h true _
    have e₂ : index k (slot B hB a h true (shade0 a h d)) = lineIx k true := by rw [eq,slot_line]
    have site := slot_site B hB hK a h true _ (shade_gap a h d)
    have hl : h = k := by
      have geom : ∀ h k p, index h p = lineIx h true → index k p = lineIx k true →
          4 ≤ (index (h+1) p).val → h = k := by decide
      exact geom h k _ e₁ e₂ site
    subst k
    refine Prod.ext rfl ?_
    have ec := congrArg (B a) eq
    rw [slot_mark B hB a h true (shade0 a h d),slot_mark B hB a h true (shade0 a h e)] at ec
    have shade_inj : ∀ a h d j, small (shade0 a h d) = small (shade0 a h j) → d = j := by decide
    exact shade_inj a h d e ec
  · intro a h d k he
    have eq : slot B hB a h true (shade0 a h d) = slot B hB a k false (cap a k) :=
      (slot_origin B hB hK a h true _ (shade_gap a h d)).trans
        ((congrArg (origin B hB a) he).trans (slot_origin B hB hK a k false (cap a k) rfl).symm)
    have e₁ : index h (slot B hB a h true (shade0 a h d)) = lineIx h true := slot_line B hB a h true _
    have e₂ : index k (slot B hB a h true (shade0 a h d)) = lineIx k false := by rw [eq, slot_line]
    have geom : ∀ h k p, index h p = lineIx h true → index k p = lineIx k false →
        4 ≤ (index (h+1) p).val → False := by decide
    exact geom h k _ e₁ e₂ (slot_site B hB hK a h true _ (shade_gap a h d))


def lowIx (h : Mark) (z : Fin 3) : Lab :=
  if h = 0 then ![5,7,8] z else if h = 1 then ![4,7,8] z
  else if h = 2 then ![4,6,9] z else ![5,6,9] z
def lowIndex (h : Mark) (p : Point) : Lab := index (h+1) p
def anchor (h : Mark) (z : Fin 3) : Point :=
  ins h (lineIx h false) (lowIx h z)
def anchVal (h : Mark) (z : Fin 3) (a : Ax) : Mark := pin false h z a
theorem anchor_data : ∀ h z, ∃ x, (anchor h z = block x) ∧
    (∀ a, kval x a = small (anchVal h z a)) := by decide
theorem only_anchor : ∀ (h : Mark) (z : Fin 3) (x : Fin 16),
    lowIndex h (block x) = lowIx h z → block x = anchor h z := by decide
theorem not_far_low : ∀ (h : Mark) (z : Fin 3) (p : Place),
    lowIndex h (farPoint p) ≠ lowIx h z := by decide
theorem low_class : ∀ h z k,
    (ins (h+1) (lowIx h z) k = anchor h z) ∨
    (index (h+2) (ins (h+1) (lowIx h z) k) = lineIx (h+2) false) ∨
    (index (partner h) (ins (h+1) (lowIx h z) k) = lineIx (partner h) true) ∨
    (index (partner h + 2) (ins (h+1) (lowIx h z) k) = lineIx (partner h + 2) true) ∨
    4 ≤ k.val := by decide
theorem raw_core_geom : ∀ (h : Mark) (z : Fin 3) (u : Un) (k : Mark) (j : Bool),
    index k (ins (h+1) (lowIx h z) (big u)) ≠ lineIx k j := by decide
include hB hK in
theorem outside_marks (p : Point) (hm : ¬ marked p) (hf : ¬ isFar B p) :
    ∃ a : Ax, (B a p).val < 4 ∧ (∀ b : Ax, a ≠ b → 4 ≤ (B b p).val) := by
  have hex : ∃ a, (B a p).val < 4 := by
    by_contra! hh
    exact hf (far_if B p hh)
  obtain ⟨a, ha⟩ := hex
  refine ⟨a,ha,?_⟩
  intro b hb
  by_contra! ht
  exact hm (mark_pair B hB hK a b hb p ha ht)

include hB hK in
theorem low_not_far (h : Mark) (z : Fin 3) (p : Point) (hp : lowIndex h p = lowIx h z) :
    ¬ isFar B p := by
  intro hf
  obtain ⟨q,rfl⟩ := (far_iff B hB hK p).1 hf
  exact not_far_low h z q hp

include hB hK in
theorem all_on_line (h : Mark) (m : Bool) (p : Point) (hp : index h p = lineIx h m)
    (hm : ¬ marked p) (hf : ¬ isFar B p) :
    ∃ a s, gap a h m s ∧ p = slot B hB a h m s := by
  obtain ⟨a,ha,_⟩ := outside_marks B hB hK p hm hf
  let s := sk (B a p)
  have he : B a p = small s := (sk_eq _ ha).symm
  have seen : ∀ (h : Mark) (m : Bool) (a : Ax) (s : Mark), ¬ gap a h m s →
      ∃ x, index h (block x) = lineIx h m ∧ kval x a = small s := by decide
  have hs : gap a h m s := by
    by_contra hg
    obtain ⟨x,hx,hy⟩ := seen h m a s hg
    apply hm
    exact ⟨x,(index_array B hB a h).1 (Prod.ext (hp.trans hx.symm) (by change B a p = B a (block x); rw [he, hK, hy]))⟩
  exact ⟨a,s,hs,slot_is B hB a h m s p hp he⟩

include hB hK in
theorem top_vertex (h : Mark) (p : Point) (hp : index h p = lineIx h false)
    (hm : ¬ marked p) (hf : ¬ isFar B p) :
    ∃ a : Ax, ∀ i, B i p = topArm0 (top B hB) h a i := by
  obtain ⟨a,s,hs,he⟩ := all_on_line B hB hK h false p hp hm hf
  change s = cap a h at hs
  subst s
  exact ⟨a, fun i => (congrArg (B i) he).trans (congrFun (slot_triple B hB hK a h false (cap a h) rfl) i)⟩

include hB hK in
theorem mid_vertex (h : Mark) (p : Point) (hp : index h p = lineIx h true)
    (hm : ¬ marked p) (hf : ¬ isFar B p) :
    ∃ q : Ax × Fin 2, ∀ i, B i p = midArm0 (mid B hB) h q i := by
  obtain ⟨a,s,hs,he⟩ := all_on_line B hB hK h true p hp hm hf
  change s = shade0 a h 0 ∨ s = shade0 a h 1 at hs
  have hd : ∃ d : Fin 2, s = shade0 a h d := by
    rcases hs with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨d,rfl⟩ := hd
  exact ⟨(a,d), fun i => (congrArg (B i) he).trans
    (congrFun (slot_triple B hB hK a h true (shade0 a h d) (shade_gap a h d)) i)⟩

include hB hK in
theorem core_vertex (h : Mark) (z : Fin 3) (u : Un) :
    Core (top B hB) (tint B hB) (mid B hB)
      (fun a => B a (ins (h+1) (lowIx h z) (big u))) := by
  let p := ins (h+1) (lowIx h z) (big u)
  have hp : lowIndex h p = lowIx h z := index_ins _ _ _
  have hmark : ¬ marked p := by
    rintro ⟨x,hx⟩
    have he : p = anchor h z := hx.trans (only_anchor h z x ((congrArg (lowIndex h) hx).symm.trans hp))
    exact raw_core_geom h z u h false ((congrArg (index h) he).trans (index_ins _ _ _))
  obtain ⟨a, ha,hother⟩ := outside_marks B hB hK p hmark (low_not_far B hB hK h z p hp)
  let s := sk (B a p)
  have hs : B a p = small s := (sk_eq _ ha).symm
  have he := origin_edge B hB a p (hother _ (side_first a)) (hother _ (side_second a))
  refine ⟨a,s,edge B p a,?_,?_,edge_mark B a s p hs (hother _ (side_first a)) (hother _ (side_second a))⟩
  · unfold tint
    rw [← he,hs]
    exact min_eq_right (Nat.le_of_lt s.isLt)
  · rintro (⟨j,hj⟩ | ⟨j,d,hj⟩)
    · have eq := (slot_origin B hB hK a j false (cap a j) rfl).trans
          ((congrArg (origin B hB a) hj).trans he.symm)
      exact raw_core_geom h z u j false ((congrArg (index j) eq).symm.trans (slot_line B hB a j false (cap a j)))
    · have eq := (slot_origin B hB hK a j true _ (shade_gap a j d)).trans
          ((congrArg (origin B hB a) hj).trans he.symm)
      exact raw_core_geom h z u j true ((congrArg (index j) eq).symm.trans (slot_line B hB a j true _))

theorem low_not_anchor_top : ∀ h z, index (h+2) (anchor h z) ≠ lineIx (h+2) false := by decide
theorem low_not_anchor_mid₀ : ∀ h z, index (partner h) (anchor h z) ≠ lineIx (partner h) true := by decide
theorem low_not_anchor_mid₁ :
    ∀ h z, index (partner h + 2) (anchor h z) ≠ lineIx (partner h + 2) true := by decide
def low_top_pt (h : Mark) (z : Fin 3) : Point := ins (h+1) (lowIx h z) (lineIx (h+2) false)
def low_mid_pt (h : Mark) (z : Fin 3) (q : Mark) : Point := ins (h+1) (lowIx h z) (lineIx q true)
theorem low_recover_top : ∀ h z p, lowIndex h p = lowIx h z →
    index (h+2) p = lineIx (h+2) false → p = low_top_pt h z := by decide
theorem low_recover_mid₀ : ∀ h z p, lowIndex h p = lowIx h z →
    index (partner h) p = lineIx (partner h) true → p = low_mid_pt h z (partner h) := by decide
theorem low_recover_mid₁ : ∀ h z p, lowIndex h p = lowIx h z →
    index (partner h + 2) p = lineIx (partner h + 2) true → p = low_mid_pt h z (partner h + 2) := by decide

include hB hK in
theorem strongLow : Low0 (top B hB) (tint B hB) (mid B hB) := by
  refine ⟨false, ?_⟩
  intro h z
  have nblock (p : Point) (hp : lowIndex h p = lowIx h z) (hne : p ≠ anchor h z) : ¬ marked p := by
    rintro ⟨x,rfl⟩
    exact hne (only_anchor h z x hp)
  let t := low_top_pt h z
  let p := low_mid_pt h z (partner h)
  let q := low_mid_pt h z (partner h + 2)
  have ht : index (h+2) t = lineIx (h+2) false := by
    have geom : ∀ h z, index (h+2) (low_top_pt h z) = lineIx (h+2) false := by decide
    exact geom h z
  have hp : index (partner h) p = lineIx (partner h) true := by
    have geom : ∀ h z, index (partner h) (low_mid_pt h z (partner h)) = lineIx (partner h) true := by decide
    exact geom h z
  have hq : index (partner h + 2) q = lineIx (partner h + 2) true := by
    have geom : ∀ h z, index (partner h + 2) (low_mid_pt h z (partner h + 2)) = lineIx (partner h + 2) true := by decide
    exact geom h z
  have tl : lowIndex h t = lowIx h z := index_ins _ _ _
  have pl : lowIndex h p = lowIx h z := index_ins _ _ _
  have ql : lowIndex h q = lowIx h z := index_ins _ _ _
  obtain ⟨u,hu⟩ := top_vertex B hB hK (h+2) t ht
    (nblock t tl (fun eq => low_not_anchor_top h z ((congrArg (index (h+2)) eq).symm.trans ht)))
    (low_not_far B hB hK h z t tl)
  obtain ⟨v,hv⟩ := mid_vertex B hB hK (partner h) p hp
    (nblock p pl (fun eq => low_not_anchor_mid₀ h z ((congrArg (index (partner h)) eq).symm.trans hp)))
    (low_not_far B hB hK h z p pl)
  obtain ⟨w,hw⟩ := mid_vertex B hB hK (partner h + 2) q hq
    (nblock q ql (fun eq => low_not_anchor_mid₁ h z ((congrArg (index (partner h + 2)) eq).symm.trans hq)))
    (low_not_far B hB hK h z q ql)
  refine ⟨u,v,w,fun n a => B a (ins (h+1) (lowIx h z) (big n)),
    core_vertex B hB hK h z, ?_⟩
  intro a l
  obtain ⟨k,hk⟩ := (line_bij B hB a (h+1) (lowIx h z)).2 l
  rcases low_class h z k with hk₀|hk₁|hk₂|hk₃|hk₄
  · left
    obtain ⟨x,hx,hval⟩ := anchor_data h z
    exact hk.symm.trans ((congrArg (B a) (hk₀.trans hx)).trans ((hK x a).trans (hval a)))
  · exact Or.inr (Or.inl (hk.symm.trans ((congrArg (B a)
        (low_recover_top h z _ (index_ins _ _ _) hk₁)).trans (hu a))))
  · exact Or.inr (Or.inr (Or.inl (hk.symm.trans ((congrArg (B a)
        (low_recover_mid₀ h z _ (index_ins _ _ _) hk₂)).trans (hv a)))))
  · have he := hk.symm.trans ((congrArg (B a)
        (low_recover_mid₁ h z _ (index_ins _ _ _) hk₃)).trans (hw a))
    exact Or.inr (Or.inr (Or.inr (Or.inl he)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨uk k,?_⟩)))
    simpa only [uk_eq _ hk₄] using hk.symm

end LiftAux

theorem lift (L : Ax → Lab × Lab → Lab) (hL : IsArray L) (hfix : Fixed0 L) :
    ∃ f : FMap, Legal f ∧ Works0 f := by
  let B := LiftAux.body L
  have hB : IsArray B := LiftAux.body_array L hL
  have hK : ∀ x a, B a (LiftAux.block x) = LiftAux.kval x a := by
    intro x a
    change LiftAux.norm a (L a (klein0 x)) = LiftAux.norm a (kleinVal x a)
    rw [hfix]
  exact ⟨LiftAux.extract B,LiftAux.legal B hB hK, LiftAux.top B hB,LiftAux.tint B hB,LiftAux.mid B hB,
    LiftAux.paint B hB hK,LiftAux.middle B hB hK,LiftAux.strongLow B hB hK⟩

end KZero

