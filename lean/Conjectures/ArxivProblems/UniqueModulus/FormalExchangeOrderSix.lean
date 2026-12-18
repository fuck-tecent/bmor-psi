import Conjectures.ArxivProblems.UniqueModulus.FormalExchangeRowMass

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalExchange.OrderSix
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {p q : Pair M} {x y : ZMod M}

lemma Kin.other_proper (board : Board A) (h : Kin A p q) (m : matched A q.1 q.2)
    (k : ProperRow A p.1 p.2 {v} {q.2}) : ProperRow A q.1 q.2 {v} {p.2} := by
  obtain ⟨x,g⟩ := h.symm.get_match board.valid m
  have hh := h.other_match k
  have e := board.singleton_unique hh.pos hh.neg g.pos.sub g.neg.sub hh.disj g.disj
    (card_singleton _) (card_singleton _) (card_singleton _) (card_singleton _) (by
      have h' := (full_fixed A q.1 q.2).shift ({v},{p.2}) (mem_full.mpr hh)
      have g' := (full_fixed A q.1 q.2).shift ({x},{p.2}) (mem_full.mpr (proper_full g))
      exact h'.trans g'.symm)
  obtain rfl := singleton_inj.mp e.1
  exact g

lemma extra_letter (hv : Research.Modulus.Valid A) (m : ProperRow A b a {v} {u})
    (helper : u ∈ helpers A b a) (hit : (rankRows A b a 2).Nonempty) :
    ∃ x ∈ A, x ≠ u ∧ x ≠ v ∧ x ≠ a ∧ u+u+x = v+v+a := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨hi,hsize⟩ := mem_filter.mp hi
  have g := (mem_higher.mp hi).1
  obtain ⟨vq,up⟩ := singleton_reversed hv (proper_full m) hi
  have aq : a ∈ i.2 := by
    by_contra miss
    exact disjoint_left.mp g.disj up (full_forces hv g miss helper)
  have va := (single_data m).2.2.2.1
  have Q : i.2 = {v,a} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset vq (singleton_subset_iff.mpr aq))
    rw [← g.balanced,hsize]
    simp [va]
  have hes : (i.1.erase u).card = 1 := by rw [card_erase_of_mem up,hsize]
  obtain ⟨x,hx⟩ := card_eq_one.mp hes
  have hx' : x ∈ i.1.erase u := by rw [hx]; simp
  obtain ⟨xu,xp⟩ := mem_erase.mp hx'
  have xv : x ≠ v := fun e => disjoint_left.mp g.disj xp (e.symm ▸ vq)
  have xa : x ≠ a := fun e => disjoint_left.mp g.disj xp (e.symm ▸ aq)
  have P : i.1 = {u,x} := by rw [← hx,insert_erase up]
  refine ⟨x,g.pos xp,xu,xv,xa,?_⟩
  have eq := g.eq
  rw [P,Q,val_sum_id,val_sum_id, sum_pair (Ne.symm xu),sum_pair va] at eq
  linear_combination eq - single_eq m

lemma extras_equal (hv : Research.Modulus.Valid A) (ha : a ∈ A) (hu : u ∈ A) (hv' : v ∈ A)
    (ua : u ≠ a) (hx : x ∈ A) (xu : x ≠ u) (xa : x ≠ a) (ex : u+u+x = v+v+a)
    (hy : y ∈ A) (ya : y ≠ a) (yu : y ≠ u) (ey : a+a+y = v+v+u) :
    x = y := by
  by_contra xy
  have emp : Supported A 0 := by intro _ h; simp at h
  refine impossible_twice hv hv' ((((emp.cons ha).cons hu).cons hy).cons hx)
    ?_ ((emp.cons hv').cons hv') ?_ ?_
  · simp [xy,xu,xa,yu,ya,ua]
  · simp
  · simp only [Multiset.sum_cons, Multiset.sum_zero]
    linear_combination ex + ey

lemma parent_two (board : Board A) (h : Kin A p q) :
    2*(p.1-q.1) ≠ 0 := by
  intro z
  exact (mem_erase.mp h.input).1 (board.double _ (mem_ordered.mp h.right).1 _
    (mem_ordered.mp h.left).1 (by linear_combination -z))

lemma parent_three (board : Board A) (h : Kin A p q) :
    3*(p.1-q.1) ≠ 0 := by
  intro z
  have hb := (mem_ordered.mp h.left).1
  have hc := (mem_ordered.mp h.right).1
  have ne := (mem_erase.mp h.input).1
  have g : FullRow A p.1 q.1 {p.1} {q.1} := by
    refine ⟨singleton_subset_iff.mpr hb,singleton_subset_iff.mpr hc,by simp [Ne.symm ne],
      dblStamp_iff.mpr ⟨by simp,?_⟩⟩
    simp only [singleton_val,Multiset.sum_singleton]
    linear_combination z
  have e := single_type_match board hb hc g (card_singleton _)
  have f := matchType_zero.mpr (show matched A p.1 q.1 from ⟨_,_,h.parent⟩)
  simp [rowType,f] at e

theorem sibling_order (board : Board A) (hp : p ∈ contributing A) (hq : q ∈ contributing A)
    (h : Kin A p q) : 6*(p.1-q.1) = 0 := by
  obtain ⟨_,m,_,hit,_⟩ := contributing_iff.mp hp
  obtain ⟨_,m',_,hit',_⟩ := contributing_iff.mp hq
  obtain ⟨v,k⟩ := h.get_match board.valid m
  have k' := h.other_proper board m' k
  obtain ⟨x,hx,xu,_,xa,ex⟩ := extra_letter board.valid k h.helper hit
  obtain ⟨y,hy,ya,_,yu,ey⟩ := extra_letter board.valid k' h.symm.helper hit'
  obtain ⟨hu,ha,_,_,_,_,ua⟩ := single_data h.parent
  obtain rfl := extras_equal board.valid ha hu (single_data k).1 ua hx xu xa ex hy ya yu ey
  linear_combination 3 * single_eq h.parent - ex + ey

lemma Kin.same_parent (board : Board A) {r s : Pair M}
    (h : Kin A p q) (g : Kin A r s) (one : p.1 = r.1) (two : q.1 = s.1) :
    p = r ∧ q = s := by
  have f := h.parent
  rw [one,two] at f
  obtain ⟨x,y⟩ := single_unique board f g.parent
  exact ⟨Prod.ext one y,Prod.ext two x⟩

lemma sibling_once [NeZero M] (board : Board A) {r s : Pair M}
    (hp : p ∈ contributing A) (hq : q ∈ contributing A) (h : Kin A p q)
    (hr : r ∈ contributing A) (hs : s ∈ contributing A) (g : Kin A r s) :
    p = r ∨ p = s := by
  have diff := six_pm (parent_two board h) (parent_two board g) (parent_three board h)
    (parent_three board g) (sibling_order board hp hq h) (sibling_order board hr hs g)
  have pA : (p.1,q.1) ∈ ordered A := mem_ordered.mpr ⟨(mem_ordered.mp h.left).1,h.input⟩
  have rA : (r.1,s.1) ∈ ordered A := mem_ordered.mpr ⟨(mem_ordered.mp g.left).1,g.input⟩
  rcases diff_pm board pA rA diff with e|e
  · have one := congrArg Prod.fst e
    have two := congrArg Prod.snd e
    exact .inl (h.same_parent board g one two).1
  · have one := congrArg Prod.fst e
    have two := congrArg Prod.snd e
    exact .inr (h.same_parent board g.symm one two).1

end

end FormalExchange
end

section
-- FormalExchange.Siblings
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {p q : Pair M} {m j : ℤ}

lemma class_swap (h : p ∈ classPairs A m j) : p.swap ∈ classPairs A m j := by
  obtain ⟨hb,ha,t⟩ := mem_classPairs.mp h
  obtain ⟨e,ha⟩ := mem_erase.mp ha
  exact mem_classPairs.mpr ⟨ha,mem_erase.mpr ⟨e.symm,hb⟩,(classTag_swap.trans t)⟩

lemma active_xor (t : helpTag A p.1 p.2 = j) (pos : 1 ≤ j) :
    active A p.swap ↔ ¬ active A p := by
  rcases tag_positive t pos with ⟨h,no⟩|⟨h,no⟩
  · have g : (helpers A p.1 p.2).Nonempty := card_pos.mp (by omega)
    simp [active,no,g]
  · have g : (helpers A p.2 p.1).Nonempty := card_pos.mp (by omega)
    simp [active,no,g]

lemma orientation_card {R : Finset (Pair M)}
    (closed : ∀ p ∈ R, p.swap ∈ R)
    (exclusive : ∀ p ∈ R, active A p.swap ↔ ¬ active A p) :
    2*(R.filter (active A)).card = R.card := by
  have eq : (R.filter (active A)).card = (R.filter (fun p => ¬ active A p)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨closed p hp,fun k => (exclusive p hp).mp k h⟩
    · intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨closed p hp,(exclusive p hp).mpr h⟩
  have h := card_filter_add_card_filter_not (s:=R) (active A)
  omega

lemma class_active_count (A : Finset (ZMod M)) (m j : ℤ) (pos : 1 ≤ j) :
    2*((classPairs A m j).filter (active A)).card = (classPairs A m j).card :=
  orientation_card (fun _ hp => class_swap hp) (fun _ hp => active_xor (class_tag_eq hp).2 pos)

lemma children_count (A : Finset (ZMod M)) :
    2*(children A).card = (classPairs A 0 1).card + (classPairs A 1 1).card := by
  have dis : Disjoint (classPairs A 0 1) (classPairs A 1 1) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have t := (class_tag_eq hp).1
    have u := (class_tag_eq hq).1
    omega
  rw [← card_union_of_disjoint dis]
  refine orientation_card ?_ (fun _ hp => active_xor (eligible_iff.mp hp).2.2 le_rfl)
  intro p hp
  rcases mem_union.mp hp with g | g
  · exact mem_union_left _ (class_swap g)
  · exact mem_union_right _ (class_swap g)

lemma contributing_count (A : Finset (ZMod M)) :
    2*(contributing A).card = (marked A).card := by
  refine orientation_card ?_ (fun _ hp => active_xor (class_tag_eq (mem_filter.mp hp).1).2 le_rfl)
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨class_swap hp,card_pos.mp ?_⟩
  rw [rankRows_swap]
  exact card_pos.mpr h

def siblingsOf (A : Finset (ZMod M)) :=
  (children A).filter fun q => ∃ p ∈ contributing A, Kin A p q

lemma sibling_count (board : Board A) (six : SixBound A) :
    (contributing A).card = (siblingsOf A).card := by
  choose f hf hg using fun p => fun hp : p ∈ contributing A => has_sibling board six hp
  apply card_bij f
  · intro p hp
    exact mem_filter.mpr ⟨hf p hp,p,hp,hg p hp⟩
  · intro p hp q hq e
    have k := hg q hq
    rw [← e] at k
    exact (hg p hp).symm.unique board (hf p hp) k.symm
  · intro q hq
    obtain ⟨_,p,hp,k⟩ := mem_filter.mp hq
    exact ⟨p,hp,(hg p hp).unique board (contributing_sub hp) k⟩

lemma both_siblings_count [NeZero M] (board : Board A) :
    (contributing A ∩ siblingsOf A).card ≤ 2 := by
  by_cases some : (contributing A ∩ siblingsOf A).Nonempty
  · obtain ⟨r,hr⟩ := some
    obtain ⟨hr,hr'⟩ := mem_inter.mp hr
    obtain ⟨_,s,hs,g⟩ := mem_filter.mp hr'
    have sub : contributing A ∩ siblingsOf A ⊆ {r,s} := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_inter.mp hp
      obtain ⟨_,q,hq,h⟩ := mem_filter.mp hp'
      exact mem_insert.mpr ((sibling_once board hp hq h.symm hr hs g.symm).imp_right mem_singleton.mpr)
    exact (card_le_card sub).trans ((card_insert_le ..).trans_eq (by simp))
  · simp [not_nonempty_iff_eq_empty.mp some]

theorem parent_count [NeZero M] (board : Board A) (six : SixBound A) :
    2*(marked A).card ≤ (classPairs A 0 1).card + (classPairs A 1 1).card + 4 := by
  have sub : contributing A ∪ siblingsOf A ⊆ children A :=
    union_subset contributing_sub (filter_subset ..)
  have ss := card_le_card sub
  have e := card_union_add_card_inter (contributing A) (siblingsOf A)
  have first := contributing_count A
  have second := children_count A
  have h := sibling_count board six
  have k := both_siblings_count board
  omega

lemma marked_count [NeZero M] (board : Board A) :
    countAt A.card (profile A) 0 1 2 = (marked A).card / (2*(pairs A.card:ℝ)) := by
  rw [count_identity board,classAvg]
  refine congrArg (fun z => z/(2*(pairs A.card:ℝ))) ?_
  calc
    _ = ∑ p ∈ classPairs A 0 1, if (rankRows A p.1 p.2 2).Nonempty then (1:ℝ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      have t := matched_two board (matchType_zero.mp (class_tag_eq hp).1)
      split_ifs with h
      · rw [show (rankRows A p.1 p.2 2).card = 1 from Nat.le_antisymm t (card_pos.mpr h)]
        simp
      · simp [not_nonempty_iff_eq_empty.mp h]
    _ = _ := by rw [← sum_filter, marked]; simp

theorem siblings [NeZero M] (board : Board A) (six : SixBound A) :
    2*countAt A.card (profile A) 0 1 2 ≤
      frac (profile A) 0 1 + frac (profile A) 1 1 + 2/(pairs A.card:ℝ) := by
  rw [marked_count board]
  change _ ≤ classP A 0 1 + classP A 1 1 + _
  have g : 2*((marked A).card:ℝ) ≤
      (classPairs A 0 1).card + ((classPairs A 1 1).card:ℝ) + 4 := by
    exact_mod_cast parent_count board six
  unfold classP
  rw [← mul_div_assoc, show (2:ℝ)/(pairs A.card) = 4/(2*(pairs A.card:ℝ)) by ring,
    ← add_div,← add_div]
  exact div_le_div_of_nonneg_right g (by positivity)

end

end FormalExchange
end
