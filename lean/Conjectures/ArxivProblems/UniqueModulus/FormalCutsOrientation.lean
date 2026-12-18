import Conjectures.ArxivProblems.UniqueModulus.FormalCutsCapacity
import Conjectures.ArxivProblems.UniqueModulus.FormalRowsSmall

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalCuts.Orientation
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma proper_mass_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    properMass A b a = properMass A a b := by
  refine sum_bij' (fun t _ => t.swap) (fun t _ => t.swap)
    (fun _ h => mem_proper.mpr (mem_proper.mp h).symm)
    (fun _ h => mem_proper.mpr (mem_proper.mp h).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i _
  simp [mass,add_comm]

lemma proper_rank_pos (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (h : ProperRow A b a P Q) : 0 < P.card := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  by_contra! h'
  have he := h.eq
  rw [card_eq_zero.mp (by omega : P.card = 0),
    card_eq_zero.mp (by have := h.balanced; omega : Q.card = 0)] at he
  exact hne (board.double a ha b hb (by simpa using he.symm))

lemma unmatched_rank (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (no : ¬ matched A b a) (h : ProperRow A b a P Q) : 2 ≤ P.card := by
  have hp := proper_rank_pos board hb ha h
  by_contra! lo
  obtain ⟨x,hx⟩ := card_eq_one.mp (by omega : P.card = 1)
  obtain ⟨y,hy⟩ := card_eq_one.mp (by have := h.balanced; omega : Q.card = 1)
  exact no ⟨x,y,hx ▸ hy ▸ h⟩

lemma proper_mass_third [NeZero M] (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    properMass A b a < 1/3 := by
  apply (proper_fixed A b a).balanced_strict board (fun _ hi => (mem_proper.mp hi).balanced)
  exact sub_ne_zero.mpr fun h => (mem_erase.mp ha).1
    (board.double a (mem_erase.mp ha).2 b hb h)

lemma helper_matched (hv : Research.Modulus.Valid A) (m : matched A b a)
    (hh : (helpers A b a).Nonempty) :
    properMass A b a = 1/4 ∧ (helpers A b a).card = 1 := by
  obtain ⟨x,y,h⟩ := m
  have hi : (({x},{y}) : Finset (ZMod M) × _) ∈ proper A b a := mem_proper.mpr h
  obtain ⟨u,hu⟩ := hh
  have he : helpers A b a = {y} := by
    refine Subset.antisymm (helper_forced hv h) (singleton_subset_iff.mpr ?_)
    exact (mem_singleton.mp (helper_forced hv h hu)) ▸ hu
  have ei : proper A b a = {({x},{y})} := by
    refine Subset.antisymm (fun j hj => mem_singleton.mpr ?_) (singleton_subset_iff.mpr hi)
    by_contra ne
    obtain ⟨v,hv',hy⟩ := proper_cross hv _ _ j hj _ hi ne
    have mem : v ∈ helpers A b a := by rw [he]; exact hy
    exact disjoint_left.mp (mem_proper.mp hj).disj hv'
      (helper_forced hv (mem_proper.mp hj) mem)
  rw [properMass,ei,he]
  norm_num [mass]

lemma strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (cross : Crossing s P Q)
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    Crossing s P (fun i => Q i \ H) := by
  intro i hi j hj ne
  obtain ⟨x,hx,hx'⟩ := cross i hi j hj ne
  exact ⟨x,hx,mem_sdiff.mpr ⟨hx',fun h => disjoint_left.mp (hd i hi) hx (fixed i hi h)⟩⟩

lemma mass_strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    ∑ i ∈ s, mass (P i).card (Q i).card =
      1 / 2^H.card * ∑ i ∈ s, mass (P i).card ((Q i)\H).card := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simpa only [add_zero, card_sdiff_add_card_eq_card (fixed i hi), mass, zero_add]
    using mass_remove (P i).card ((Q i)\H).card 0 H.card

def strippedPrice (k : ℕ) : ℚ := if k = 1 then 3/8 else 1/4

lemma helper_unmatched [NeZero M] (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (no : ¬ matched A b a) (hh : (helpers A b a).Nonempty) :
    properMass A b a ≤ 1 / 2^(helpers A b a).card * strippedPrice (helpers A b a).card := by
  let H := helpers A b a
  let s := proper A b a
  have hd : ∀ i ∈ s, Disjoint i.1 i.2 := fun _ h => (mem_proper.mp h).disj
  have fixed : ∀ i ∈ s, H ⊆ i.2 := fun _ h => helper_forced board.valid (mem_proper.mp h)
  rw [properMass, mass_strip_negative (P:=Prod.fst) (Q:=Prod.snd) H fixed]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc := strip_negative hd (proper_cross board.valid b a) H fixed
  refine mass_bound (fun i hi => (hd i hi).mono_right sdiff_subset) hc ?_ ?_
  · unfold strippedPrice
    split_ifs <;> norm_num
  · intro i hi
    have hr := mem_proper.mp hi
    have hl := unmatched_rank board hb ha no hr
    have he := hr.balanced
    have hd' := card_sdiff_add_card_eq_card (fixed i hi)
    have hpos : 0 < H.card := card_pos.mpr hh
    change ratio i.1.card (i.2\H).card ≤ strippedPrice H.card
    unfold strippedPrice
    split_ifs with h
    · exact ratio_three (by omega)
    · exact ratio_imbalance (by omega)

end

end FormalCuts
end

section
-- FormalCuts.Average
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def rowBound : ℚ := 67 / 256
def slope : ℚ := 1/3 - rowBound

def UnassistedBound (A : Finset (ZMod M)) : Prop :=
  ∀ b ∈ A, ∀ a ∈ A.erase b, ¬ matched A b a → helpCount A b a = 0 →
    properMass A b a ≤ rowBound

def FewHelpers (A : Finset (ZMod M)) : Prop :=
  ∀ b ∈ A, ∀ a ∈ A.erase b, (helpers A b a).card ≤ 7

lemma few_both (hv : Research.Modulus.Valid A) (few : FewHelpers A)
    (hb : b ∈ A) (ha : a ∈ A.erase b) : helpCount A b a ≤ 7 := by
  obtain ⟨hne,ha'⟩ := mem_erase.mp ha
  have g := few b hb a ha
  have h := few a ha' b (mem_erase.mpr ⟨hne.symm,hb⟩)
  unfold helpCount
  by_cases u : (helpers A b a).Nonempty
  · by_cases v : (helpers A a b).Nonempty
    · obtain ⟨x,hx⟩ := u
      obtain ⟨y,hy⟩ := v
      have ex : helpers A b a ⊆ {y} := fun _ hz => mem_singleton.mpr (shared_helper hv hz hy)
      have ey : helpers A a b ⊆ {x} := fun _ hz => mem_singleton.mpr (shared_helper hv hx hz).symm
      have e := Nat.add_le_add (card_le_card ex) (card_le_card ey)
      simp only [card_singleton] at e
      omega
    · simpa [not_nonempty_iff_eq_empty.mp v] using g
  · simpa [not_nonempty_iff_eq_empty.mp u] using h

lemma stripped_bound (k : ℕ) (hk : k ≤ 7) (hpos : 0 < k) :
    1 / 2^k * strippedPrice k ≤ rowBound - slope * k / 2 := by
  interval_cases k <;> norm_num [rowBound,slope,strippedPrice]

lemma helper_active [NeZero M] (board : Board A) (few : FewHelpers A) (hb : b ∈ A)
    (ha : a ∈ A.erase b) (hh : (helpers A b a).Nonempty)
    (flip : helpers A a b = ∅) :
    properMass A b a ≤ rowBound + slope * (matchWeight A b a - helpCount A b a / 2) := by
  have limit := few b hb a ha
  rw [helpCount,flip,card_empty,add_zero,matchWeight]
  split_ifs with h
  · obtain ⟨price,k⟩ := helper_matched board.valid h hh
    rw [price,k]; norm_num [slope,rowBound]
  · have g := (helper_unmatched board hb ha h hh).trans (stripped_bound _ limit (card_pos.mpr hh))
    linarith

lemma pair_bound [NeZero M] (board : Board A) (few : FewHelpers A) (sharp : UnassistedBound A)
    (hb : b ∈ A) (ha : a ∈ A.erase b) :
    properMass A b a ≤ rowBound + slope * (matchWeight A b a - helpCount A b a / 2) := by
  by_cases occ : (proper A b a).Nonempty
  · obtain ⟨i,hi⟩ := occ
    have either := proper_one_sided board.valid (mem_proper.mp hi)
    by_cases h : (helpers A b a).Nonempty
    · exact helper_active board few hb ha h (either.resolve_left h.ne_empty)
    have empty := not_nonempty_iff_eq_empty.mp h
    by_cases g : (helpers A a b).Nonempty
    · obtain ⟨hne,ha'⟩ := mem_erase.mp ha
      have swap := helper_active board few ha' (mem_erase.mpr ⟨hne.symm,hb⟩) g empty
      rw [proper_mass_swap, helpCount_swap, matchWeight,matched_flip]
      exact swap
    have he : helpCount A b a = 0 := by simp [helpCount,empty,not_nonempty_iff_eq_empty.mp g]
    rw [matchWeight,he]
    split_ifs with m
    · have hq := proper_mass_third board hb ha
      norm_num [slope]
      linarith
    · simpa using sharp _ hb _ ha m he
  · have limit : (helpCount A b a : ℚ) ≤ 7 := by exact_mod_cast few_both board.valid few hb ha
    rw [properMass,not_nonempty_iff_eq_empty.mp occ,sum_empty,matchWeight]
    unfold slope rowBound
    split_ifs <;> linarith

lemma pair_rhs_sum (board : Board A) :
    overPairs A (fun b a => rowBound + slope * (matchWeight A b a - helpCount A b a / 2))
      = rowBound * ((A.card:ℚ)*(A.card-1)) := by
  have bal := helper_balance board
  have base : (∑ b ∈ A, ∑ _a ∈ A.erase b, rowBound) = rowBound * ((A.card:ℚ)*(A.card-1)) := by
    calc
      _ = ∑ _b ∈ A, ((A.card:ℚ)-1) * rowBound := by
        refine sum_congr rfl fun b hb => ?_
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem hb,Nat.cast_sub (card_pos.mpr ⟨b,hb⟩),
          Nat.cast_one]
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  unfold overPairs at *
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_div,base,bal]
  ring

theorem average_upper [NeZero M] (board : Board A) (few : FewHelpers A) (sharp : UnassistedBound A) :
    overPairs A (properMass A) ≤ rowBound * ((A.card:ℚ)*(A.card-1)) := by
  rw [← pair_rhs_sum board]
  exact sum_le_sum fun _ hb => sum_le_sum fun _ ha => pair_bound board few sharp hb ha

theorem large_dichotomy [NeZero M] (board : Board A) (sharp : UnassistedBound A)
    (hn : 100 ≤ A.card) (hM : M ≤ 2^A.card) :
    ∃ b ∈ A, ∃ a ∈ A.erase b, 8 ≤ (helpers A b a).card := by
  by_contra! h
  have few : FewHelpers A := fun _ hb _ ha => Nat.lt_succ_iff.mp (h _ hb _ ha)
  exact (many_exchanges board.valid hn hM).not_ge (average_upper board few sharp)

end

end FormalCuts
end
