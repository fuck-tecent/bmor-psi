import Conjectures.ArxivProblems.UniqueModulus.FormalCentersBasic
import Conjectures.ArxivProblems.UniqueModulus.FormalExchangeOrderSix
import Conjectures.ArxivProblems.UniqueModulus.FormalExchangeData
import Conjectures.ArxivProblems.UniqueModulus.FormalExchangeClasses

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalSteps.Types
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable {m : ℤ} {j : ℕ}

abbrev degree (A : Finset (ZMod M)) (c b : ZMod M) :=
  (helpers A b (step c b)).card

lemma degree_bound (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b) :
    degree A c b + 1 ≤ (domain A c).card := by
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  simpa only [degree,center_step] using helper_size board hb (mem_erase.mpr ⟨ab,ha⟩)

lemma degree_followed (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (ha : step c b ∈ domain A c) :
    degree A c b + 2 ≤ (domain A c).card := by
  obtain ⟨hb,ha'⟩ := mem_domain.mp hb
  simpa only [degree,center_step] using
    helper_followed board hb (mem_erase.mpr ⟨ab,ha'⟩) (by rwa [center_step])

lemma degree_not_two (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) : step c (step c b) ≠ b := by
  intro e
  have ha := mem_domain.mpr ⟨(mem_domain.mp hb).2,by rw [e]; exact (mem_domain.mp hb).1⟩
  have t := degree_followed board hb ab ha
  exact no_two board (by omega) hb e

lemma high_tag (board : Board A) (high : 2 ≤ (helpers A b a).card) :
    helpTag A b a = ((helpers A b a).card : ℤ) := by
  have no : helpers A a b = ∅ := by
    by_contra e
    have := (both_helpers board.valid
      (card_pos.mp (by omega : 0 < (helpers A b a).card))
      (nonempty_iff_ne_empty.mpr e)).1
    omega
  simp [helpTag,helpCount,no]

lemma many_active {p : Pair M} (h : p ∈ classPairs A m j) (pos : 1 ≤ j)
    (act : active A p) : (helpers A p.1 p.2).card = j := by
  rcases tag_positive (class_tag_eq h).2 (by omega) with ⟨u,_⟩ | ⟨_,u⟩
  · simpa using u
  · exact (act.ne_empty u).elim

lemma following_match (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) (ha : step c b ∈ domain A c) :
    matchType A b (step c b) = 1 := by
  have out := center_outside board (show 2 ≤ (domain A c).card by
    have := degree_bound board hb ab; omega)
  have no := degree_not_two board hb ab big
  obtain ⟨hbA,haA⟩ := mem_domain.mp hb
  have h : FullRow A b (step c b) {step c (step c b)} {step c b} := by
    refine ⟨singleton_subset_iff.mpr (mem_domain.mp ha).2,singleton_subset_iff.mpr haA,
      by simp [step_ne out haA],dblStamp_iff.mpr ⟨by simp,?_⟩⟩
    simp [step]
    abel
  rw [single_type_match board hbA haA h (card_singleton _)]
  simp [rowType,Ne.symm no]

lemma has_following (board : Board A) (hb : b ∈ domain A c)
    (big : 2 ≤ degree A c b) (exists_match : matchType A b (step c b) ≠ -1) :
    step c b ∈ domain A c := by
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  have hm : ∃ t : ℕ, matchType A b (step c b) = t := by
    rcases match_cases A b (step c b) with h | h | h | h
    · exact (exists_match h).elim
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨t,mt⟩ := hm
  obtain ⟨⟨P,Q⟩,hp⟩ := full_if_matchType board.valid hb ha mt
  obtain ⟨h,_,r⟩ := mem_fullAt.mp hp
  change FullRow A b (step c b) P Q at h
  have one : P.card = 1 := r
  have one' := h.balanced.symm.trans one
  have qa : step c b ∈ Q := by
    by_contra e
    have bound := card_le_card (full_forces board.valid h e)
    unfold degree at big
    omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp one
  obtain ⟨a,rfl⟩ := card_eq_one.mp one'
  obtain rfl := mem_singleton.mp qa
  have u := type_one_follow h
  rw [center_step] at u
  exact mem_domain.mpr ⟨ha, u.symm ▸ h.pos (mem_singleton_self x)⟩

lemma type_by_start (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) :
    matchType A b (step c b) = if b ∈ starts A c then 1 else -1 := by
  split_ifs with h
  · exact following_match board hb ab big (mem_starts.mp h).2
  · exact Classical.byContradiction fun e => h (mem_starts.mpr ⟨hb,has_following board hb big e⟩)

lemma endpoint_of_end (board : Board A) (ne : step c b ≠ b)
    (h : b ∈ ends A c) (row : FullRow A b (step c b) P Q) : step c b ∈ Q := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨hz,hb⟩ := mem_starts.mp hz
  obtain ⟨bA,aA⟩ := mem_domain.mp hb
  have bq := row.out_b (unique_of_valid board.valid) bA aA
  by_contra e
  refine impossible_twice board.valid (mem_domain.mp hz).1
    (((Supported.of_sub row.neg).cons bA).cons aA) ?_ (Supported.of_sub row.pos) ?_ ?_
  · simp [Multiset.nodup_cons,ne,e,bq,Q.nodup]
  · simp only [Multiset.card_cons, ← Finset.card_def,row.balanced]
  · have eq := row.eq
    rw [Multiset.sum_cons,Multiset.sum_cons]
    unfold step at *
    linear_combination -eq

lemma no_proper_end (board : Board A) (ne : step c b ≠ b)
    (h : b ∈ ends A c) : properHigh A b (step c b) = 0 := by
  apply sum_eq_zero
  intro i hi
  have q := endpoint_of_end board ne h (mem_higher.mp hi).1
  have k : rowType b (step c b) i.1 i.2 ≠ 0 := by
    unfold rowType; rw [ite_eq_left q]; omega
  simp [k]

end
end FormalSteps
end

section
-- FormalSteps.Degree
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable {m : ℤ} {j : ℕ}

def around (A : Finset (ZMod M)) (c b : ZMod M) :=
  ((domain A c).erase b).erase (step c b)

lemma mem_around : z ∈ around A c b ↔ z ≠ step c b ∧ z ≠ b ∧ z ∈ domain A c := by
  rw [around,mem_erase,mem_erase]

lemma degree_around (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b) :
    degree A c b = ((around A c b).filter (fun z => step c z ≠ b)).card := by
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  rw [degree,helper_card board hb (mem_erase.mpr ⟨ab,ha⟩),otherInputs,others,center_step]
  rfl

lemma degree_predecessor (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (no2 : step c (step c b) ≠ b) :
    degree A c b + (if b ∈ ends A c then 1 else 0) = (around A c b).card := by
  rw [degree_around board hb ab]
  split_ifs with pred
  · obtain ⟨z,hz,eq⟩ := mem_image.mp pred
    have zd := (mem_starts.mp hz).1
    have mem : z ∈ around A c b := mem_around.mpr
      ⟨fun h => no2 (h ▸ eq),fun h => ab (h ▸ eq),zd⟩
    have e : (around A c b).filter (fun z => step c z ≠ b) = (around A c b).erase z := by
      ext x
      rw [mem_filter,mem_erase]
      exact ⟨fun h => ⟨fun k => h.2 (k.symm ▸ eq),h.1⟩,fun h => ⟨h.2,fun k =>
        h.1 (step_inj board (domain_sub A c (mem_around.mp h.2).2.2)
          (domain_sub A c zd) (k.trans eq.symm))⟩⟩
    rw [e,card_erase_add_one mem]
  · rw [add_zero,filter_true_of_mem]
    intro x hx ex
    exact pred (mem_image.mpr ⟨x,mem_starts.mpr ⟨(mem_around.mp hx).2.2,ex.symm ▸ hb⟩,ex⟩)

def skipped (A : Finset (ZMod M)) (c b : ZMod M) :=
  1 + (if b ∈ starts A c then 1 else 0) + (if b ∈ ends A c then 1 else 0)

lemma degree_skipped (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (no2 : step c (step c b) ≠ b) :
    degree A c b + skipped A c b = (domain A c).card := by
  have p := degree_predecessor board hb ab no2
  have q := card_erase_add_one hb
  unfold around at p
  unfold skipped
  by_cases h : b ∈ starts A c
  · rw [ite_eq_left h]
    have := card_erase_add_one (mem_erase.mpr ⟨ab,(mem_starts.mp h).2⟩)
    omega
  · rw [ite_eq_right h]
    have ne : step c b ∉ (domain A c).erase b := fun u =>
      h (mem_starts.mpr ⟨hb,(mem_erase.mp u).2⟩)
    rw [erase_eq_of_notMem ne] at p
    omega

def sectionAt (A : Finset (ZMod M)) (c : ZMod M) (m : ℤ) (j : ℕ) :=
  (domain A c).filter fun b => step c b ≠ b ∧ matchType A b (step c b) = m ∧ degree A c b = j

lemma mem_section : b ∈ sectionAt A c m j ↔ b ∈ domain A c ∧ step c b ≠ b ∧
    matchType A b (step c b) = m ∧ degree A c b = j := mem_filter

lemma degree_at (board : Board A) (big : 2 ≤ j) :
    b ∈ sectionAt A c m j ↔ b ∈ domain A c ∧
      (if b ∈ starts A c then (1:ℤ) else -1) = m ∧ j + skipped A c b = (domain A c).card := by
  rw [mem_section]
  constructor
  · rintro ⟨hb,ab,mtype,rfl⟩
    exact ⟨hb,(type_by_start board hb ab big).symm.trans mtype,
      degree_skipped board hb ab (degree_not_two board hb ab big)⟩
  rintro ⟨hb,t,eq⟩
  have size : 3 ≤ (domain A c).card := by unfold skipped at eq; omega
  have ab := step_ne (center_outside board (by omega : 2 ≤ (domain A c).card)) (domain_sub A c hb)
  have no2 : step c (step c b) ≠ b := by
    intro e
    have hs : b ∈ starts A c := mem_starts.mpr
      ⟨hb,mem_domain.mpr ⟨(mem_domain.mp hb).2,by rw [e]; exact domain_sub A c hb⟩⟩
    rw [skipped,ite_eq_left hs] at eq
    exact no_two board (by omega) hb e
  have k := degree_skipped board hb ab no2
  exact ⟨hb,ab,(type_by_start board hb ab (by omega)).trans t,by omega⟩

end
end FormalSteps
end

section
-- FormalSteps.Shapes
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

def initial (A : Finset (ZMod M)) (c : ZMod M) := starts A c \ ends A c
def finalStep (A : Finset (ZMod M)) (c : ZMod M) := ends A c \ starts A c
def middle (A : Finset (ZMod M)) (c : ZMod M) := starts A c ∩ ends A c

lemma initial_final (board : Board A) (c : ZMod M) :
    (initial A c).card = (finalStep A c).card := by
  have p := card_sdiff_add_card_inter (starts A c) (ends A c)
  have q := card_sdiff_add_card_inter (ends A c) (starts A c)
  rw [inter_comm,ends_card board] at q
  unfold initial finalStep
  omega

lemma initial_middle (A : Finset (ZMod M)) (c : ZMod M) :
    (initial A c).card + (middle A c).card = (starts A c).card :=
  card_sdiff_add_card_inter _ _

lemma decomposition (board : Board A) (c : ZMod M) :
    (isolated A c).card + 2*(initial A c).card + (middle A c).card = (domain A c).card := by
  have sub : starts A c ∪ ends A c ⊆ domain A c := by
    rw [ends_eq]
    exact union_subset (filter_subset ..) inter_subset_left
  have h := card_sdiff_add_card_eq_card sub
  have u := card_union_add_card_inter (starts A c) (ends A c)
  rw [ends_card board] at u
  have k := initial_middle A c
  unfold initial middle at *
  unfold isolated
  omega

lemma mem_middle : b ∈ middle A c ↔ b ∈ starts A c ∧ b ∈ ends A c := mem_inter
lemma mem_initial : b ∈ initial A c ↔ b ∈ starts A c ∧ b ∉ ends A c := mem_sdiff
lemma mem_final : b ∈ finalStep A c ↔ b ∈ ends A c ∧ b ∉ starts A c := mem_sdiff
lemma mem_isolated : b ∈ isolated A c ↔ b ∈ domain A c ∧ b ∉ starts A c ∧ b ∉ ends A c := by
  rw [isolated,mem_sdiff,mem_union,not_or]

lemma mem_triangle : b ∈ triangles A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c ∧
    step c (step c b) ∈ domain A c ∧ step c (step c (step c b)) = b ∧ step c b ≠ b :=
  mem_filter

lemma middle_eq (board : Board A) (noFour : NoFour A) (size : 4 ≤ (domain A c).card) :
    middle A c = triangles A c := by
  ext b
  rw [mem_middle,mem_triangle]
  constructor
  · rintro ⟨hb,he⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hb'⟩ := mem_starts.mp hx
    have ha := (mem_starts.mp hb).2
    have e := noFour.return_third board size hx hb' ha
    exact ⟨hb',ha,e.symm ▸ hx,congrArg (step c) e,
      step_ne (center_outside board (by omega : 2 ≤ (domain A c).card)) (domain_sub A c hb')⟩
  · rintro ⟨hb,ha,hx,e,_⟩
    exact ⟨mem_starts.mpr ⟨hb,ha⟩,mem_image.mpr
      ⟨_,mem_starts.mpr ⟨hx,by rw [e]; exact hb⟩,e⟩⟩

lemma middle_empty (board : Board A) (noFour : NoFour A) (size : 6 ≤ (domain A c).card) :
    middle A c = ∅ :=
  disjoint_iff_inter_eq_empty.mp (short_at_six board noFour size).disjoint

lemma starts_sub (A : Finset (ZMod M)) (c : ZMod M) : starts A c ⊆ domain A c := filter_subset ..
lemma ends_sub (A : Finset (ZMod M)) (c : ZMod M) : ends A c ⊆ domain A c := by
  rw [ends_eq]; exact inter_subset_left

def atSize (A : Finset (ZMod M)) (c : ZMod M) (r : ℕ) (S : Finset (ZMod M)) :=
  if (domain A c).card = r then S else ∅

lemma mem_atSize {r : ℕ} : b ∈ atSize A c r S ↔ (domain A c).card = r ∧ b ∈ S := by
  unfold atSize; split <;> simp_all

variable {j : ℕ}

lemma section_unmatched (board : Board A) (c : ZMod M) (big : 2 ≤ j) :
    sectionAt A c (-1) j = atSize A c (j+1) (isolated A c) ∪ atSize A c (j+2) (finalStep A c) := by
  ext b
  rw [degree_at board big,mem_union,mem_atSize,mem_atSize,mem_isolated,mem_final]
  have e : b ∈ ends A c → b ∈ domain A c := fun h => ends_sub A c h
  by_cases p : b ∈ starts A c <;> by_cases q : b ∈ ends A c <;>
    simp [skipped,p,q] <;> tauto

lemma section_matched (board : Board A) (c : ZMod M) (big : 2 ≤ j) :
    sectionAt A c 1 j = atSize A c (j+2) (initial A c) ∪ atSize A c (j+3) (middle A c) := by
  ext b
  rw [degree_at board big,mem_union,mem_atSize,mem_atSize,mem_initial,mem_middle]
  have e : b ∈ starts A c → b ∈ domain A c := fun h => starts_sub A c h
  by_cases p : b ∈ starts A c <;> by_cases q : b ∈ ends A c <;>
    simp [skipped,p,q] <;> tauto

end
end FormalSteps
end

section
-- FormalSteps.Reindex
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable {m : ℤ} {j : ℕ}

lemma active_weight (A : Finset (ZMod M)) (m : ℤ) (pos : 1 ≤ j)
    (F : ZMod M → ZMod M → ℝ) (sym : ∀ b a, F b a = F a b) :
    (∑ p ∈ classPairs A m j, F p.1 p.2) =
      2 * ∑ p ∈ (classPairs A m j).filter (active A), F p.1 p.2 := by
  rw [← sum_filter_add_sum_filter_not (classPairs A m j) (active A),two_mul]
  congr 1
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => sym _ _)
  · intro p hp
    obtain ⟨hp,u⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨class_swap hp,(active_xor (class_tag_eq hp).2 (by omega)).mpr u⟩
  · intro p hp
    obtain ⟨hp,u⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨class_swap hp,fun h => (active_xor (class_tag_eq hp).2 (by omega)).mp h u⟩

lemma section_fiber (board : Board A) (c : ZMod M) (m : ℤ) (big : 2 ≤ j)
    (F : ZMod M → ZMod M → ℝ) :
    (∑ p ∈ ((classPairs A m j).filter (active A)).filter
        (fun p => center p.1 p.2 = c), F p.1 p.2) =
      ∑ b ∈ sectionAt A c m j, F b (step c b) := by
  refine sum_bij' (fun p _ => p.1) (fun b _ => (b,step c b)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · intro p hp
    obtain ⟨hf,rfl⟩ := mem_filter.mp hp
    obtain ⟨hc,act⟩ := mem_filter.mp hf
    obtain ⟨hb,ha,_⟩ := mem_classPairs.mp hc
    obtain ⟨ab,ha⟩ := mem_erase.mp ha
    rw [mem_section,degree,step_center]
    exact ⟨domain_input hb ha,ab,(class_tag_eq hc).1,many_active hc (by omega) act⟩
  · intro b hb
    obtain ⟨hb,ne,mtype,d⟩ := mem_section.mp hb
    obtain ⟨hb,ha⟩ := mem_domain.mp hb
    have act : active A (b,step c b) := card_pos.mp (show 0 < degree A c b by omega)
    have tag : classTag A b (step c b) = (m,(j:ℤ)) := by
      unfold degree at d
      rw [classTag,mtype,high_tag board (by omega),d]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_classPairs.mpr
      ⟨hb,mem_erase.mpr ⟨ne,ha⟩,tag⟩,act⟩,center_step ..⟩
  · intro p hp
    rw [← (mem_filter.mp hp).2,step_center]
  · intro p hp
    rw [← (mem_filter.mp hp).2,step_center]

variable [NeZero M]

lemma by_center (board : Board A) (size : 2 ≤ A.card) (m : ℤ) (big : 2 ≤ j)
    (F : ZMod M → ZMod M → ℝ) (sym : ∀ b a, F b a = F a b) :
    (pairs A.card : ℝ) * classAvg A m j F =
      ∑ c : ZMod M, ∑ b ∈ sectionAt A c m j, F b (step c b) := by
  rw [classAvg,active_weight A m (by omega : 1 ≤ j) F sym]
  have pos := pairs_positive size
  have g : (∑ p ∈ (classPairs A m j).filter (active A), F p.1 p.2) =
      ∑ c : ZMod M, ∑ b ∈ sectionAt A c m j, F b (step c b) := by
    rw [← Finset.sum_fiberwise _ (fun p : Pair M => center p.1 p.2)]
    exact sum_congr rfl fun c _ => section_fiber board c m big F
  rw [g]
  field_simp

lemma count_by_center (board : Board A) (size : 2 ≤ A.card) (m : ℤ) (big : 2 ≤ j) :
    (pairs A.card : ℝ) * frac (profile A) m j =
      ∑ c : ZMod M, ((sectionAt A c m j).card : ℝ) := by
  have g := by_center board size m big (fun _ _ => 1) (fun _ _ => rfl)
  rw [avg_const] at g
  simpa using g

end
end FormalSteps
end

section
-- FormalSteps.Triangle
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

lemma closed_starts (board : Board A) (sub : S ⊆ domain A c) (size : S.card = 3)
    (sum : S.val.sum = S.card • c) (closed : S.image (step c) = S) :
    starts A c = S ∧ ends A c = S := by
  have within : ∀ y ∈ S, step c y ∈ S := by
    intro y hy
    rw [← closed]
    exact mem_image_of_mem _ hy
  have rev (y : ZMod M) (hy : y ∈ A) (f : step c y ∈ S) : y ∈ S := by
    rw [← closed] at f
    obtain ⟨x,hx,e⟩ := mem_image.mp f
    exact step_inj board (domain_sub A c (sub hx)) hy e ▸ hx
  have same : starts A c = S := by
    refine Subset.antisymm ?_ (fun y hy => mem_starts.mpr ⟨sub hy,sub (within y hy)⟩)
    intro x hx
    by_contra miss
    obtain ⟨xd,yd⟩ := mem_starts.mp hx
    have out : step c (step c x) ∈ A\S :=
      mem_sdiff.mpr ⟨(mem_domain.mp yd).2,fun e => miss (rev _ (domain_sub A c xd)
        (rev _ (domain_sub A c yd) e))⟩
    have h := (cap_start hx).more (Supported.of_sub (show A\S ⊆ A from sdiff_subset))
      (Multiset.singleton_le.mpr out)
    exact impossible_deletion board.valid (sub.trans (domain_sub A c))
      (card_pos.mp (by omega)) sum (by rwa [size])
  exact ⟨same,by rw [ends,same,closed]⟩

lemma triangle_closed (board : Board A) (size : 4 ≤ (domain A c).card)
    (tri : (triangles A c).Nonempty) :
    (starts A c).card = 3 ∧ ends A c = starts A c := by
  obtain ⟨b,hb⟩ := tri
  obtain ⟨hb,ha,hd,e,ab⟩ := mem_triangle.mp hb
  have out := center_outside board (by omega : 2 ≤ (domain A c).card)
  have ba := Ne.symm ab
  have bd := Ne.symm (no_two board size hb)
  have ad := Ne.symm (step_ne out (domain_sub A c ha))
  let S := ({b,step c b,step c (step c b)} : Finset _)
  have sub : S ⊆ domain A c := insert_subset hb (insert_subset ha (singleton_subset_iff.mpr hd))
  have k : S.card = 3 := by simp [S,ba,bd,ad]
  have sum : S.val.sum = S.card • c := by
    rw [k,val_sum_id,nsmul_eq_mul]
    simpa [S,ba,bd,ad] using three_sum e
  have closed : S.image (step c) = S := by
    ext x; simp [S,e]; tauto
  obtain ⟨eq,eq'⟩ := closed_starts board sub k sum closed
  exact ⟨eq ▸ k,eq'.trans eq.symm⟩

lemma middle_structure (board : Board A) (noFour : NoFour A)
    (size : 4 ≤ (domain A c).card) (some : (middle A c).Nonempty) :
    (middle A c).card = 3 ∧ starts A c = triangles A c ∧ (initial A c).card = 0 := by
  have ht := middle_eq board noFour size
  obtain ⟨len,eq⟩ := triangle_closed board size (ht ▸ some)
  have e : middle A c = starts A c := by simp [middle,eq]
  exact ⟨e.symm ▸ len,e.symm.trans ht,by simp [initial,eq]⟩

lemma triangle_estimate (board : Board A) (noFour : NoFour A)
    (size : (domain A c).card = 5) :
    2 * (middle A c).card ≤ 3 * (isolated A c).card := by
  by_cases some : (middle A c).Nonempty
  · obtain ⟨p,_,q⟩ := middle_structure board noFour (by omega) some
    have := decomposition board c
    omega
  · simp [not_nonempty_iff_eq_empty.mp some]

lemma triangle_necessary (board : Board A) (noFour : NoFour A)
    (size : (domain A c).card = 5) (small : A.card ≤ 7) :
    (middle A c).card = 3 ∧ (initial A c).card = 0 ∧ (isolated A c).card = 2 := by
  have a := occupancy board c
  have b := decomposition board c
  have d := initial_middle A c
  have some := card_pos.mp (by omega : 0 < (middle A c).card)
  obtain ⟨p,_,q⟩ := middle_structure board noFour (by omega) some
  omega

end
end FormalSteps
end

section
-- FormalSteps.Frequencies
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {r j : ℕ}

def amount (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) : ℝ :=
  ∑ c : ZMod M, ((atSize A c r (F c)).card:ℝ)

abbrev isolatedCount (A : Finset (ZMod M)) := amount A (isolated A)
abbrev pathCount (A : Finset (ZMod M)) := amount A (initial A)
abbrev middleCount (A : Finset (ZMod M)) := amount A (middle A)

lemma amount_nonnegative (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) :
    0 ≤ amount A F r := sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma amount_above (six : SixBound A) (F : ZMod M → Finset (ZMod M)) (hi : 6 < r) :
    amount A F r = 0 := by
  apply sum_eq_zero
  intro c _
  have := six c
  simp [atSize,show (domain A c).card ≠ r by omega]

lemma no_middle (board : Board A) (noFour : NoFour A) (big : 6 ≤ r) :
    middleCount A r = 0 := by
  apply sum_eq_zero
  intro c _
  unfold atSize
  split_ifs with h
  · rw [middle_empty board noFour (by omega),card_empty,Nat.cast_zero]
  · simp

lemma unmatched_count (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * unmatched (profile A) j =
      isolatedCount A (j+1) + pathCount A (j+2) := by
  rw [unmatched,count_by_center board size _ big,isolatedCount,pathCount,amount,amount,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [section_unmatched board c big]
  by_cases e : (domain A c).card = j+2
  · simp [atSize,e,initial_final board]
  · simp [atSize,e]

lemma matched_count (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j =
      pathCount A (j+2) + middleCount A (j+3) := by
  rw [singleMatch,count_by_center board size _ big,pathCount,middleCount,amount,amount,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [section_matched board c big]
  by_cases e : (domain A c).card = j+3
  · simp [atSize,e]
  · simp [atSize,e]

lemma triangle_count (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * profile A .tri = middleCount A 5 := by
  have pos := pairs_positive size
  change _ * triFreq A = _
  rw [triFreq,mul_div_cancel₀ _ pos.ne']
  apply sum_congr rfl
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,ite_eq_left h,ite_eq_left h,middle_eq board noFour (by omega)]
  · simp [h,atSize]

lemma matched_count' (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j =
      pathCount A (j+2) + (pairs A.card:ℝ) * (if j = 2 then profile A .tri else 0) := by
  rw [matched_count board size big]
  by_cases eq : j = 2
  · rw [ite_eq_left eq,eq,triangle_count board noFour size]
  · rw [ite_eq_right eq,mul_zero,no_middle board noFour (by omega)]

lemma total_triangles (board : Board A) (noFour : NoFour A) :
    2 * middleCount A 5 ≤ 3 * isolatedCount A 5 := by
  rw [middleCount,isolatedCount,amount,amount,mul_sum,mul_sum]
  apply sum_le_sum
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,atSize,ite_eq_left h,ite_eq_left h]
    exact_mod_cast triangle_estimate board noFour h
  · simp [h,atSize]

end
end FormalSteps
end

section
-- FormalSteps.Proper
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {j : ℕ}

lemma isolated_weight (board : Board A) (c : ZMod M) (big : 2 ≤ j) :
    (2:ℝ)^(j+2) * (∑ b ∈ sectionAt A c (-1) j, properHigh A b (step c b)) ≤
      ((atSize A c (j+1) (isolated A c)).card:ℝ) := by
  by_cases e : (domain A c).card = j+1
  · have eq : sectionAt A c (-1) j = atSize A c (j+1) (isolated A c) := by
      rw [section_unmatched board c big]; simp [atSize,e]
    rw [← eq,mul_sum]
    calc
      _ ≤ ∑ _b ∈ sectionAt A c (-1) j, (1:ℝ) := by
        apply sum_le_sum
        intro b hb
        obtain ⟨_,_,_,d⟩ := mem_section.mp hb
        have k := (pointwise_proper board (b:=b) (a:=step c b) (j:=(j:ℤ))
          (by simpa using d) (by omega)).1
        rw [helperLimit,ite_eq_right (by omega),Int.toNat_natCast] at k
        exact (mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by field_simp)
      _ = _ := by simp
  · have zero (b : ZMod M) (hb : b ∈ sectionAt A c (-1) j) : properHigh A b (step c b) = 0 := by
      have q := (mem_section.mp hb).2.1
      rw [section_unmatched board c big,mem_union,mem_atSize,mem_atSize] at hb
      exact no_proper_end board q (mem_final.mp (hb.resolve_left (fun u => e u.1)).2).1
    rw [sum_eq_zero zero,mul_zero]
    positivity

lemma scaled_proper (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (2:ℝ)^(j+2) * ((pairs A.card:ℝ) * properPart A.card (profile A) (-1) j) ≤
      isolatedCount A (j+1) := by
  rw [proper_identity board,by_center board size (-1) big _ (properHigh_swap A),mul_sum]
  exact sum_le_sum fun c _ => isolated_weight board c big

theorem last (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    2^(j+2)*properPart A.card (profile A) (-1) j ≤
      unmatched (profile A) j - singleMatch (profile A) j + (if j = 2 then profile A .tri else 0) := by
  apply le_of_mul_le_mul_left _ (pairs_positive size)
  rw [mul_add,mul_sub,unmatched_count board size big,matched_count' board noFour size big]
  linarith only [scaled_proper board size big]

theorem triangle (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    profile A .tri ≤ singleMatch (profile A) 2 := by
  apply le_of_mul_le_mul_left _ (pairs_positive size)
  have e := matched_count' board noFour size (show 2 ≤ 2 from le_rfl)
  norm_num at e
  rw [e]
  exact le_add_of_nonneg_left (amount_nonnegative ..)

theorem tri_unit (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    inUnit (profile A .tri) := by
  refine ⟨?_,(triangle board noFour size).trans (classP_unit A 1 2).2⟩
  apply nonneg_of_mul_nonneg_right _ (pairs_positive size)
  rw [triangle_count board noFour size]
  exact amount_nonnegative ..

lemma isolated_at (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 3 ≤ j) :
    (pairs A.card:ℝ) * (unmatched (profile A) j - singleMatch (profile A) j) =
      isolatedCount A (j+1) := by
  have two : 2 ≤ j := by omega
  rw [mul_sub,unmatched_count board size two,matched_count' board noFour size two,ite_eq_right (by omega)]
  ring

theorem isolated_estimate (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    2*profile A .tri ≤ 3*(unmatched (profile A) 4-singleMatch (profile A) 4) := by
  apply le_of_mul_le_mul_left _ (pairs_positive size)
  have e := isolated_at board noFour size (by decide : 3 ≤ 4)
  norm_num at e
  rw [mul_left_comm,mul_left_comm _ 3,triangle_count board noFour size,e]
  exact total_triangles board noFour

end
end FormalSteps
end

section
-- FormalSteps.Equations
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {j r : ℕ}

abbrev inputs (A : Finset (ZMod M)) := amount A (domain A)

lemma input_count (board : Board A) (r : ℕ) :
    inputs A r = isolatedCount A r + 2 * pathCount A r + middleCount A r := by
  unfold inputs isolatedCount pathCount middleCount amount
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases e : (domain A c).card = r
  · simp only [atSize,ite_eq_left e]
    exact_mod_cast (decomposition board c).symm
  · simp [atSize,e]

lemma count_paths (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card)
    (big : 3 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j = pathCount A (j+2) := by
  rw [matched_count' board noFour size (by omega : 2 ≤ j),ite_eq_right (by omega),mul_zero,add_zero]

lemma exact_five (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I5 (profile A) = inputs A 5 := by
  have i := isolated_at board noFour size (by decide : 3 ≤ 4)
  have p := count_paths board noFour size (by decide : 3 ≤ 3)
  norm_num at i p
  rw [I5,input_count board,mul_add,mul_add,mul_left_comm _ 2,i,p,triangle_count board noFour size]

lemma exact_six (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I6 (profile A) = inputs A 6 := by
  have i := unmatched_count board size (by decide : 2 ≤ 5)
  have p := count_paths board noFour size (by decide : 3 ≤ 4)
  norm_num at i p
  rw [pathCount,amount_above six _ (by decide),add_zero] at i
  rw [I6,input_count board,mul_add,mul_left_comm _ 2,i,p,no_middle board noFour le_rfl,add_zero]

lemma partial_four (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I4' (profile A) = isolatedCount A 4 + 2 * pathCount A 4 := by
  have i := isolated_at board noFour size (by decide : 3 ≤ 3)
  have p := matched_count' board noFour size (by decide : 2 ≤ 2)
  norm_num at i p
  rw [I4',mul_add,mul_left_comm _ 2,i,mul_sub,p,add_sub_cancel_right]

lemma four_le (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I4' (profile A) ≤ inputs A 4 := by
  rw [partial_four board noFour size,input_count board]
  exact le_add_of_nonneg_right (amount_nonnegative ..)

lemma small_path (board : Board A) (noFour : NoFour A) (small : A.card ≤ 7) :
    pathCount A 5 = 0 := by
  apply sum_eq_zero
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,ite_eq_left h,(triangle_necessary board noFour h small).2.1,Nat.cast_zero]
  · simp [h,atSize]

lemma small_triangle (board : Board A) (noFour : NoFour A) (small : A.card ≤ 7) :
    3 * isolatedCount A 5 = 2 * middleCount A 5 := by
  rw [isolatedCount,middleCount,amount,amount,mul_sum,mul_sum]
  apply sum_congr rfl
  intro c _
  by_cases h : (domain A c).card = 5
  · obtain ⟨p,_,q⟩ := triangle_necessary board noFour h small
    rw [atSize,atSize,ite_eq_left h,ite_eq_left h,p,q]
    norm_num
  · simp [h,atSize]

theorem small_equality (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (small : A.card ≤ 7) :
    3*(unmatched (profile A) 4-singleMatch (profile A) 4) - 2*profile A .tri +
      singleMatch (profile A) 3 = 0 := by
  have i := isolated_at board noFour size (by decide : 3 ≤ 4)
  have p := count_paths board noFour size (by decide : 3 ≤ 3)
  norm_num at i p
  apply mul_left_cancel₀ (pairs_positive size).ne'
  rw [mul_add,mul_sub,mul_left_comm _ 3,mul_left_comm _ 2,i,p,triangle_count board noFour size,
    small_path board noFour small,small_triangle board noFour small]
  ring

end
end FormalSteps
end

section
-- FormalSteps.Weight
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

def paid (x : Var → ℝ) :=
  ∑ c ∈ classes.toFinset, if 3 ≤ c.2 then frac x c.1 c.2
    else if c.2 = 2 then frac x c.1 c.2 / 3 else 0

lemma paid_expansion (x : Var → ℝ) :
    paid x = (unmatched x 2 + singleMatch x 2)/3 +
      unmatched x 3 + singleMatch x 3 + unmatched x 4 + singleMatch x 4 + unmatched x 5 := by
  rw [paid,List.sum_toFinset _ (show classes.Nodup by decide)]
  norm_num [classes,unmatched,singleMatch]
  ring

variable [NeZero M]

lemma match_two_counts (board : Board A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * singleMatch (profile A) 2 = pathCount A 4 + middleCount A 5 := by
  have p := matched_count board size (show 2 ≤ 2 from le_rfl)
  norm_num at p
  exact p

lemma unmatch_two_counts (board : Board A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * unmatched (profile A) 2 = isolatedCount A 3 + pathCount A 4 := by
  have p := unmatched_count board size (show 2 ≤ 2 from le_rfl)
  norm_num at p
  exact p

lemma paid_bound (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * paid (profile A) ≤ inputs A 3/3 + inputs A 4 + inputs A 5 + inputs A 6 := by
  have v3 := unmatched_count board size (by decide : 2 ≤ 3)
  have v4 := unmatched_count board size (by decide : 2 ≤ 4)
  have v5 := unmatched_count board size (by decide : 2 ≤ 5)
  have b3 := count_paths board noFour size (by decide : 3 ≤ 3)
  have b4 := count_paths board noFour size (by decide : 3 ≤ 4)
  norm_num at v3 v4 v5 b3 b4
  rw [pathCount,amount_above six _ (by decide),add_zero] at v5
  rw [paid_expansion,input_count board 3,input_count board 4,input_count board 5,input_count board 6]
  have np (r : ℕ) : 0 ≤ pathCount A r := amount_nonnegative ..
  have nm (r : ℕ) : 0 ≤ middleCount A r := amount_nonnegative ..
  linarith only [v3,v4,v5,b3,b4,match_two_counts board size,unmatch_two_counts board size,
    np 3,np 4,nm 3,nm 4,nm 5,nm 6]

lemma paid_single (x : Var → ℝ) (nn : ∀ m j, 0 ≤ frac x m j) : unmatched x 2 ≤ 3*paid x := by
  rw [paid_expansion,unmatched]
  unfold unmatched singleMatch
  linarith only [nn 1 2, nn (-1) 3,nn (-1) 4,nn (-1) 5,nn 1 3,nn 1 4]

end
end FormalSteps
end

section
-- FormalSteps.Packing
namespace FormalSteps
open Finset FormalExchange
open Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d : ZMod M} {r : ℕ}

def heads (A : Finset (ZMod M)) (r : ℕ) :=
  Finset.univ.filter fun c => (domain A c).card = r

structure Packing (A : Finset (ZMod M)) : Prop where
  incidence : ∀ b, (Finset.univ.filter (fun c =>
    b ∈ domain A c ∧ 3 ≤ (domain A c).card)).card ≤ 3
  separation : ∀ {c d}, c ≠ d → 4 ≤ (domain A c).card → 3 ≤ (domain A d).card →
    Disjoint (domain A c) (domain A d)

lemma mem_heads : c ∈ heads A r ↔ (domain A c).card = r := by simp [heads]

lemma sum_heads (A : Finset (ZMod M)) (r : ℕ) :
    ∑ c ∈ heads A r, (domain A c).card = r * (heads A r).card := by
  rw [sum_congr rfl (fun _ hc => mem_heads.mp hc),sum_const,smul_eq_mul,Nat.mul_comm]

lemma disjoint_heads (A : Finset (ZMod M)) {r t : ℕ} (diff : r ≠ t) :
    Disjoint (heads A r) (heads A t) :=
  disjoint_left.mpr fun _ hr ht => diff ((mem_heads.mp hr).symm.trans (mem_heads.mp ht))

lemma Packing.occupied (p : Packing A) {S : Finset (ZMod M)}
    (big : ∀ c ∈ S, 4 ≤ (domain A c).card) :
    (S.biUnion (domain A)).card = ∑ c ∈ S, (domain A c).card := by
  apply card_biUnion
  intro c hc d hd ne
  exact p.separation ne (big c hc) (le_trans (by decide : 3 ≤ 4) (big d hd))

omit [NeZero M] in
lemma domains_subset (A S : Finset (ZMod M)) : S.biUnion (domain A) ⊆ A := by
  intro x hx
  obtain ⟨_,_,hx⟩ := mem_biUnion.mp hx
  exact (mem_domain.mp hx).1

lemma Packing.budget (p : Packing A) {S : Finset (ZMod M)}
    (big : ∀ c ∈ S, 4 ≤ (domain A c).card) : ∑ c ∈ S, (domain A c).card ≤ A.card := by
  rw [← p.occupied big]
  exact card_le_card (domains_subset A S)

theorem Packing.limit (p : Packing A) {r : ℕ} (big : 4 ≤ r) : (heads A r).card ≤ A.card/r := by
  have bound := p.budget (S:=heads A r) (fun _ hc => big.trans_eq (mem_heads.mp hc).symm)
  rw [sum_heads,Nat.mul_comm] at bound
  exact (Nat.le_div_iff_mul_le (by omega)).mpr bound

theorem Packing.joint (p : Packing A) : (heads A 5).card + (heads A 6).card ≤ A.card/5 := by
  have bound := p.budget (S:=heads A 5 ∪ heads A 6) (by
    intro c hc
    rw [mem_union,mem_heads,mem_heads] at hc
    omega)
  rw [sum_union (disjoint_heads A (by decide)),sum_heads,sum_heads] at bound
  omega

lemma Packing.threes (p : Packing A) {S : Finset (ZMod M)}
    (sub : ∀ c ∈ heads A 3, domain A c ⊆ S) : (heads A 3).card ≤ S.card := by
  have count (c : ZMod M) (hc : c ∈ heads A 3) :
      ∑ b ∈ S, (if b ∈ domain A c then 1 else 0 : ℕ) = (domain A c).card := by
    have e : S.filter (fun b => b ∈ domain A c) = domain A c := by
      ext b
      rw [mem_filter]
      exact ⟨And.right,fun hb => ⟨sub c hc hb,hb⟩⟩
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]
  have atMost (b : ZMod M) (_ : b ∈ S) :
      ∑ c ∈ heads A 3, (if b ∈ domain A c then 1 else 0 : ℕ) ≤ 3 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    apply le_trans _ (p.incidence b)
    apply card_le_card
    intro c hc
    obtain ⟨hc,bc⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_univ _,bc,(mem_heads.mp hc).ge⟩
  have bound := sum_le_sum atMost
  rw [sum_comm,sum_congr rfl count,sum_heads,sum_const,smul_eq_mul] at bound
  omega

theorem Packing.weight (p : Packing A) (six : SixBound A) :
    (heads A 3).card + 4*(heads A 4).card + 5*(heads A 5).card + 6*(heads A 6).card ≤ A.card := by
  let S := (Finset.univ : Finset (ZMod M)).filter fun c => 4 ≤ (domain A c).card
  have big (c : ZMod M) (hc : c ∈ S) := (mem_filter.mp hc).2
  have rest : (heads A 3).card ≤ (A \ S.biUnion (domain A)).card := by
    apply p.threes
    intro c hc b hb
    refine mem_sdiff.mpr ⟨(mem_domain.mp hb).1,?_⟩
    intro used
    obtain ⟨d,hd,bd⟩ := mem_biUnion.mp used
    have three := mem_heads.mp hc
    have four := big d hd
    have ne : d ≠ c := by rintro rfl; omega
    exact disjoint_left.mp (p.separation ne four three.ge) bd hb
  have parts : S = heads A 4 ∪ (heads A 5 ∪ heads A 6) := by
    ext c
    simp only [S,mem_filter,mem_univ,true_and,mem_union,mem_heads]
    have := six c
    omega
  have dj : Disjoint (heads A 4) (heads A 5 ∪ heads A 6) :=
    disjoint_union_right.mpr ⟨disjoint_heads _ (by decide),disjoint_heads _ (by decide)⟩
  have split := card_sdiff_add_card_eq_card (domains_subset A S)
  rw [p.occupied big] at split
  have total : ∑ c ∈ S, (domain A c).card =
      4*(heads A 4).card + (5*(heads A 5).card + 6*(heads A 6).card) := by
    rw [parts,sum_union dj,sum_union (disjoint_heads A (by decide)),sum_heads,sum_heads,sum_heads]
  omega

omit [NeZero M] in
lemma shared_inputs (board : Board A) (ne : c ≠ d) :
    (domain A c ∩ domain A d).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xc,xd⟩ := mem_inter.mp hx
  obtain ⟨yc,yd⟩ := mem_inter.mp hy
  obtain ⟨xa,xca⟩ := mem_domain.mp xc
  obtain ⟨ya,yca⟩ := mem_domain.mp yc
  have diff (b : ZMod M) : step c b ≠ step d b := by
    unfold step
    exact fun eq => ne (sub_right_inj.mp eq)
  have eq : step c x - step d x = step c y - step d y := by unfold step; abel
  have e := board.difference xca (mem_domain.mp xd).2 yca (mem_domain.mp yd).2
    (diff x) (diff y) eq
  exact step_inj board xa ya e.1

theorem Packing.remaining (p : Packing A) (board : Board A) (ten : A.card = 10)
    (some : (heads A 6).Nonempty) : (heads A 3).card ≤ 1 := by
  obtain ⟨c,hc⟩ := some
  have six := mem_heads.mp hc
  have sub (d : ZMod M) (hd : d ∈ heads A 3) : domain A d ⊆ A \ domain A c := by
    have three := mem_heads.mp hd
    have ne : c ≠ d := by rintro rfl; omega
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_domain.mp hx).1,
      disjoint_right.mp (p.separation ne (by omega) three.ge) hx⟩
  apply card_le_one.mpr
  intro d hd e he
  by_contra ne
  have overlap := shared_inputs board ne
  have bound := card_le_card (union_subset (sub d hd) (sub e he))
  rw [card_sdiff_of_subset (show domain A c ⊆ A from filter_subset _ _)] at bound
  have := card_union_add_card_inter (domain A d) (domain A e)
  have := mem_heads.mp hd
  have := mem_heads.mp he
  omega

end
end FormalSteps
end
