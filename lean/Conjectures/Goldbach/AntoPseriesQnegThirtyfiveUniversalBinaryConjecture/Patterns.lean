import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Parameters
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Atoms

/-! Selection with prescribed multiplicities. An ordering of the selected
objects over a fixed word is counted once for each permutation within its
equal-letter blocks. This applies to class labels and also to bin labels. -/
open Finset
open scoped Classical
noncomputable section
namespace Disc35
open Grid

def pattern (c : ℕ → ℕ) (a : List ℕ) : ℕ :=
  ∏ j ∈ a.toFinset, (c j).choose (a.count j)

@[simp] theorem pattern_nil (c : ℕ → ℕ) : pattern c [] = 1 := by simp [pattern]
@[simp] theorem pattern_one (c : ℕ → ℕ) (j : ℕ) : pattern c [j] = c j := by simp [pattern]

theorem pattern_congr {c d : ℕ → ℕ} {a : List ℕ} (h : ∀ j ∈ a, c j = d j) :
    pattern c a = pattern d a :=
  prod_congr rfl fun j hj => by rw [h j (List.mem_toFinset.mp hj)]

theorem pattern_erase (c : ℕ → ℕ) (a : List ℕ) (i : ℕ) :
    pattern c a = (c i).choose (a.count i) *
      ∏ j ∈ a.toFinset.erase i, (c j).choose (a.count j) := by
  by_cases h : i ∈ a.toFinset
  · exact (mul_prod_erase _ _ h).symm
  rw [erase_eq_of_notMem h,List.count_eq_zero_of_not_mem (by simpa using h),Nat.choose_zero_right,
    one_mul]; rfl

theorem pattern_succ (c d : ℕ → ℕ) (i : ℕ) (a : List ℕ) (he : c i = d i + 1)
    (hh : ∀ j, j ≠ i → c j = d j) :
    pattern c (i::a) * (a.count i + 1) = c i * pattern d a := by
  rw [pattern_erase c _ i,pattern_erase d _ i,List.toFinset_cons,erase_insert_eq_erase,
    List.count_cons_self,he,mul_right_comm,← Nat.add_one_mul_choose_eq,mul_assoc]
  congr 1
  congr 1
  exact prod_congr rfl fun j hj => by
    have h := (mem_erase.mp hj).1
    simp [hh j h,h.symm]

theorem pattern_vanish {c : ℕ → ℕ} {i : ℕ} {a : List ℕ} (h : c i < a.count i) :
    pattern c a = 0 := by
  rw [pattern_erase c a i,Nat.choose_eq_zero_of_lt h,zero_mul]

theorem pattern_self (a : List ℕ) : pattern (fun i => a.count i) a = 1 :=
  prod_eq_one fun _ _ => Nat.choose_self _

theorem stab_positive (a : List ℕ) : 0 < stab a := by
  induction a with
  | nil => decide
  | cons i a ih => rw [stab]; positivity

namespace Pattern
variable {α : Type*} [DecidableEq α]

def counts (s : Finset α) (f : α → ℕ) (i : ℕ) := (s.filter fun x => f x = i).card

omit [DecidableEq α] in
theorem counts_eq (s : Finset α) (f : α → ℕ) (i : ℕ) :
    counts s f i = (s.val.map f).count i := by
  rw [Multiset.count_map]
  change (s.filter fun x => f x = i).card = (s.filter fun x => i = f x).card
  congr 1
  ext x
  simp [eq_comm]

def orders (f : α → ℕ) : Finset α → List ℕ → Finset (List α)
  | _, [] => {[]}
  | s, i::a => (s.filter fun x => f x = i).biUnion fun x =>
      (orders f (s.erase x) a).image (List.cons x)

theorem mem_orders {s : Finset α} {f : α → ℕ} {a : List ℕ} {l : List α} :
    l ∈ orders f s a ↔ l.Nodup ∧ (∀ x ∈ l, x ∈ s) ∧ l.map f = a := by
  induction a generalizing s l with
  | nil =>
    cases l <;> simp [orders]
  | cons i a ih =>
    cases l with
    | nil => simp [orders]
    | cons x l =>
      simp only [orders,mem_biUnion,mem_filter,mem_image,List.cons.injEq,ih,mem_erase,
        List.nodup_cons,List.forall_mem_cons,List.map_cons]
      constructor
      · rintro ⟨_,⟨hx,hf⟩,_,⟨hn,hl,he⟩,rfl,rfl⟩
        exact ⟨⟨fun h => (hl _ h).1 rfl,hn⟩,⟨hx,fun y hy => (hl y hy).2⟩,hf,he⟩
      rintro ⟨⟨hx,hn⟩,⟨hs,hl⟩,hf,he⟩
      exact ⟨x,⟨hs,hf⟩,l,⟨hn,fun y hy => ⟨by rintro rfl; contradiction,hl y hy⟩,he⟩,rfl,rfl⟩

theorem orders_card (f : α → ℕ) (s : Finset α) (a : List ℕ) :
    (orders f s a).card = pattern (counts s f) a * stab a := by
  induction a generalizing s with
  | nil => simp [orders,stab]
  | cons i a ih =>
    rw [orders,card_biUnion,stab]
    · let u := s.filter fun x => f x = i
      by_cases h : u.Nonempty
      · obtain ⟨x,hx⟩ := h
        have step (y : α) (hy : y ∈ u) :
            pattern (counts s f) (i::a) * (a.count i+1) =
              u.card * pattern (counts (s.erase y) f) a := by
          apply pattern_succ (counts s f)
          · rw [counts,counts,filter_erase]; exact (card_erase_add_one hy).symm
          intro j hj
          unfold counts
          rw [filter_erase,erase_eq_of_notMem]
          exact fun h' => hj ((mem_filter.mp h').2.symm.trans (mem_filter.mp hy).2)
        rw [← mul_assoc,step x hx,mul_assoc,← Nat.nsmul_eq_mul,← sum_const]
        refine sum_congr rfl fun y hy => ?_
        rw [card_image_of_injective _ List.cons_injective,ih]
        have he := Nat.eq_of_mul_eq_mul_left (card_pos.mpr ⟨x,hx⟩) ((step y hy).symm.trans (step x hx))
        rw [he]
      have he := not_nonempty_iff_eq_empty.mp h
      have hz : counts s f i = 0 := by change u.card = 0; rw [he,card_empty]
      rw [show (s.filter fun x => f x = i) = ∅ from he,sum_empty,
        pattern_vanish (i:=i) (by rw [hz,List.count_cons_self]; omega),zero_mul]
    intro x _ y _ he
    refine disjoint_left.mpr fun l hl hl' => ?_
    obtain ⟨a,_,rfl⟩ := mem_image.mp hl
    obtain ⟨b,_,h⟩ := mem_image.mp hl'
    exact he (List.cons.inj h).1.symm

def subsets (s : Finset α) (f : α → ℕ) (a : List ℕ) :=
  s.powerset.filter fun t => t.val.map f = (a : Multiset ℕ)

theorem val_list {l : List α} (h : l.Nodup) : l.toFinset.val = (l : Multiset α) :=
  by rw [List.toFinset_val,List.dedup_eq_self.mpr h]

theorem orders_full {s : Finset α} {f : α → ℕ} {a : List ℕ}
    (h : s.val.map f = (a : Multiset ℕ)) : (orders f s a).card = stab a := by
  have he : counts s f = fun i => a.count i := by
    funext i; rw [counts_eq,h,Multiset.coe_count]
  rw [orders_card,he,pattern_self,one_mul]

theorem order_fiber {s t : Finset α} {f : α → ℕ} {a : List ℕ}
    (h : t ∈ subsets s f a) :
    (orders f s a).filter (fun l => l.toFinset = t) = orders f t a := by
  obtain ⟨hs,he⟩ := mem_filter.mp h
  rw [mem_powerset] at hs
  ext l
  rw [mem_filter,mem_orders,mem_orders]
  constructor
  · rintro ⟨⟨hn,_,hl⟩,rfl⟩
    exact ⟨hn,fun i hi => List.mem_toFinset.mpr hi,hl⟩
  rintro ⟨hn,h,hl⟩
  refine ⟨⟨hn,fun i hi => hs (h i hi),hl⟩,eq_of_subset_of_card_le
    (fun i hi => h i (List.mem_toFinset.mp hi)) ?_⟩
  have hk := congrArg Multiset.card he
  simp only [Multiset.card_map,Multiset.coe_card] at hk
  rw [List.toFinset_card_of_nodup hn,← List.length_map (f:=f),hl]
  exact hk.le

end Pattern

open Pattern in
/-- A binomial product counts subsets of distinct objects, including when
several objects are to have the same label. -/
theorem pattern_eval {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) (a : List ℕ) :
    (subsets s f a).card = pattern (counts s f) a := by
  have h : Set.MapsTo (fun l : List α => l.toFinset) (↑(orders f s a)) (↑(subsets s f a)) := by
    intro l hl
    obtain ⟨hn,hs,he⟩ := mem_orders.mp hl
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun i hi => hs i (List.mem_toFinset.mp hi)),?_⟩
    rw [val_list hn,Multiset.map_coe,he]
  have he := card_eq_sum_card_fiberwise h
  have h' (t) (ht : t ∈ subsets s f a) :
      ((orders f s a).filter (fun l => l.toFinset = t)).card = stab a := by
    rw [order_fiber ht,orders_full (mem_filter.mp ht).2]
  rw [orders_card,sum_congr rfl h',sum_const,smul_eq_mul] at he
  exact Nat.eq_of_mul_eq_mul_right (stab_positive a) he.symm

end Disc35
end
