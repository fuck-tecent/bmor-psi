import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Functor

namespace MbrAux
open Finset

def good (m : ℕ) (A : Finset ℕ) (r : ℕ) :=
  A.card = m ∧ ∀ a ∈ A, 1 ≤ a ∧ a ≤ 4*m ∧ Nat.mod a 2 = r

def X (A : Finset ℕ) :=
  A.image (fun a : ℕ => (a:ℤ)) ∪ A.image (fun a : ℕ => -(a:ℤ))

def D (A : Finset ℕ) (k : ℤ) :=
  (((X A ×ˢ X A).filter fun p => p.1-p.2 = k).card : ℤ)

def V (m : ℕ) (A B : Finset ℕ) :=
  ∑ k ∈ Icc (-8*(m:ℤ)) (8*m), |D A k - D B k|

variable {m r : ℕ} {A B : Finset ℕ}

lemma parts (h : good m A r) :
    Disjoint (A.image (fun a : ℕ => (a:ℤ))) (A.image (fun a : ℕ => -(a:ℤ))) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, e⟩ := mem_image.mp hy
  have := (h.2 a ha).1
  omega

lemma size (h : good m A r) : (X A).card = 2*m := by
  unfold X
  rw [card_union_of_disjoint (parts h), card_image_of_injective _ Nat.cast_injective,
    card_image_of_injective _ (by intro a b e; simp at e; exact e), h.1, two_mul]

lemma negmem {x : ℤ} (hx : x ∈ X A) : -x ∈ X A := by
  simp only [X, mem_union, mem_image] at *
  rcases hx with ⟨a,h,rfl⟩ | ⟨a,h,rfl⟩
  · exact Or.inr ⟨a,h,rfl⟩
  · exact Or.inl ⟨a,h,by simp⟩

lemma bounds (h : good m A r) {x : ℤ} (hx : x ∈ X A) :
    -4*(m:ℤ) ≤ x ∧ x ≤ 4*m ∧ HMod.hMod x (2:ℤ) = r := by
  simp only [X, mem_union, mem_image] at hx
  rcases hx with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩ <;>
    obtain ⟨_,u,v⟩ := h.2 a ha <;> change HMod.hMod a (2:ℕ) = r at v <;> omega

lemma count (A : Finset ℕ) (x : ℤ) :
    ∃ n : ℕ, D A (2*x) = 2*(n:ℤ) + if x ∈ X A then 1 else 0 := by
  let s := (X A ×ˢ X A).filter fun p => p.1-p.2 = 2*x
  have flip : ∀ p : ℤ × ℤ, p ∈ s → (-p.2,-p.1) ∈ s := by
    intro p hp
    simp only [s, mem_filter, mem_product] at *
    exact ⟨⟨negmem hp.1.2,negmem hp.1.1⟩,by omega⟩
  have e : (s.filter fun p => p.1 < x).card = (s.filter fun p => x < p.1).card := by
    refine card_bij' (fun p _ => (-p.2,-p.1)) (fun p _ => (-p.2,-p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h,l⟩ := mem_filter.mp hp
      have := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨flip p h,by dsimp; omega⟩
    · intro p hp
      obtain ⟨h,l⟩ := mem_filter.mp hp
      have := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨flip p h,by dsimp; omega⟩
    all_goals intros; simp
  have d : (s.filter fun p => p.1 = x) = if x ∈ X A then {(x,-x)} else ∅ := by
    ext ⟨a,b⟩
    split <;> rename_i h
    · have := negmem h
      simp only [s, mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
      constructor
      · intro w; omega
      · rintro ⟨rfl,rfl⟩; exact ⟨⟨⟨h,this⟩,by omega⟩,rfl⟩
    · simp only [s, mem_filter, mem_product, notMem_empty, iff_false]
      rintro ⟨⟨⟨ha,_⟩,_⟩,rfl⟩
      exact h ha
  have t : s.card = (s.filter fun p => p.1 < x).card +
      (s.filter fun p => x < p.1).card + (s.filter fun p => p.1 = x).card := by
    simp only [card_filter, ← sum_add_distrib]
    have one : s.card = ∑ _p ∈ s, (1 : ℕ) := by simp
    rw [one]
    apply sum_congr rfl
    intro p _
    split_ifs <;> omega
  refine ⟨(s.filter fun p => x < p.1).card, ?_⟩
  change (s.card : ℤ) = _
  rw [t,e,d]
  split <;> simp <;> omega

lemma lower (ha : good m A 0) (hb : good m B 1) : 4*(m:ℤ) ≤ V m A B := by
  have dis : Disjoint (X A) (X B) := by
    rw [disjoint_left]
    intro x h g
    have := (bounds ha h).2.2
    have := (bounds hb g).2.2
    omega
  let s := (X A ∪ X B).image (fun x => 2*x)
  have c : s.card = 4*m := by
    unfold s
    rw [card_image_of_injective _ (by intro a b e; dsimp at e; omega),
      card_union_of_disjoint dis,size ha,size hb]
    omega
  have sub : s ⊆ Icc (-8*(m:ℤ)) (8*m) := by
    intro k hk
    obtain ⟨x,h,rfl⟩ := mem_image.mp hk
    rw [mem_Icc]
    rcases mem_union.mp h with u | u
    · have := bounds ha u; omega
    · have := bounds hb u; omega
  calc
    _ = ∑ _k ∈ s, (1:ℤ) := by simp [c]
    _ ≤ ∑ k ∈ s, |D A k - D B k| := by
      apply sum_le_sum
      intro k hk
      obtain ⟨x,h,rfl⟩ := mem_image.mp hk
      obtain ⟨i,hi⟩ := count A x
      obtain ⟨j,hj⟩ := count B x
      rw [hi,hj]
      have h' := mem_union.mp h
      have u : x ∈ X A → x ∉ X B := fun hx => disjoint_left.mp dis hx
      rw [abs_eq_max_neg]
      rcases h' with hA | hB
      · rw [ite_eq_left hA, ite_eq_right (u hA)]
        omega
      · rw [ite_eq_right (fun hA => u hA hB), ite_eq_left hB]
        omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)

lemma weigh (h : good m A r) (f : ℤ → ℤ) :
    ∑ k ∈ Icc (-8*(m:ℤ)) (8*m), D A k * f k =
      ∑ x ∈ X A, ∑ y ∈ X A, f (x-y) := by
  unfold D
  simp only [natCast_card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  conv => rhs; rw [← sum_product']
  apply sum_congr rfl
  intro p hp
  have u := bounds h (mem_product.mp hp).1
  have v := bounds h (mem_product.mp hp).2
  have w : p.1-p.2 ∈ Icc (-8*(m:ℤ)) (8*m) := mem_Icc.mpr (by omega)
  rw [sum_ite_eq, ite_eq_left w]

def seq (m r : ℕ) := (range m).image (fun i => 2*i+r)

lemma valid (m r : ℕ) (u : 1 ≤ r) (v : r ≤ 2) : good m (seq m r) (Nat.mod r 2) := by
  constructor
  · unfold seq
    rw [card_image_of_injective _ (by intro a b e; dsimp at e; omega),card_range]
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have := mem_range.mp hi
  change 1 ≤ _ ∧ _ ≤ _ ∧ HMod.hMod (2*i+r) (2:ℕ) = HMod.hMod r (2:ℕ)
  omega

def val (r i : ℕ) : ℤ := 2*(i:ℤ)+r

lemma expand (u : 1 ≤ r) (v : r ≤ 2) (f : ℤ → ℤ) :
    ∑ x ∈ X (seq m r), f x =
      ∑ i ∈ range m, (f (val r i) + f (-val r i)) := by
  unfold X
  rw [sum_union (parts (valid m r u v)), sum_image (by intro a _ b _ e; simp at e; exact e),
    sum_image (by intro a _ b _ e; simp at e; exact e)]
  have inj : Set.InjOn (fun i : ℕ => 2*i+r) ↑(range m) := by
    intro a _ b _ e
    dsimp at e
    omega
  unfold seq
  rw [sum_image inj,sum_image inj, sum_add_distrib]
  simp [val]

def cell (f : ℤ → ℤ) (r i j : ℕ) :=
  f (val r i - val r j) + f (val r i - -val r j) +
  (f (-val r i - val r j) + f (-val r i - -val r j))

lemma grid (u : 1 ≤ r) (v : r ≤ 2) (f : ℤ → ℤ) :
    ∑ k ∈ Icc (-8*(m:ℤ)) (8*m), D (seq m r) k * f k =
      ∑ i ∈ range m, ∑ j ∈ range m, cell f r i j := by
  rw [weigh (valid m r u v), expand u v]
  apply sum_congr rfl
  intro i _
  rw [expand u v, expand u v, ← sum_add_distrib]
  rfl

lemma row (f : ℤ → ℤ) (hf : ∀ t, -1 ≤ f t ∧ f t ≤ 1) (i : ℕ) :
    (∑ j ∈ range m, (cell f 2 i j - cell f 1 i j)) ≤ 4 := by
  let g := fun j => f (val 1 i + val 1 j) + f (-(val 1 i + val 1 j))
  have b (j) : -2 ≤ g j ∧ g j ≤ 2 := by
    unfold g
    have := hf (val 1 i + val 1 j)
    have := hf (-(val 1 i + val 1 j))
    omega
  calc
    _ = ∑ j ∈ range m, (g (j+1) - g j) := by
      apply sum_congr rfl
      intro j _
      unfold cell g val
      push_cast
      ring_nf
    _ ≤ _ := by rw [sum_range_sub]; have := b m; have := b 0; omega

lemma upper (m : ℕ) : V m (seq m 2) (seq m 1) ≤ 4*(m:ℤ) := by
  let f := fun k => if D (seq m 1) k ≤ D (seq m 2) k then (1:ℤ) else -1
  have hf (k) : -1 ≤ f k ∧ f k ≤ 1 := by unfold f; split <;> omega
  have e (k) : |D (seq m 2) k - D (seq m 1) k| =
      D (seq m 2) k * f k - D (seq m 1) k * f k := by
    unfold f
    rw [abs_eq_max_neg]
    split <;> simp <;> omega
  unfold V
  simp only [e, sum_sub_distrib]
  rw [grid (r := 2) (by decide) (by decide), grid (r := 1) (by decide) (by decide),
    ← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ range m, (4:ℤ) := by
      apply sum_le_sum
      intro i _
      rw [← sum_sub_distrib]
      exact row f hf i
    _ = _ := by simp [mul_comm]

end MbrAux

theorem Conjectures.TriangleLogSaving.Mbr02 : (open scoped Classical in
∀ m : ℕ, 1 ≤ m →
let ok := fun (A : Finset ℕ) (r : ℕ) => A.card = m ∧ ∀ a ∈ A, 1 ≤ a ∧ a ≤ 4*m ∧ a % 2 = r
let X := fun A : Finset ℕ => A.image (fun a => (a:ℤ)) ∪ A.image (fun a => -(a:ℤ))
let D := fun (A : Finset ℕ) (k : ℤ) =>
 (((X A ×ˢ X A).filter fun p => p.1-p.2 = k).card : ℤ)
let V := fun A B => ∑ k ∈ Finset.Icc (-8*(m:ℤ)) (8*m), |D A k - D B k|
(∀ A B, ok A 0 → ok B 1 → 4*(m:ℤ) ≤ V A B) ∧
∃ A B, ok A 0 ∧ ok B 1 ∧ V A B = 4*(m:ℤ)) := by
  intro m _ ok X D V
  have hx : X = MbrAux.X := by
    funext A
    simp [X, MbrAux.X, Finset.sup_singleton_apply, Finset.image_image, Function.comp_def]
  dsimp only [V, D]
  rw [hx]
  constructor
  · intro A B ha hb
    exact MbrAux.lower ha hb
  · have ha : ok (MbrAux.seq m 2) 0 := MbrAux.valid m 2 (by decide) (by decide)
    have hb : ok (MbrAux.seq m 1) 1 := MbrAux.valid m 1 (by decide) (by decide)
    exact ⟨_, _, ha, hb, le_antisymm (MbrAux.upper m) (MbrAux.lower ha hb)⟩

