import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace Margins

abbrev S := Finset ℕ
def X (n : ℕ) := Icc 1 n
def L (n k : ℕ) := (X n).powersetCard k
def B (n k : ℕ) := (X n).powerset.filter (fun A => A.card ≤ min k (n-k) ∧
  ∀ j ∈ X n, 2*(A.filter (fun x => x ≤ j)).card ≤ j)

variable {n k : ℕ} {A T : S}

lemma memB : A ∈ B n k ↔ A ⊆ X n ∧ A.card ≤ min k (n-k) ∧
    ∀ j ∈ X n, 2*(A.filter (fun x => x ≤ j)).card ≤ j := by
  rw [B, mem_filter, mem_powerset]

lemma down (ha : A ∈ B n k) (ht : T ⊆ A) : T ∈ B n k := by
  obtain ⟨h1,h2,h3⟩ := memB.mp ha
  exact memB.mpr ⟨ht.trans h1, (card_le_card ht).trans h2,
    fun j hj => (Nat.mul_le_mul_left 2 (card_le_card (filter_subset_filter _ ht))).trans (h3 j hj)⟩

lemma symB (hk : k ≤ n) : B n (n-k) = B n k := by
  unfold B
  rw [Nat.sub_sub_self hk, min_comm]

lemma zeroB (n : ℕ) : B n 0 = {∅} := by
  ext A
  rw [memB, mem_singleton, min_eq_left (Nat.zero_le _), Nat.le_zero, card_eq_zero]
  constructor
  · exact fun h => h.2.1
  · rintro rfl
    simp

lemma xcard (n : ℕ) : (X n).card = n := by simp [X, Nat.card_Icc]

lemma xstep (n : ℕ) : X (n+1) = insert (n+1) (X n) := by
  ext i
  simp only [X, mem_Icc, mem_insert]
  omega

lemma fresh (ha : A ⊆ X n) : n+1 ∉ A := by
  intro h
  have := (mem_Icc.mp (ha h)).2
  omega

lemma insInj {F : Finset S} (hf : ∀ A ∈ F, A ⊆ X n) :
    Set.InjOn (insert (n+1)) (↑F : Set S) := by
  intro A ha T ht he
  have := congrArg (fun U : S => U.erase (n+1)) he
  simpa only [erase_insert (fresh (hf _ ha)), erase_insert (fresh (hf _ ht))] using this

lemma insDisj {F G : Finset S} (hf : ∀ A ∈ F, A ⊆ X n) :
    Disjoint F (G.image (insert (n+1))) := by
  rw [disjoint_left]
  intro A ha h
  obtain ⟨T,_,rfl⟩ := mem_image.mp h
  exact fresh (hf _ ha) (mem_insert_self _ _)

lemma noLast (hk : 2*(k+1) ≤ n+1) (ha : n+1 ∉ A) :
    A ∈ B (n+1) (k+1) ↔ A ∈ B n (k+1) := by
  rw [memB, memB, xstep, subset_insert_iff_of_notMem ha]
  constructor
  · rintro ⟨hs,hc,hp⟩
    have hn : 2*A.card ≤ n := by
      by_cases h : 1 ≤ n
      · have hh := hp n (mem_insert_of_mem (mem_Icc.mpr ⟨h,le_rfl⟩))
        rw [filter_eq_self.mpr (fun x hx => (mem_Icc.mp (hs hx)).2)] at hh
        exact hh
      · have hh := card_le_card hs
        rw [xcard] at hh
        omega
    exact ⟨hs, by omega, fun j hj => hp j (mem_insert_of_mem hj)⟩
  · rintro ⟨hs,hc,hp⟩
    refine ⟨hs, by omega, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|h
    · have := card_filter_le A (fun x => x ≤ n+1)
      omega
    exact hp _ h

lemma withLast (hk : 2*(k+1) ≤ n+1) (ha : n+1 ∉ A) :
    insert (n+1) A ∈ B (n+1) (k+1) ↔ A ∈ B n k := by
  rw [memB, memB, xstep, insert_subset_iff, subset_insert_iff_of_notMem ha, card_insert_of_notMem ha]
  have hf (j) (hj : j ∈ X n) :
      (insert (n+1) A).filter (fun x => x ≤ j) = A.filter (fun x => x ≤ j) := by
    have := (mem_Icc.mp hj).2
    rw [filter_insert, ite_eq_right (by omega)]
  constructor
  · rintro ⟨⟨_,hs⟩,hc,hp⟩
    refine ⟨hs, by omega, fun j hj => ?_⟩
    have h := hp j (mem_insert_of_mem hj)
    rwa [hf _ hj] at h
  · rintro ⟨hs,hc,hp⟩
    refine ⟨⟨mem_insert_self _ _,hs⟩, by omega, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|h
    · have hh := card_filter_le (insert (n+1) A) (fun x => x ≤ n+1)
      rw [card_insert_of_notMem ha] at hh
      omega
    rw [hf _ h]
    exact hp _ h

lemma stepB (hk : 2*(k+1) ≤ n+1) :
    B (n+1) (k+1) = B n (k+1) ∪ (B n k).image (insert (n+1)) := by
  ext A
  rw [mem_union, mem_image]
  constructor
  · intro h
    by_cases ha : n+1 ∈ A
    · right
      refine ⟨A.erase (n+1), ?_, insert_erase ha⟩
      rw [← withLast hk (notMem_erase _ _), insert_erase ha]
      exact h
    exact Or.inl ((noLast hk ha).mp h)
  · rintro (h|⟨T,h,rfl⟩)
    · exact (noLast hk (fresh (memB.mp h).1)).mpr h
    exact (withLast hk (fresh (memB.mp h).1)).mpr h

lemma cardB (hk : k ≤ n) : (B n k).card = n.choose k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this,zeroB]
  | succ n ih =>
    have low (l : ℕ) (hl : 2*l ≤ n+1) : (B (n+1) l).card = (n+1).choose l := by
      cases l with
      | zero => simp [zeroB]
      | succ l =>
        rw [stepB hl, card_union_of_disjoint (insDisj fun A ha => (memB.mp ha).1),
          card_image_of_injOn (insInj fun A ha => (memB.mp ha).1),
          ih (show l+1 ≤ n by omega), ih (show l ≤ n by omega), Nat.choose_succ_succ, Nat.add_comm]
    by_cases h : 2*k ≤ n+1
    · exact low k h
    rw [← symB hk, low _ (by omega), Nat.choose_symm hk]

lemma stepL (n k : ℕ) :
    L (n+1) (k+1) = L n (k+1) ∪ (L n k).image (insert (n+1)) := by
  unfold L
  rw [xstep, powersetCard_succ_insert (fresh (Subset.refl (X n)))]

end Margins
