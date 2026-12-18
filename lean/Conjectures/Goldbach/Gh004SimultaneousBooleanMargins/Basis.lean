import Conjectures.Goldbach.Gh004SimultaneousBooleanMargins.Ballot

open Finset
namespace Margins

variable {R : Type} [AddCommGroup R] {n k : ℕ}

def agg (n k : ℕ) (f : S → R) (A : S) :=
  ∑ U ∈ L n k, if A ⊆ U then f U else 0

def separates (R : Type) [AddCommGroup R] (n k : ℕ) :=
  ∀ f : S → R, (∀ A ∈ B n k, agg n k f A = 0) → ∀ U ∈ L n k, f U = 0

lemma avoid (f : S → R) (h : ∀ A ∈ B n k, agg n k f A = 0)
    (C A : S) (ha : A ∪ C ∈ B n k) :
    (∑ U ∈ L n k, if A ⊆ U ∧ Disjoint C U then f U else 0) = 0 := by
  induction C using Finset.induction_on generalizing A with
  | empty =>
    rw [union_empty] at ha
    simpa [agg] using h A ha
  | @insert x C hx ih =>
    rw [union_insert] at ha
    have h1 := ih A (down ha (subset_insert _ _))
    have h2 := ih (insert x A) (by rwa [insert_union])
    have he := congrArg₂ (fun a b : R => a - b) h1 h2
    simp only [sub_zero, ← sum_sub_distrib] at he
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro U _
    simp only [disjoint_insert_left, insert_subset_iff]
    by_cases hu : x ∈ U
    · simp [hu]
    · simp [hu]

lemma compMem {U : S} (hu : U ∈ L n k) : X n \ U ∈ L n (n-k) := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs, xcard, hc]⟩

lemma high (hk : k ≤ n) (hl : separates R n (n-k)) : separates R n k := by
  intro f h U hu
  have hh : ∀ A ∈ B n (n-k), agg n (n-k) (fun T => f (X n \ T)) A = 0 := by
    intro A ha
    rw [symB hk] at ha
    have he := avoid f h A ∅ (by simpa using ha)
    unfold agg
    refine Eq.trans ?_ he
    symm
    refine sum_bij (fun T _ => X n \ T) (fun T ht => compMem ht) ?_ ?_ ?_
    · intro T ht V hv heq
      have hc := congrArg (fun W => X n \ W) heq
      simpa only [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ht).1,
        Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hv).1] using hc
    · intro V hv
      have hc := compMem hv
      rw [Nat.sub_sub_self hk] at hc
      exact ⟨_,hc,Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hv).1⟩
    · intro T ht
      simp only [empty_subset, true_and, subset_sdiff, (memB.mp ha).1,
        Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ht).1]
  have hv := hl _ hh _ (compMem hu)
  rwa [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hu).1] at hv

lemma splitSum (g : S → R) (n k : ℕ) :
    (∑ U ∈ L (n+1) (k+1), g U) =
    (∑ U ∈ L n (k+1), g U) + ∑ U ∈ L n k, g (insert (n+1) U) := by
  rw [stepL, sum_union (insDisj (F := L n (k+1)) (n := n) fun A ha => (mem_powersetCard.mp ha).1),
    sum_image (insInj (F := L n k) (n := n) fun A ha => (mem_powersetCard.mp ha).1)]

lemma lowStep (hk : 2*(k+1) ≤ n+1) (h0 : separates R n (k+1))
    (h1 : separates R n k) : separates R (n+1) (k+1) := by
  intro f h
  have last : ∀ U ∈ L n k, f (insert (n+1) U) = 0 := by
    apply h1 (fun U => f (insert (n+1) U))
    intro A ha
    have hn := fresh (memB.mp ha).1
    have he := h _ ((withLast hk hn).mpr ha)
    unfold agg at he ⊢
    rw [splitSum, sum_eq_zero (s := L n (k+1)), zero_add] at he
    · simpa only [insert_subset_iff, mem_insert_self, true_and,
        subset_insert_iff_of_notMem hn] using he
    · intro U hu
      simp only [insert_subset_iff, fresh (mem_powersetCard.mp hu).1, false_and, ite_false]
  have first : ∀ U ∈ L n (k+1), f U = 0 := by
    apply h0
    intro A ha
    have he := h _ ((noLast hk (fresh (memB.mp ha).1)).mpr ha)
    unfold agg at he
    rw [splitSum, sum_eq_zero (s := L n k), add_zero] at he
    · exact he
    · intro U hu
      simp [last U hu]
  intro U hu
  rw [stepL, mem_union, mem_image] at hu
  rcases hu with hu|⟨V,hv,rfl⟩
  · exact first U hu
  exact last V hv

lemma baseZero (n : ℕ) : separates R n 0 := by
  intro f h U hu
  have hh := h ∅ (by simp [zeroB])
  simp [L] at hu
  subst U
  simpa [agg,L] using hh

lemma basis (hk : k ≤ n) : separates R n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact baseZero 0
  | succ n ih =>
    have low (l : ℕ) (hl : 2*l ≤ n+1) : separates R (n+1) l := by
      cases l with
      | zero => exact baseZero _
      | succ l => exact lowStep hl (ih (by omega)) (ih (by omega))
    by_cases h : 2*k ≤ n+1
    · exact low k h
    exact high hk (low _ (by omega))

lemma determine (hk : k ≤ n) (f g : S → R) (h : ∀ A ∈ B n k, agg n k f A = agg n k g A) :
    ∀ U ∈ L n k, f U = g U := by
  intro U hu
  apply sub_eq_zero.mp
  apply basis hk (fun V => f V - g V) _ U hu
  intro A ha
  have he := sub_eq_zero.mpr (h A ha)
  unfold agg at he ⊢
  rw [← sum_sub_distrib] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro V _
  by_cases hv : A ⊆ V <;> simp [hv]

end Margins
