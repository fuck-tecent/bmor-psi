import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace LRBoundedPeel

private theorem countAsSum {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ x ∈ s, if P x then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem cardOver {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
    (S : I → Finset X) :
    (∑ x : X, (univ.filter (fun i : I => x ∈ S i)).card) = ∑ i : I, (S i).card := by
  classical
  calc
    _ = ∑ x : X, ∑ i : I, if x ∈ S i then (1 : ℕ) else 0 := by simp only [countAsSum]
    _ = ∑ i : I, ∑ x : X, if x ∈ S i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      simp only [← countAsSum, filter_mem_eq_inter, univ_inter]

private theorem pairsAt {I X : Type} [LinearOrder I] [Fintype I] [DecidableEq X]
    (S : I → Finset X) (x : X) :
    (∑ i : I, ∑ j : I, if i < j ∧ x ∈ S i ∧ x ∈ S j then (1 : ℕ) else 0) =
      (univ.filter (fun i : I => x ∈ S i)).card.choose 2 := by
  classical
  let R : Finset I := univ.filter (fun i : I => x ∈ S i)
  let U : Finset (I × I) := (univ : Finset I) ×ˢ (univ : Finset I)
  let P : I × I → Prop := fun t => t.1 < t.2 ∧ x ∈ S t.1 ∧ x ∈ S t.2
  have hU : U.filter P = (R ×ˢ R).filter (fun t => t.1 < t.2) := by
    ext ⟨i,j⟩
    simp [U, P, R, and_comm]
  calc
    _ = ∑ t ∈ U, if P t then (1 : ℕ) else 0 := by rw [Finset.sum_product]
    _ = (U.filter P).card := (countAsSum U P).symm
    _ = _ := by rw [hU]; exact Finset.card_product_filter_lt

private theorem pairDoubleCount {I X : Type} [LinearOrder I] [Fintype I] [Fintype X]
    [DecidableEq X] (S : I → Finset X) :
    (∑ i : I, ∑ j ∈ univ.filter (fun j : I => i < j), (S i ∩ S j).card) =
    ∑ x : X, (univ.filter (fun i : I => x ∈ S i)).card.choose 2 := by
  classical
  let f : I → I → X → ℕ := fun i j x => if i < j ∧ x ∈ S i ∧ x ∈ S j then 1 else 0
  have hcard (i j : I) : ∑ x : X, (if x ∈ S i ∧ x ∈ S j then (1 : ℕ) else 0) =
      (S i ∩ S j).card := by
    rw [← countAsSum]
    simp [← Finset.mem_inter]
  calc
    _ = ∑ i : I, ∑ j : I, ∑ x : X, f i j x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i < j
      · simp [f,h,hcard]
      · simp [f,h]
    _ = ∑ i : I, ∑ x : X, ∑ j : I, f i j x := by
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ x : X, ∑ i : I, ∑ j : I, f i j x := sum_comm
    _ = _ := sum_congr rfl (fun x _ => pairsAt S x)

private theorem twiceChoose {s : ℕ} (hs : 1 ≤ s) : 2 * s.choose 2 = s*(s-1) := by
  have he := Nat.add_one_mul_choose_eq (s-1) 1
  rw [Nat.sub_add_cancel hs, Nat.choose_one_right] at he
  change s * (s-1) = s.choose 2 * 2 at he
  omega

private theorem chooseLower {s : ℕ} (hs : 1 ≤ s) : s-1 ≤ s.choose 2 := by
  by_cases h : s = 1
  · simp [h]
  · have he := Nat.mul_le_mul_right (s-1) (show 2 ≤ s by omega)
    rw [← twiceChoose hs] at he
    omega

end LRBoundedPeel

open LRBoundedPeel in
theorem Conjectures.LonelyRunner.Mod443BoundedMultiplicityAndPairwisePeel : (
by
  classical
  exact
    ∀ (S : Fin 12 → Finset (Fin 443)),
      (∀ i : Fin 12, (S i).card = 43) →
      let mult : Fin 443 → ℕ := fun x => (Finset.univ.filter (fun i : Fin 12 => x ∈ S i)).card
      let U2 : ℕ := ∑ x : Fin 443, (mult x).choose 2
      ((∀ x : Fin 443, ∃ i : Fin 12, x ∈ S i) → 73 ≤ U2) ∧
      (∀ M : ℕ, (∀ x : Fin 443, ∃ i : Fin 12, x ∈ S i) → (∀ x : Fin 443, mult x ≤ M) → 2 * U2 ≤ 73 * M) ∧
      (∀ (M : ℕ) (w : Fin 12 → Fin 12 → ℕ),
        (∀ i j : Fin 12, i < j → w i j ≤ (S i ∩ S j).card) →
        73 * M < 2 * ∑ i : Fin 12, ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j), w i j →
        (∀ x : Fin 443, ∃ i : Fin 12, x ∈ S i) →
        ∃ x : Fin 443, M < mult x)
) := by
  classical
  intro S hS
  let mult : Fin 443 → ℕ := fun x => (Finset.univ.filter (fun i : Fin 12 => x ∈ S i)).card
  let U2 : ℕ := ∑ x : Fin 443, (mult x).choose 2
  have ht : ∑ x : Fin 443, mult x = 516 := by
    exact (cardOver S).trans (by simp [hS])
  have hpos (hcov : ∀ x : Fin 443, ∃ i : Fin 12, x ∈ S i) (x : Fin 443) : 1 ≤ mult x := by
    obtain ⟨i, hi⟩ := hcov x
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hmass (hcov : ∀ x : Fin 443, ∃ i : Fin 12, x ∈ S i) :
      (∑ x : Fin 443, (mult x - 1)) = 73 := by
    have hn : (∑ x : Fin 443, ((mult x - 1) + 1)) = 516 := by
      exact (sum_congr rfl (fun x _ => Nat.sub_add_cancel (hpos hcov x))).trans ht
    rw [Finset.sum_add_distrib] at hn
    have hsum : (∑ _x : Fin 443, (1 : ℕ)) = 443 := by simp
    rw [hsum] at hn
    omega
  have hupper (M : ℕ) (hc : ∀ x : Fin 443, ∃ i : Fin 12, x ∈ S i)
      (hm : ∀ x, mult x ≤ M) : 2 * U2 ≤ 73 * M := calc
    _ = ∑ x : Fin 443, 2 * (mult x).choose 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ x : Fin 443, (mult x - 1)*M := by
      apply Finset.sum_le_sum
      intro x _
      rw [twiceChoose (hpos hc x), mul_comm (mult x)]
      exact Nat.mul_le_mul_left _ (hm x)
    _ = _ := by rw [← Finset.sum_mul, hmass hc]
  change ((∀ x : Fin 443, ∃ i : Fin 12, x ∈ S i) → 73 ≤ U2) ∧
    (∀ M : ℕ, (∀ x : Fin 443, ∃ i : Fin 12, x ∈ S i) → (∀ x, mult x ≤ M) → 2 * U2 ≤ 73 * M) ∧ _
  refine ⟨?_, hupper, ?_⟩
  · intro hc
    rw [← hmass hc]
    exact Finset.sum_le_sum (fun x _ => chooseLower (hpos hc x))
  · intro M w hw hstrict hc
    by_contra! hm
    have hw' : (∑ i : Fin 12, ∑ j ∈ univ.filter (fun j : Fin 12 => i < j), w i j) ≤ U2 :=
      (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
        (fun j hj => hw i j (mem_filter.mp hj).2))).trans (pairDoubleCount S).le
    have hub := hupper M hc hm
    omega
