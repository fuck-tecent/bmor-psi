import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace LRQuarticBarrier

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
    _ = _ := by simp only [← countAsSum, filter_mem_eq_inter, univ_inter]

private theorem rowExtension {I : Type} [DecidableEq I] (T R : Finset I) (hRT : R ⊆ T)
    (k l : ℕ) (hkl : k ≤ l) :
    (∑ A ∈ T.powersetCard l, (A ∩ R).card.choose k) =
      (R.card.choose k) * (Nat.choose (T.card-k) (l-k)) := by
  classical
  let F := T.powersetCard l
  let K := R.powersetCard k
  have hset (A : Finset I) : (A ∩ R).powersetCard k = K.filter (fun B => B ⊆ A) := by
    ext B
    simp only [K, mem_powersetCard, mem_filter, subset_inter_iff]
    tauto
  calc
    _ = ∑ A ∈ F, ∑ B ∈ K, if B ⊆ A then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro A _
      rw [← card_powersetCard, hset, countAsSum]
    _ = ∑ B ∈ K, ∑ A ∈ F, if B ⊆ A then (1 : ℕ) else 0 := sum_comm
    _ = ∑ _B ∈ K, Nat.choose (T.card-k) (l-k) := by
      apply sum_congr rfl
      intro B hB
      have hb := mem_powersetCard.mp hB
      rw [← countAsSum]
      change ((T.powersetCard l).filter (fun A => B ⊆ A)).card = _
      rw [card_filter_powersetCard_subset B T l (hb.1.trans hRT) (hb.2 ▸ hkl), hb.2]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; simp [K, card_powersetCard]

private theorem checks : ∀ s : Fin 13,
    (8 * s.val.choose 3 + 15 * (s.val-1) ≤ 15 * s.val.choose 2 + 2 * s.val.choose 4) ∧
    (15 * s.val.choose 2 + 2 * s.val.choose 4 ≤ 8 * s.val.choose 3 + 20 * (s.val-1)) ∧
    (20 * s.val.choose 2 + 2 * s.val.choose 4 ≤ 9 * s.val.choose 3 + 30 * (s.val-1)) := by
  decide

end LRQuarticBarrier

open LRQuarticBarrier in
theorem Conjectures.LonelyRunner.Mod443QuarticMomentCoverBarrier : (
by
  classical
  exact
    ∀ (S : Fin 12 → Finset (Fin 443)),
      (∀ i : Fin 12, (S i).card = 43) →
      let mult : Fin 443 → ℕ := fun x => (Finset.univ.filter (fun i : Fin 12 => x ∈ S i)).card
      let U : ℕ → ℕ := fun k => ∑ x : Fin 443, (mult x).choose k
      let holes : ℕ := (Finset.univ.filter (fun x : Fin 443 => mult x = 0)).card
      let multA : Finset (Fin 12) → Fin 443 → ℕ := fun A x => (A.filter (fun i => x ∈ S i)).card
      let UA : Finset (Fin 12) → ℕ → ℕ := fun A k => ∑ x : Fin 443, (multA A x).choose k
      let F4 : Finset (Finset (Fin 12)) := (Finset.univ : Finset (Fin 12)).powersetCard 4
      (8 * U 3 + 1095 + 15 * holes ≤ 15 * U 2 + 2 * U 4) ∧
      (45 * U 2 = ∑ A ∈ F4, UA A 2) ∧
      (9 * U 3 = ∑ A ∈ F4, UA A 3) ∧
      (U 4 = ∑ A ∈ F4, UA A 4) ∧
      ((∀ x : Fin 443, ∃ i : Fin 12, x ∈ S i) →
        (15 * U 2 + 2 * U 4 ≤ 8 * U 3 + 1460) ∧
        (20 * U 2 + 2 * U 4 ≤ 9 * U 3 + 2190) ∧
        (∑ A ∈ F4, (15 * UA A 2 + 90 * UA A 4) ≤ ∑ A ∈ F4, (40 * UA A 3) + 65700) ∧
        (∑ A ∈ F4, (20 * UA A 2 + 90 * UA A 4) ≤ ∑ A ∈ F4, (45 * UA A 3) + 98550))
) := by
  classical
  intro S hS
  let m : Fin 443 → ℕ := fun x => (univ.filter (fun i : Fin 12 => x ∈ S i)).card
  let U : ℕ → ℕ := fun k => ∑ x : Fin 443, (m x).choose k
  let H : ℕ := (univ.filter (fun x : Fin 443 => m x = 0)).card
  let mA : Finset (Fin 12) → Fin 443 → ℕ := fun A x => (A.filter (fun i => x ∈ S i)).card
  let UA : Finset (Fin 12) → ℕ → ℕ := fun A k => ∑ x : Fin 443, (mA A x).choose k
  let F := (univ : Finset (Fin 12)).powersetCard 4
  have hmBound (x : Fin 443) : m x < 13 := by
    have h : m x ≤ (univ : Finset (Fin 12)).card := card_le_card (filter_subset _ _)
    simp at h
    omega
  have ht : ∑ x : Fin 443, m x = 516 := (cardOver S).trans (by simp [hS])
  have hE : (∑ x : Fin 443, (m x-1)) = 73 + H := by
    have hi (x : Fin 443) : m x - 1 + 1 = m x + (if m x = 0 then 1 else 0) := by
      split <;> omega
    have hs := sum_congr (s₁ := (univ : Finset (Fin 443))) rfl (fun x _ => hi x)
    have hsum : (∑ _x : Fin 443, (1 : ℕ)) = 443 := by simp
    rw [sum_add_distrib, sum_add_distrib, hsum, ht, ← countAsSum] at hs
    change (∑ x : Fin 443, (m x-1)) + 443 = 516 + H at hs
    omega
  have hExt (k : ℕ) (hk : k ≤ 4) : Nat.choose (12-k) (4-k) * U k = ∑ A ∈ F, UA A k := by
    rw [show U k = ∑ x, (m x).choose k by rfl, Finset.mul_sum]
    calc
      _ = ∑ x : Fin 443, ∑ A ∈ F, (mA A x).choose k := by
        apply sum_congr rfl
        intro x _
        let R : Finset (Fin 12) := univ.filter (fun i : Fin 12 => x ∈ S i)
        have hA (A : Finset (Fin 12)) : A.filter (fun i => x ∈ S i) = A ∩ R := by
          ext i
          simp [R]
        have he := rowExtension (univ : Finset (Fin 12)) R (subset_univ _) k 4 hk
        change Nat.choose (12-k) (4-k) * R.card.choose k = _
        rw [mul_comm]
        change _ = ∑ A ∈ F, (A.filter (fun i => x ∈ S i)).card.choose k
        simp only [hA]
        rw [card_univ, Fintype.card_fin] at he
        exact he.symm
      _ = _ := Finset.sum_comm
  have e2 : 45 * U 2 = ∑ A ∈ F, UA A 2 := hExt 2 (by decide)
  have e3 : 9 * U 3 = ∑ A ∈ F, UA A 3 := hExt 3 (by decide)
  have e4 : U 4 = ∑ A ∈ F, UA A 4 := by simpa using hExt 4 (by decide)
  have hlo : 8*U 3+1095+15*H ≤ 15*U 2+2*U 4 := by
    have h := sum_le_sum (s := (univ : Finset (Fin 443)))
      (fun x _ => (checks ⟨m x, hmBound x⟩).1)
    simp only [sum_add_distrib, ← Finset.mul_sum, hE] at h
    change 8*U 3 + 15*(73+H) ≤ 15*U 2 + 2*U 4 at h
    omega
  change (8 * U 3 + 1095 + 15 * H ≤ 15 * U 2 + 2 * U 4) ∧
    (45 * U 2 = ∑ A ∈ F, UA A 2) ∧ (9 * U 3 = ∑ A ∈ F, UA A 3) ∧
    (U 4 = ∑ A ∈ F, UA A 4) ∧ _
  refine ⟨hlo,e2,e3,e4,?_⟩
  intro hc
  have hzero : H = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,hi⟩ := hc x
    have hx' : m x = 0 := (mem_filter.mp hx).2
    have hp : 0 < m x := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    omega
  have h1 : 15 * U 2 + 2 * U 4 ≤ 8 * U 3 + 1460 := by
    have h := sum_le_sum (s := (univ : Finset (Fin 443)))
      (fun x _ => (checks ⟨m x, hmBound x⟩).2.1)
    simp only [sum_add_distrib, ← Finset.mul_sum, hE, hzero] at h
    change 15*U 2 + 2*U 4 ≤ 8*U 3 + 1460 at h
    exact h
  have h2 : 20 * U 2 + 2 * U 4 ≤ 9 * U 3 + 2190 := by
    have h := sum_le_sum (s := (univ : Finset (Fin 443)))
      (fun x _ => (checks ⟨m x, hmBound x⟩).2.2)
    simp only [sum_add_distrib, ← Finset.mul_sum, hE, hzero] at h
    change 20*U 2 + 2*U 4 ≤ 9*U 3 + 2190 at h
    exact h
  change (15 * U 2 + 2 * U 4 ≤ 8 * U 3 + 1460) ∧
    (20 * U 2 + 2 * U 4 ≤ 9 * U 3 + 2190) ∧
    (∑ A ∈ F, (15 * UA A 2 + 90 * UA A 4) ≤ ∑ A ∈ F, (40 * UA A 3) + 65700) ∧
    (∑ A ∈ F, (20 * UA A 2 + 90 * UA A 4) ≤ ∑ A ∈ F, (45 * UA A 3) + 98550)
  refine ⟨h1,h2,?_,?_⟩ <;>
    simp only [sum_add_distrib, ← Finset.mul_sum, ← e2, ← e3, ← e4] <;> omega
