import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MarkRow
open Finset

theorem trunc : ∀ (k : ℕ) (v u : Fin k → ℝ) (a b e t : ℝ),
    let U : Finset (Fin k) := Finset.univ
    let V := fun A : Finset (Fin k) => ∑ i ∈ A, v i
    let sets := U.powerset
    0 < a → a < b → 1/3 < b → 0 < t → t ≤ a → a + 2*t ≤ e →
    (∀ i, 0 < v i ∧ 0 < u i ∧ u i ≤ a ∧ (v i < b → v i + 2*u i ≤ e)) →
    2*b < V U → V U ≤ 1 →
    let F := fun s x : ℝ => (max 0 (1-x/s))^3
    let H := fun s => ∑ A ∈ sets, (-1 : ℝ)^A.card * F s (V A)
    let T := U.filter (fun i => v i < a)
    T = ∅ → ∀ s : ℝ, 0 < s → s ≤ a → H s = 1 := by
  intro k v u a b e t U V sets _ _ _ _ _ _ hv _ _ F H T hT s hs hsa
  unfold H
  rw [sum_eq_single ∅]
  · simp [V, F]
  · intro A hA hn
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hn
    have hai : a ≤ v i := le_of_not_gt fun h => by
      have hm : i ∈ T := mem_filter.mpr ⟨mem_univ _, h⟩
      rw [hT] at hm
      exact notMem_empty i hm
    have hV : s ≤ V A := hsa.trans (hai.trans
      (single_le_sum (f := v) (fun j _ => (hv j).1.le) hi))
    have h0 := sub_nonpos.mpr ((one_le_div hs).mpr hV)
    simp [F, max_eq_left h0]
  · intro h
    exact (h (mem_powerset.mpr (empty_subset U))).elim

end MarkRow

open Finset
namespace MarkRow

theorem small : (by
  classical
  exact ∀ (k : ℕ) (v u : Fin k → ℝ) (a b e t : ℝ),
    let U : Finset (Fin k) := Finset.univ
    let V := fun A : Finset (Fin k) => ∑ i ∈ A, v i
    let sets := U.powerset
    0 < a → a < b → 1/3 < b → 0 < t → t ≤ a → a + 2*t ≤ e →
    (∀ i, 0 < v i ∧ 0 < u i ∧ u i ≤ a ∧ (v i < b → v i + 2*u i ≤ e)) →
    2*b < V U → V U ≤ 1 →
    let F := fun s x : ℝ => (max 0 (1-x/s))^3
    let H := fun s => ∑ A ∈ sets, (-1 : ℝ)^A.card * F s (V A)
    let T := U.filter (fun i => v i < a)
    let B := U.filter (fun i => a ≤ v i ∧ v i < b)
    let G := ((T.card : ℝ)-1)*(H t)^2 + ∑ i ∈ B, (H (u i))^2
    (T = ∅ → ∀ s : ℝ, 0 < s → s ≤ a → H s = 1) →
    (k = 1 → G = -1) ∧ (k = 2 → G = if ∀ i, b ≤ v i then -1 else 0)) := by
  classical
  intro k v u a b e t U V sets ha hab _ ht hta _ hv hV _ F H T B G hH
  let S := U.filter fun i => v i < b
  have hcard (hk : k ≤ 2) : S.card < k := by
    by_contra! h
    have hU : U.card = k := by simp [U]
    have heq : S = U := eq_of_subset_of_card_le (filter_subset _ _) (hU.le.trans h)
    have hbound : V U ≤ ∑ _i ∈ U, b := by
      refine sum_le_sum fun i hi => ?_
      have hi' : i ∈ S := heq.symm ▸ hi
      exact (mem_filter.mp hi').2.le
    rw [sum_const, nsmul_eq_mul, hU] at hbound
    have hk' : (k:ℝ) ≤ 2 := by exact_mod_cast hk
    exact (not_le_of_gt hV) (hbound.trans (mul_le_mul_of_nonneg_right hk' (ha.trans hab).le))
  have gall (h : ∀ i, b ≤ v i) : G = -1 := by
    have hT : T = ∅ := eq_empty_of_forall_notMem fun i hi =>
      (not_lt_of_ge (hab.le.trans (h i))) (mem_filter.mp hi).2
    have hB : B = ∅ := eq_empty_of_forall_notMem fun i hi =>
      (not_lt_of_ge (h i)) (mem_filter.mp hi).2.2
    simp [G, hT, hB, hH hT t ht hta]
  constructor
  · intro hk
    apply gall
    intro i
    by_contra! hi
    have hpos : 0 < S.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have := hcard (by omega)
    omega
  · intro hk
    split
    · exact gall ‹∀ i, b ≤ v i›
    · rename_i hno
      push Not at hno
      obtain ⟨i,hi⟩ := hno
      have hc := hcard hk.le
      have huni (x : Fin k) (hx : v x < b) : x = i :=
        card_le_one.mp (show S.card ≤ 1 by omega) x (mem_filter.mpr ⟨mem_univ _,hx⟩)
          i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      by_cases h : v i < a
      · have hT : T = {i} := eq_singleton_iff_unique_mem.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,h⟩, fun x hx => huni x ((mem_filter.mp hx).2.trans hab)⟩
        have hB : B = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨_,hax,hxb⟩ := mem_filter.mp hx
          exact (not_le_of_gt h) (huni x hxb ▸ hax)
        simp [G, hT, hB]
      · have hB : B = {i} := eq_singleton_iff_unique_mem.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,not_lt.mp h, hi⟩, fun x hx => huni x (mem_filter.mp hx).2.2⟩
        have hT : T = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          have hxa := (mem_filter.mp hx).2
          exact h (huni x (hxa.trans hab) ▸ hxa)
        norm_num [G, hT, hB, hH hT t ht hta, hH hT (u i) (hv i).2.1 (hv i).2.2.1]

end MarkRow

namespace MarkRow
open Finset

theorem union_bound :
    ∀ (k : ℕ) (v u : Fin k → ℝ) (a b e t : ℝ),
    let U : Finset (Fin k) := Finset.univ
    let V := fun A : Finset (Fin k) => ∑ i ∈ A, v i
    let sets := U.powerset
    0 < a → a < b → 1/3 < b → 0 < t → t ≤ a → a + 2*t ≤ e →
    (∀ i, 0 < v i ∧ 0 < u i ∧ u i ≤ a ∧ (v i < b → v i + 2*u i ≤ e)) →
    2*b < V U → V U ≤ 1 →
    let F := fun s x : ℝ => (max 0 (1-x/s))^3
    let H := fun s => ∑ A ∈ sets, (-1 : ℝ)^A.card * F s (V A)
    let T := U.filter (fun i => v i < a)
    let B := U.filter (fun i => a ≤ v i ∧ v i < b)
    let _G := ((T.card : ℝ)-1)*(H t)^2 + ∑ i ∈ B, (H (u i))^2
    ∀ i ∈ B, ∀ A ∈ sets, ∀ D ∈ sets,
       F (u i) (V A) ≠ 0 → F (u i) (V D) ≠ 0 → v i + V (A ∪ D) ≤ e := by
  intro k v u a b e t U V sets _ _ _ _ _ _ hv _ _ F H T B _G i hi A _ D _ hA hD
  have hcap := (hv i).2.2.2 (mem_filter.mp hi).2.2
  have active (C : Finset (Fin k)) (hc : F (u i) (V C) ≠ 0) : V C < u i := by
    by_contra! h
    have hdiv : 1 ≤ V C / u i := (le_div_iff₀ (hv i).2.1).mpr (by simpa using h)
    apply hc
    dsimp [F]
    rw [max_eq_left (sub_nonpos.mpr hdiv)]
    norm_num
  have hsum : V (A ∪ D) + V (A ∩ D) = V A + V D := sum_union_inter
  have hpos : 0 ≤ V (A ∩ D) := sum_nonneg fun j _ => (hv j).1.le
  linarith only [hcap, hsum, hpos, active A hA, active D hD]

end MarkRow

theorem Conjectures.Goldbach.FixedEvenAdaptiveDivisorSquareMarkerSign : (by
  classical
  exact ∀ (k : ℕ) (v u : Fin k → ℝ) (a b e t : ℝ),
    let U : Finset (Fin k) := Finset.univ
    let V := fun A : Finset (Fin k) => ∑ i ∈ A, v i
    let sets := U.powerset
    0 < a → a < b → 1/3 < b → 0 < t → t ≤ a → a + 2*t ≤ e →
    (∀ i, 0 < v i ∧ 0 < u i ∧ u i ≤ a ∧ (v i < b → v i + 2*u i ≤ e)) →
    2*b < V U → V U ≤ 1 →
    let F := fun s x : ℝ => (max 0 (1-x/s))^3
    let H := fun s => ∑ A ∈ sets, (-1 : ℝ)^A.card * F s (V A)
    let T := U.filter (fun i => v i < a)
    let B := U.filter (fun i => a ≤ v i ∧ v i < b)
    let G := ((T.card : ℝ)-1)*(H t)^2 + ∑ i ∈ B, (H (u i))^2
    (k = 1 → G = -1) ∧ (k = 2 → G = if ∀ i, b ≤ v i then -1 else 0) ∧
    (3 ≤ k → 0 ≤ G) ∧
    (∀ i ∈ B, ∀ A ∈ sets, ∀ D ∈ sets,
       F (u i) (V A) ≠ 0 → F (u i) (V D) ≠ 0 → v i + V (A ∪ D) ≤ e)) := by
  intro k v u a b e t U V sets ha hab hb ht hta he hv hlow hhigh F H T B G
  have hc : T = ∅ → ∀ s : ℝ, 0 < s → s ≤ a → H s = 1 :=
    MarkRow.trunc k v u a b e t ha hab hb ht hta he hv hlow hhigh
  obtain ⟨h1, h2⟩ := MarkRow.small k v u a b e t ha hab hb ht hta he hv hlow hhigh hc
  refine ⟨h1, h2, ?_, MarkRow.union_bound k v u a b e t ha hab hb ht hta he hv hlow hhigh⟩
  intro hk
  by_cases hT : T = ∅
  · have hB : B.Nonempty := by
      by_contra hem
      have hlarge : ∀ i, b ≤ v i := by
        intro i
        by_contra! hi
        have hai : a ≤ v i := by
          by_contra! hh
          have hm : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hh⟩
          simp [hT] at hm
        exact hem ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai, hi⟩⟩
      have hsum : (k : ℝ) * b ≤ V U := by
        have h := Finset.sum_le_sum (s := U) (f := fun _ => b) (g := v) (fun i _ => hlarge i)
        simpa [V, U, Finset.sum_const, nsmul_eq_mul] using h
      have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hcard : (1 : ℝ) ≤ B.card := by exact_mod_cast (show 1 ≤ B.card from Finset.card_pos.mpr hB)
    have hu : ∀ i, H (u i) = 1 := fun i => hc hT (u i) (hv i).2.1 (hv i).2.2.1
    dsimp only [G]
    simp only [hT, Finset.card_empty, Nat.cast_zero, hc hT t ht hta, hu,
      one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  · have htcard : (1 : ℝ) ≤ T.card := by
      exact_mod_cast (show 1 ≤ T.card from Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT))
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr htcard) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
