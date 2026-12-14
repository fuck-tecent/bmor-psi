import Mathlib

/-
SPDX-License-Identifier: MIT
Formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/erdos782/Erdos782.lean
Adapted for Goldbach.

MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ”Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ”AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Finset

namespace Erdos782

 
def IsSq (n : ℤ) : Prop := ∃ m : ℤ, n = m * m

 
lemma card_subsetSums_ge {ι : Type*} [DecidableEq ι] (b : ι → ℤ) (hb : ∀ i, 0 < b i)
    (R : Finset ι) :
    R.card + 1 ≤ (R.powerset.image (fun J => ∑ i ∈ J, b i)).card := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert a R ha ih =>
    set S := R.powerset.image (fun J => ∑ i ∈ J, b i) with hS
    have hsub : insert (∑ i ∈ R, b i + b a) S ⊆
        (insert a R).powerset.image (fun J => ∑ i ∈ J, b i) := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · refine mem_image.2 ⟨insert a R, by simp, ?_⟩
        rw [sum_insert ha, add_comm]
      · obtain ⟨J, hJ, rfl⟩ := mem_image.1 hx
        refine mem_image.2 ⟨J, ?_, rfl⟩
        exact mem_powerset.2 ((mem_powerset.1 hJ).trans (subset_insert _ _))
    have hnot : (∑ i ∈ R, b i + b a) ∉ S := by
      intro h
      obtain ⟨J, hJ, hJs⟩ := mem_image.1 h
      have : ∑ i ∈ J, b i ≤ ∑ i ∈ R, b i :=
        sum_le_sum_of_subset_of_nonneg (mem_powerset.1 hJ) (fun i _ _ => (hb i).le)
      linarith [hb a]
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hnot] at h1
    rw [card_insert_of_notMem ha]
    omega

lemma isSq_mul {m n : ℤ} (hm : IsSq m) (hn : IsSq n) : IsSq (m * n) := by
  obtain ⟨u, rfl⟩ := hm
  obtain ⟨v, rfl⟩ := hn
  exact ⟨u * v, by ring⟩

 
lemma main_case (B : ℕ)
    (hB : ∀ a₁ a₂ : ℤ, 0 < a₁ → a₁ < a₂ → ∀ T : Finset ℤ,
      (∀ x ∈ T, 0 ≤ x ∧ IsSq ((x ^ 2 + a₁) * (x ^ 2 + a₂) * (x ^ 2 + a₁ + a₂))) →
        T.card ≤ B)
    {d : ℕ} (a₀ : ℤ) (b : Fin d → ℤ) (hb : ∀ i, 0 < b i)
    (hcube : ∀ I : Finset (Fin d), IsSq (a₀ + ∑ i ∈ I, b i))
    (i j : Fin d) (hij : b i < b j) : d ≤ B + 1 := by
  have hne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  set R : Finset (Fin d) := (univ.erase i).erase j with hR
  have hiR : i ∉ R := by simp [hR]
  have hjR : j ∉ R := by simp [hR]
  have hRcard : R.card = d - 2 := by
    rw [hR, card_erase_of_mem (by simp [Ne.symm hne]), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  set S := R.powerset.image (fun J => ∑ l ∈ J, b l) with hS
  have hScard : R.card + 1 ≤ S.card := card_subsetSums_ge b hb R
  set T := S.image (fun s => Int.sqrt (a₀ + s)) with hT
  
  have hroot : ∀ s ∈ S, Int.sqrt (a₀ + s) * Int.sqrt (a₀ + s) = a₀ + s := by
    intro s hs
    obtain ⟨J, -, rfl⟩ := mem_image.1 hs
    obtain ⟨m, hm⟩ := hcube J
    rw [hm, Int.sqrt_eq]
    rcases Int.natAbs_eq m with h | h <;> nth_rewrite 3 [h] <;> nth_rewrite 4 [h] <;> ring
  have hinj : Set.InjOn (fun s => Int.sqrt (a₀ + s)) S := by
    intro s hs t ht hst
    have h1 := hroot s hs
    have h2 := hroot t ht
    simp only at hst
    rw [hst] at h1
    linarith
  have hTcard : T.card = S.card := card_image_of_injOn hinj
  have hTgood : ∀ x ∈ T, 0 ≤ x ∧
      IsSq ((x ^ 2 + b i) * (x ^ 2 + b j) * (x ^ 2 + b i + b j)) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    refine ⟨Int.sqrt_nonneg _, ?_⟩
    obtain ⟨J, hJ, rfl⟩ := mem_image.1 hs
    have hJR := mem_powerset.1 hJ
    have hiJ : i ∉ J := fun h => hiR (hJR h)
    have hjJ : j ∉ J := fun h => hjR (hJR h)
    have hsq : Int.sqrt (a₀ + ∑ l ∈ J, b l) ^ 2 = a₀ + ∑ l ∈ J, b l := by
      rw [sq]; exact hroot _ hs
    rw [hsq]
    have e1 := hcube (insert i J)
    have e2 := hcube (insert j J)
    have e3 := hcube (insert i (insert j J))
    rw [sum_insert hiJ] at e1
    rw [sum_insert hjJ] at e2
    have hijJ : i ∉ insert j J := by
      rw [mem_insert]; push Not; exact ⟨hne, hiJ⟩
    rw [sum_insert hijJ, sum_insert hjJ] at e3
    refine isSq_mul (isSq_mul ?_ ?_) ?_
    · convert e1 using 1; ring
    · convert e2 using 1; ring
    · convert e3 using 1; ring
  have hTB := hB (b i) (b j) (hb i) hij T hTgood
  have hd2 : 2 ≤ d := by
    have : (2 : ℕ) ≤ (univ : Finset (Fin d)).card := by
      have : ({i, j} : Finset (Fin d)) ⊆ univ := subset_univ _
      have h := card_le_card this
      rwa [card_pair hne] at h
    simpa using this
  omega


 
theorem cube_dim_le (B : ℕ)
    (hB : ∀ a₁ a₂ : ℤ, 0 < a₁ → a₁ < a₂ → ∀ T : Finset ℤ,
      (∀ x ∈ T, 0 ≤ x ∧ IsSq ((x ^ 2 + a₁) * (x ^ 2 + a₂) * (x ^ 2 + a₁ + a₂))) →
        T.card ≤ B)
    (hFermat : ∀ a r : ℤ, 0 < r → IsSq a → IsSq (a + r) → IsSq (a + 2 * r) →
      IsSq (a + 3 * r) → False)
    {d : ℕ} (a₀ : ℤ) (b : Fin d → ℤ) (hb : ∀ i, 0 < b i)
    (hcube : ∀ I : Finset (Fin d), IsSq (a₀ + ∑ i ∈ I, b i)) :
    d ≤ max (B + 1) 2 := by
  by_cases hall : ∀ i j, b i = b j
  · 
    by_contra hd
    have h3 : 3 ≤ d := by omega
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let i2 : Fin d := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    set r := b i0
    have e0 := hcube ∅
    have e1 := hcube {i0}
    have e2 := hcube {i0, i1}
    have e3 := hcube {i0, i1, i2}
    rw [sum_empty, add_zero] at e0
    rw [sum_singleton] at e1
    rw [sum_pair h01, hall i1 i0] at e2
    rw [sum_insert (by simp [h01, h02]), sum_pair h12, hall i1 i0, hall i2 i0] at e3
    exact hFermat a₀ r (hb i0) e0 e1 (by convert e2 using 1; ring)
      (by convert e3 using 1; ring)
  · push Not at hall
    obtain ⟨i, j, hij⟩ := hall
    rcases lt_or_gt_of_ne hij with h | h
    · exact le_max_of_le_left (main_case B hB a₀ b hb hcube i j h)
    · exact le_max_of_le_left (main_case B hB a₀ b hb hcube j i h)

end Erdos782
