import Mathlib

/-
SPDX-License-Identifier: MIT
Formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/erdos52/Erdos52.lean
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

namespace ErdosSzemeredi

noncomputable section

namespace Corollaries.SumProduct

open Finset Module

open scoped Pointwise Classical

def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

end Corollaries.SumProduct

end

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

noncomputable section

namespace Corollaries.SumProduct.ExplicitConstantsForm

open Finset Module AbcStatement

open scoped Pointwise Classical

def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    (A.card) ≤ N → (B.card) ≤ N → (C.card) ≤ N → N₀ d n ≤ N →
    ((A.card) * (B.card) : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < (A + B).card ∨ ((A.card) * (C.card) : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < (A * C).card

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    ((A.card) : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max ((sums h A).card : ℝ) ((prods h A).card : ℝ)

def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end Corollaries.SumProduct.ExplicitConstantsForm

end

def Statement : Prop :=
  Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧ Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms


end ErdosSzemeredi

 

namespace Erdos52FromAlpoge

open Finset ErdosSzemeredi.Corollaries.SumProduct
open scoped Pointwise


 
def Erdos52Statement : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
    (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε)

section transport
variable {M N : Type} [DecidableEq N]

lemma sums_image [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N) (h : ℕ) (A : Finset M) :
    (sums h (A.image f) : Set N) = f '' (sums h A : Set M) := by
  ext y
  simp only [sums, coe_image, Set.mem_image, mem_coe, mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    choose g hg hgx using hx
    exact ⟨∑ i, g i, ⟨g, hg, rfl⟩, by simp [map_sum, hgx]⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨fun i => f (g i), fun i => ⟨g i, hg i, rfl⟩, by simp [map_sum]⟩

lemma prods_image [CommMonoid M] [CommMonoid N] (f : M →* N) (h : ℕ) (A : Finset M) :
    (prods h (A.image f) : Set N) = f '' (prods h A : Set M) := by
  ext y
  simp only [prods, coe_image, Set.mem_image, mem_coe, mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    choose g hg hgx using hx
    exact ⟨∏ i, g i, ⟨g, hg, rfl⟩, by simp [map_prod, hgx]⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨fun i => f (g i), fun i => ⟨g i, hg i, rfl⟩, by simp [map_prod]⟩

end transport

lemma sums_two_coe (A : Finset ℤ) : (sums 2 A : Set ℤ) = (A : Set ℤ) + (A : Set ℤ) := by
  ext y
  simp only [sums, coe_image, Set.mem_image, mem_coe, Fintype.mem_piFinset, Set.mem_add,
    Fin.sum_univ_two]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x 0, hx 0, x 1, hx 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a, b], fun i => by fin_cases i <;> simpa, by simp⟩

lemma prods_two_coe (A : Finset ℤ) : (prods 2 A : Set ℤ) = (A : Set ℤ) * (A : Set ℤ) := by
  ext y
  simp only [prods, coe_image, Set.mem_image, mem_coe, Fintype.mem_piFinset, Set.mem_mul,
    Fin.prod_univ_two]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x 0, hx 0, x 1, hx 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a, b], fun i => by fin_cases i <;> simpa, by simp⟩

lemma card_sums_two (A : Finset ℤ) : (sums 2 A).card = (A + A).card := by
  congr 1; apply Finset.coe_injective; rw [sums_two_coe, Finset.coe_add]

lemma card_prods_two (A : Finset ℤ) : (prods 2 A).card = (A * A).card := by
  congr 1; apply Finset.coe_injective; rw [prods_two_coe, Finset.coe_mul]

 
lemma card_sums_cast (h : ℕ) (A : Finset ℤ) :
    (sums h (A.image (Int.castRingHom ℚ))).card = (sums h A).card := by
  have hc : ((sums h (A.image (Int.castRingHom ℚ).toAddMonoidHom)) : Set ℚ) =
      ((sums h A).image (Int.castRingHom ℚ) : Set ℚ) := by
    rw [sums_image, coe_image]; rfl
  have e : sums h (A.image (Int.castRingHom ℚ)) = (sums h A).image (Int.castRingHom ℚ) :=
    Finset.coe_injective hc
  rw [e, card_image_of_injective _ (Int.castRingHom ℚ).injective_int]

lemma card_prods_cast (h : ℕ) (A : Finset ℤ) :
    (prods h (A.image (Int.castRingHom ℚ))).card = (prods h A).card := by
  have hc : ((prods h (A.image (Int.castRingHom ℚ).toMonoidHom)) : Set ℚ) =
      ((prods h A).image (Int.castRingHom ℚ) : Set ℚ) := by
    rw [prods_image, coe_image]; rfl
  have e : prods h (A.image (Int.castRingHom ℚ)) = (prods h A).image (Int.castRingHom ℚ) :=
    Finset.coe_injective hc
  rw [e, card_image_of_injective _ (Int.castRingHom ℚ).injective_int]

lemma tower_pos (k x : ℕ) (hx : 0 < x) : 0 < ErdosSzemeredi.AbcStatement.tower k x := by
  induction k with
  | zero => simpa [ErdosSzemeredi.AbcStatement.tower]
  | succ k _ => simp [ErdosSzemeredi.AbcStatement.tower]



 
theorem many_fold_int_of_manyTerms
    (hMT : ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms)
    (m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ, A.Nonempty →
      C * (A.card : ℝ) ^ ((m : ℝ) - ε) ≤ max ((sums m A).card : ℝ) ((prods m A).card : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set c := ErdosSzemeredi.AbcStatement.tower 9 (10 ^ 9 * m ^ 4 * (n + 1) ^ 2 + 1 + 1) with hc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast tower_pos _ _ (by omega)
  refine ⟨1 / c, by positivity, fun A hA => ?_⟩
  have key := hMT m 1 n hm ℚ (by simp) (A.image (Int.castRingHom ℚ)) (hA.image _)
  rw [card_sums_cast, card_prods_cast,
    card_image_of_injective _ (Int.castRingHom ℚ).injective_int] at key
  have hA1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
  have hexp : (A.card : ℝ) ^ ((m : ℝ) - ε) ≤ (A.card : ℝ) ^ ((m : ℝ) - 1 / (n + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by
      have : (1 : ℝ) / (n + 1) ≤ ε := by
        have := hn.le; simpa [Nat.cast_add, Nat.cast_one] using this
      linarith)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc0]
  calc (A.card : ℝ) ^ ((m : ℝ) - ε) ≤ (A.card : ℝ) ^ ((m : ℝ) - 1 / (n + 1)) := hexp
    _ ≤ _ := by rw [mul_comm]; simpa [hc] using key

 
theorem many_fold_int (hES : ErdosSzemeredi.Statement) (m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ, A.Nonempty →
      C * (A.card : ℝ) ^ ((m : ℝ) - ε) ≤ max ((sums m A).card : ℝ) ((prods m A).card : ℝ) :=
  many_fold_int_of_manyTerms hES.2 m hm ε hε

 
theorem erdos_52_of_manyTerms
    (hMT : ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms) :
    Erdos52Statement := by
  intro ε hε _
  obtain ⟨C, hC, hmain⟩ := many_fold_int_of_manyTerms hMT 2 le_rfl ε hε
  refine ⟨C, hC, fun A => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [card_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by linarith)]; simp
  · have := hmain A hA
    rw [card_sums_two, card_prods_two] at this
    push_cast at this ⊢
    simpa using this


 
theorem erdos_52_of_alpoge (hES : ErdosSzemeredi.Statement) : Erdos52Statement :=
  erdos_52_of_manyTerms hES.2

end Erdos52FromAlpoge
