import Mathlib
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part30aGlobalWalshU2Fq

/-
This proof adapts the following public MIT-licensed project, with an explicit
coordinate equivalence for the frozen coefficient-space formulation:
https://github.com/CappuChira/fq-char2-full-chowla-collapse
Upstream revision b4f8c270fa163ae518dabe01a7c7b3b7aed1f0e8, Part30a, quadratic ANF Sarnak theorem.

MIT License

Copyright (c) 2026 CappuChira

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open scoped BigOperators

namespace GoldbachF2tQuadCoordinates

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

noncomputable def ofCoordinates (n : ℕ) (c : Fin n → K) : K[X] :=
  X^n + ∑ i : Fin n, C (c i) * X^(i : ℕ)

def coordinates (n : ℕ) : K[X] →+ (Fin n → K) where
  toFun P i := P.coeff i
  map_zero' := by ext i; exact coeff_zero _
  map_add' P Q := by ext i; exact coeff_add _ _ _

@[simp] theorem coordinates_apply (n : ℕ) (P : K[X]) (i : Fin n) :
    coordinates n P i = P.coeff i := rfl

private theorem coeff_lower (n : ℕ) (c : Fin n → K) (i : Fin n) :
    (ofCoordinates n c).coeff i = c i := by
  classical
  simp only [ofCoordinates, coeff_add, finsetSum_coeff, coeff_X_pow, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [i.isLt.ne]
  · intro j _ hj
    have hh : (i : ℕ) ≠ (j : ℕ) := fun e => hj (Fin.ext e.symm)
    simp [hh]
  · simp

private theorem aux_coeff_ge (n : ℕ) (c : Fin n → K) (j : ℕ) (hj : n ≤ j) :
    (ofCoordinates n c).coeff j = if j=n then 1 else 0 := by
  classical
  simp only [ofCoordinates, coeff_add, finsetSum_coeff, coeff_X_pow, coeff_C_mul_X_pow]
  have hh : (∑ i : Fin n, if j=(i:ℕ) then c i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hin := i.isLt
    simp [show j ≠ (i : ℕ) by omega]
  rw [hh,add_zero]

theorem ofCoordinates_monic_degree (n : ℕ) (c : Fin n → K) :
    (ofCoordinates n c).Monic ∧ (ofCoordinates n c).natDegree = n := by
  have htop : (ofCoordinates n c).coeff n = 1 := by simp [aux_coeff_ge]
  have h : (ofCoordinates n c).natDegree = n := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_)
      (le_natDegree_of_ne_zero (htop.trans_ne one_ne_zero))
    simp [aux_coeff_ge n c i hi.le,hi.ne']
  exact ⟨by rw [Monic.def,leadingCoeff,h,htop],h⟩

noncomputable def monicCoordinates (n : ℕ) :
    (Fin n → K) ≃ {P : K[X] // P.Monic ∧ P.natDegree = n} where
  toFun c := ⟨ofCoordinates n c, ofCoordinates_monic_degree n c⟩
  invFun P := coordinates n P.1
  left_inv c := funext (coeff_lower n c)
  right_inv P := by
    apply Subtype.ext
    ext j
    change (ofCoordinates n (coordinates n P.1)).coeff j = P.1.coeff j
    by_cases hj : j < n
    · exact coeff_lower n _ ⟨j,hj⟩
    · rw [aux_coeff_ge n _ j (by omega)]
      by_cases he : j=n
      · subst j
        simp only [↓reduceIte]
        have hh : P.1.coeff P.1.natDegree = 1 := coeff_natDegree.trans P.2.1.leadingCoeff
        rw [P.2.2] at hh
        exact hh.symm
      · have hh : P.1.natDegree < j := by rw [P.2.2]; omega
        rw [ite_eq_right he,coeff_eq_zero_of_natDegree_lt hh]

@[simp] theorem coordinates_ofCoordinates (n : ℕ) (c : Fin n → K) :
    coordinates n (ofCoordinates n c) = c := (monicCoordinates n).left_inv c

end GoldbachF2tQuadCoordinates


/- Desk statement; the two unused local names are renamed below.
∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial K), Function.Injective h → letI : DecidableEq K := Classical.decEq K; let q : ℕ := Fintype.card K; let muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let lamK : Polynomial K → ℤ := fun F => @ite ℤ (F = 0) (Classical.propDecidable _) 0 ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card); let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Φ : (Fin n → K) → ZMod 2), 2 ≤ n → (∀ (ds : Fin 3 → (Fin n → K)) (x : Fin n → K), (∑ ε : Fin 3 → Bool, Φ (x + ∑ j : Fin 3, if ε j then ds j else 0)) = 0) → (1 / (q : ℝ) ^ n) * |∑ c : Fin n → K, ((∏ i : Fin L, muK (monicPoly n c + h i) : ℤ) : ℝ) * (if Φ c = 0 then (1 : ℝ) else (-1 : ℝ))| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2
-/

theorem Conjectures.Goldbach.F2tExp2QuadAnfSarnak : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial K), Function.Injective h → letI : DecidableEq K := Classical.decEq K; let q : ℕ := Fintype.card K; let muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let _lamK : Polynomial K → ℤ := fun F => @ite ℤ (F = 0) (Classical.propDecidable _) 0 ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card); let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let _degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Φ : (Fin n → K) → ZMod 2), 2 ≤ n → (∀ (ds : Fin 3 → (Fin n → K)) (x : Fin n → K), (∑ ε : Fin 3 → Bool, Φ (x + ∑ j : Fin 3, if ε j then ds j else 0)) = 0) → (1 / (q : ℝ) ^ n) * |∑ c : Fin n → K, ((∏ i : Fin L, muK (monicPoly n c + h i) : ℤ) : ℝ) * (if Φ c = 0 then (1 : ℝ) else (-1 : ℝ))| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
  classical
  intro K instField instFintype instCharP L hL h hh
  obtain ⟨C, hC, hbound⟩ :=
    Char2Chowla.Part30a.thm_exp2_quad_anf_sarnak_Fq (K := K) hL h hh
  refine ⟨C, hC, ?_⟩
  intro n Φ hn hΦ
  let f : Polynomial K → ZMod 2 := fun P => Φ (GoldbachF2tQuadCoordinates.coordinates n P)
  have hf : Char2Chowla.Part30a.HasANFDegLeTwoK f := by
    rw [Char2Chowla.Part30a.hasANFDegLeTwoK_iff_anfDegreeLeK]
    intro ds x
    have he := hΦ (fun i => GoldbachF2tQuadCoordinates.coordinates n (ds i))
      (GoldbachF2tQuadCoordinates.coordinates n x)
    simpa only [f, map_add, map_sum, apply_ite, map_zero] using he
  have hmain := hbound n hn f hf
  let monicFintype : Fintype (Char2Chowla.Part27a1.MonicDegK K n) :=
    Char2Chowla.Part27a1.fintypeMonicDegK K n
  let weight (P : Polynomial K) : ℤ := ∏ i : Fin L, Char2Chowla.Part27a1.muK (P + h i)
  let sign := Char2Chowla.Part1.signZ2
  have hs :
      (∑ P : Char2Chowla.Part27a1.MonicDegK K n, weight P.1 * sign (f P.1)) =
        ∑ c : Fin n → K, weight (GoldbachF2tQuadCoordinates.ofCoordinates n c) * sign (Φ c) := by
    symm
    refine Fintype.sum_equiv (GoldbachF2tQuadCoordinates.monicCoordinates (K := K) n) _ _
      (fun c => ?_)
    change weight (GoldbachF2tQuadCoordinates.ofCoordinates n c) * sign (Φ c) =
      weight (GoldbachF2tQuadCoordinates.ofCoordinates n c) *
        sign (Φ (GoldbachF2tQuadCoordinates.coordinates n
          (GoldbachF2tQuadCoordinates.ofCoordinates n c)))
    rw [GoldbachF2tQuadCoordinates.coordinates_ofCoordinates]
  change |(1/(Fintype.card K : ℝ)^n) *
    ((∑ P : Char2Chowla.Part27a1.MonicDegK K n, weight P.1 * sign (f P.1) : ℤ) : ℝ)| ≤ _ at hmain
  rw [hs, abs_mul, abs_of_nonneg (by positivity)] at hmain
  have hcast :
      ((∑ c : Fin n → K, weight (GoldbachF2tQuadCoordinates.ofCoordinates n c) *
        sign (Φ c) : ℤ) : ℝ) =
      ∑ c : Fin n → K, (weight (GoldbachF2tQuadCoordinates.ofCoordinates n c) : ℝ) *
        (if Φ c = 0 then (1 : ℝ) else -1) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Int.cast_mul]
    congr 1
    by_cases hc : Φ c = 0 <;> simp [sign, Char2Chowla.Part1.signZ2, hc]
  rw [hcast] at hmain
  exact hmain
