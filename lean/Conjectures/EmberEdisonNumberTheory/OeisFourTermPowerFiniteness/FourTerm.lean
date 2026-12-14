import Mathlib

/-
SPDX-License-Identifier: MIT
Formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/four_term/FourTerm.lean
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

noncomputable section
namespace FourTermEquation

namespace Arithmetic.LevelSeven.NumberFieldForm
open NumberField Height Module
open IsDedekindDomain

def count {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)

end Arithmetic.LevelSeven.NumberFieldForm

namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven.NumberFieldForm

def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe 29 N c x

end Arithmetic.PlaneOctic

def Bound : Prop :=
  Arithmetic.PlaneOctic.OffLines

def Statement : Prop :=
  Bound

end FourTermEquation

 

namespace FourTermFromAlpoge

open FourTermEquation FourTermEquation.Arithmetic.PlaneOctic
open FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm
open NumberField Height IsDedekindDomain

 
def IsSigns (c : Fin 4 → ℤ) : Prop := ∀ i, c i = 1 ∨ c i = -1

lemma cast_inv_eq (c : Fin 4 → ℤ) (hc : IsSigns c) :
    (((↑) : ℤ → ℚ) ∘ c)⁻¹ = ((↑) : ℤ → ℚ) ∘ c := by
  funext i
  simp only [Pi.inv_apply, Function.comp_apply]
  rcases hc i with h | h <;> rw [h] <;> norm_num

lemma gcd_signs (c : Fin 4 → ℤ) (hc : IsSigns c) : Finset.univ.gcd c = 1 := by
  have h0 : Finset.univ.gcd c ∣ c 0 := Finset.gcd_dvd (Finset.mem_univ 0)
  have h1 : Finset.univ.gcd c ∣ 1 := by
    rcases hc 0 with h | h
    · rwa [h] at h0
    · rw [h] at h0; exact dvd_neg.mp h0
  have := Finset.normalize_gcd (s := (Finset.univ : Finset (Fin 4))) (f := c)
  rw [normalize_eq_one.mpr (isUnit_of_dvd_one h1)] at this
  exact this.symm

lemma iSup_abs_signs (c : Fin 4 → ℤ) (hc : IsSigns c) : (⨆ i, |c i|) = 1 := by
  have : (fun i => |c i|) = fun _ => (1 : ℤ) := by
    funext i; rcases hc i with h | h <;> simp [h]
  rw [this, ciSup_const]

lemma logHeight_inv_signs (c : Fin 4 → ℤ) (hc : IsSigns c) :
    logHeight ((((↑) : ℤ → ℚ) ∘ c)⁻¹) = 0 := by
  rw [cast_inv_eq c hc, Rat.logHeight_eq_max_abs_of_gcd_eq_one (gcd_signs c hc),
    iSup_abs_signs c hc]
  simp

lemma count_signs (c : Fin 4 → ℤ) (hc : IsSigns c) :
    count (fun v : HeightOneSpectrum (𝓞 ℚ) => ∃ i, v.valuation ℚ ((((↑) : ℤ → ℚ) ∘ c) i) ≠ 1) = 0 := by
  classical
  unfold count
  have hP : ∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ ∃ i, v.valuation ℚ ((((↑) : ℤ → ℚ) ∘ c) i) ≠ 1 := by
    rintro v ⟨i, hi⟩
    apply hi
    rcases hc i with h | h <;> simp [h]
  apply finsum_eq_zero_of_forall_eq_zero
  intro v
  rw [finsum_eq_if, if_neg (hP v)]


 
lemma core (h : FourTermEquation.Statement) {N : ℕ} (hN7 : 7 ≤ N) (hN8 : N ≠ 8)
    (c : Fin 4 → ℤ) (hc : IsSigns c) (x : Fin 4 → ℤ)
    (hsum : ∑ i, c i * x i ^ N = 0)
    (hpair : ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) :
    (N : ℝ) * logHeight (((↑) : ℤ → ℚ) ∘ x) ≤ (ack 13 30 : ℝ) := by
  have hcQ : ∀ i, (((↑) : ℤ → ℚ) ∘ c) i ≠ 0 := by
    intro i; rcases hc i with h | h <;> simp [h]
  have hsumQ : ∑ i, (((↑) : ℤ → ℚ) ∘ c) i * (((↑) : ℤ → ℚ) ∘ x) i ^ N = 0 := by
    simp only [Function.comp_apply]; exact_mod_cast hsum
  have hpairQ : ∀ i j, i ≠ j → (((↑) : ℤ → ℚ) ∘ c) i * (((↑) : ℤ → ℚ) ∘ x) i ^ N +
      (((↑) : ℤ → ℚ) ∘ c) j * (((↑) : ℤ → ℚ) ∘ x) j ^ N ≠ 0 := by
    intro i j hij
    simp only [Function.comp_apply]; exact_mod_cast hpair i j hij
  have H := h ℚ N hN7 hN8 _ _ hcQ hsumQ hpairQ
  unfold HeightLe at H
  rw [logHeight_inv_signs c hc, count_signs c hc, Module.finrank_self, NumberField.discr_rat] at H
  rw [mul_zero, zero_add, zero_add, Int.cast_one, abs_one, Real.log_one, add_zero, mul_one] at H
  exact H

 
lemma core_primitive (h : FourTermEquation.Statement) {N : ℕ} (hN7 : 7 ≤ N) (hN8 : N ≠ 8)
    (c : Fin 4 → ℤ) (hc : IsSigns c) (x : Fin 4 → ℤ)
    (hsum : ∑ i, c i * x i ^ N = 0)
    (hpair : ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0)
    (hgcd : Finset.univ.gcd x = 1) :
    (N : ℝ) * Real.log (((⨆ i, |x i|) : ℤ) : ℝ) ≤ (ack 13 30 : ℝ) := by
  have H := core h hN7 hN8 c hc x hsum hpair
  rwa [Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd] at H

 
lemma no_small (c y : Fin 4 → ℤ) (hc : IsSigns c) {N : ℕ} (hN : 0 < N)
    (hsum : ∑ i, c i * y i ^ N = 0)
    (hpair : ∀ i j, i ≠ j → c i * y i ^ N + c j * y j ^ N ≠ 0)
    (hsmall : ∀ i, |y i| ≤ 1) : False := by
  have ht : ∀ i, c i * y i ^ N = -1 ∨ c i * y i ^ N = 0 ∨ c i * y i ^ N = 1 := by
    intro i
    have hy : y i = -1 ∨ y i = 0 ∨ y i = 1 := by
      have := hsmall i; rw [abs_le] at this; omega
    rcases hy with h | h | h <;> rcases hc i with h' | h' <;> rw [h, h']
    · rcases neg_one_pow_eq_or ℤ N with e | e <;> rw [e] <;> norm_num
    · rcases neg_one_pow_eq_or ℤ N with e | e <;> rw [e] <;> norm_num
    · rw [zero_pow hN.ne']; norm_num
    · rw [zero_pow hN.ne']; norm_num
    · norm_num
    · norm_num
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  have p01 := hpair 0 1 (by decide)
  have p02 := hpair 0 2 (by decide)
  have p03 := hpair 0 3 (by decide)
  have p12 := hpair 1 2 (by decide)
  have p13 := hpair 1 3 (by decide)
  have p23 := hpair 2 3 (by decide)
  rw [Fin.sum_univ_four] at hsum
  omega

 
lemma primitive_part (c x : Fin 4 → ℤ) {N : ℕ} (hN : 0 < N)
    (hsum : ∑ i, c i * x i ^ N = 0)
    (hpair : ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) :
    ∃ y : Fin 4 → ℤ, Finset.univ.gcd y = 1 ∧ (∑ i, c i * y i ^ N = 0) ∧
      (∀ i j, i ≠ j → c i * y i ^ N + c j * y j ^ N ≠ 0) ∧ ∀ i, |y i| ≤ |x i| := by
  obtain ⟨y, hxy, hy⟩ := Finset.extract_gcd x (Finset.univ_nonempty (α := Fin 4))
  have hd0 : Finset.univ.gcd x ≠ 0 := by
    intro hd
    rw [Finset.gcd_eq_zero_iff] at hd
    apply hpair 0 1 (by decide)
    rw [hd 0 (Finset.mem_univ _), hd 1 (Finset.mem_univ _)]
    simp [zero_pow hN.ne']
  set d := Finset.univ.gcd x with hd
  have hx : ∀ i, x i = d * y i := fun i => hxy i (Finset.mem_univ i)
  have hdN : d ^ N ≠ 0 := pow_ne_zero _ hd0
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · have : ∑ i, c i * x i ^ N = d ^ N * ∑ i, c i * y i ^ N := by
      rw [Finset.mul_sum]; congr 1; funext i; rw [hx i, mul_pow]; ring
    rw [this] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hdN
  · intro i j hij hyij
    apply hpair i j hij
    rw [hx i, hx j, mul_pow, mul_pow]
    linear_combination d ^ N * hyij
  · intro i
    rw [hx i, abs_mul]
    have : 1 ≤ |d| := Int.one_le_abs hd0
    nlinarith [abs_nonneg (y i)]


 
theorem no_solution_large (h : FourTermEquation.Statement) {N : ℕ}
    (hN : (ack 13 30 : ℝ) < N * Real.log 2)
    (c : Fin 4 → ℤ) (hc : IsSigns c) (x : Fin 4 → ℤ)
    (hsum : ∑ i, c i * x i ^ N = 0)
    (hpair : ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) : False := by
  have hA : (30 : ℝ) < (ack 13 30 : ℝ) := by exact_mod_cast lt_ack_right 13 30
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hN9 : 9 ≤ N := by
    by_contra hlt
    have hN8 : (N : ℝ) ≤ 8 := by exact_mod_cast (show N ≤ 8 by omega)
    have : (N : ℝ) * Real.log 2 ≤ 8 * 1 :=
      mul_le_mul hN8 hl1.le hl0.le (by norm_num)
    linarith
  obtain ⟨y, hg, hs, hp, -⟩ := primitive_part c x (by omega) hsum hpair
  have H := core_primitive h (by omega) (by omega) c hc y hs hp hg
  
  have hbig : ∃ i, 2 ≤ |y i| := by
    by_contra hno
    push Not at hno
    exact no_small c y hc (by omega) hs hp (fun i => by have := hno i; omega)
  obtain ⟨i, hi⟩ := hbig
  have hM : (2 : ℤ) ≤ ⨆ j, |y j| := hi.trans (Finite.le_ciSup_of_le i le_rfl)
  have hMR : (2 : ℝ) ≤ (((⨆ j, |y j|) : ℤ) : ℝ) := by exact_mod_cast hM
  have hlog : Real.log 2 ≤ Real.log (((⨆ j, |y j|) : ℤ) : ℝ) :=
    Real.log_le_log (by norm_num) hMR
  have : (N : ℝ) * Real.log 2 ≤ (N : ℝ) * Real.log (((⨆ j, |y j|) : ℤ) : ℝ) :=
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)
  linarith



 
theorem primitive_solutions_finite (h : FourTermEquation.Statement) {N : ℕ} (hN7 : 7 ≤ N)
    (hN8 : N ≠ 8) (c : Fin 4 → ℤ) (hc : IsSigns c) :
    {x : Fin 4 → ℤ | Finset.univ.gcd x = 1 ∧ (∑ i, c i * x i ^ N = 0) ∧
      ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0}.Finite := by
  generalize hA : (ack 13 30 : ℝ) = A
  refine (Set.Finite.pi (t := fun _ : Fin 4 => Set.Icc (-⌈Real.exp (A / N)⌉) ⌈Real.exp (A / N)⌉)
    (fun _ => Set.finite_Icc _ _)).subset ?_
  rintro x ⟨hg, hs, hp⟩
  have H := core_primitive h hN7 hN8 c hc x hs hp hg
  rw [hA] at H
  simp only [Set.mem_univ_pi, Set.mem_Icc]
  intro i
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have habs : |x i| ≤ ⌈Real.exp (A / N)⌉ := by
    rcases eq_or_ne (x i) 0 with h0 | h0
    · rw [h0, abs_zero]
      exact Int.ceil_nonneg (Real.exp_pos _).le
    · have h1 : (1 : ℤ) ≤ |x i| := Int.one_le_abs h0
      have hle : |x i| ≤ ⨆ j, |x j| := Finite.le_ciSup_of_le i le_rfl
      have hxR : (0 : ℝ) < ((|x i| : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < |x i| by omega)
      have hleR : ((|x i| : ℤ) : ℝ) ≤ (((⨆ j, |x j|) : ℤ) : ℝ) := by exact_mod_cast hle
      have hlog : Real.log ((|x i| : ℤ) : ℝ) ≤ A / N := by
        rw [le_div_iff₀ hNpos]
        calc Real.log ((|x i| : ℤ) : ℝ) * N
            ≤ Real.log (((⨆ j, |x j|) : ℤ) : ℝ) * N :=
              mul_le_mul_of_nonneg_right (Real.log_le_log hxR hleR) hNpos.le
          _ = N * Real.log (((⨆ j, |x j|) : ℤ) : ℝ) := mul_comm _ _
          _ ≤ A := H
      have hexp : ((|x i| : ℤ) : ℝ) ≤ Real.exp (A / N) := by
        rw [← Real.log_le_iff_le_exp hxR]; exact hlog
      have := Int.le_ceil (Real.exp (A / N))
      exact_mod_cast hexp.trans this
  exact abs_le.mp habs

end FourTermFromAlpoge
