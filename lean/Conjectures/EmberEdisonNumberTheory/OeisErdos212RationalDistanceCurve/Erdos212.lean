import Mathlib

/-
SPDX-License-Identifier: MIT
Formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/erdos212/Erdos212.lean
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

open Set

namespace Erdos212

def Erdos212Statement : Prop :=
  ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast

def IsRationalDistanceSet (u : Set ℂ) : Prop :=
  u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range (Rat.cast : ℚ → ℝ)


example : Erdos212Statement = ∃ u : Set ℂ, Dense u ∧ IsRationalDistanceSet u := rfl

def coords (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

lemma continuous_coords : Continuous coords := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa [coords] using Complex.continuous_re
  · simpa [coords] using Complex.continuous_im

def NotZariskiDense : Prop :=
  ∀ u : Set ℂ, IsRationalDistanceSet u →
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ ∀ z ∈ u, MvPolynomial.eval (coords z) p = 0

 
def zeroSet (p : MvPolynomial (Fin 2) ℝ) : Set ℂ := {z | MvPolynomial.eval (coords z) p = 0}

lemma isClosed_zeroSet (p : MvPolynomial (Fin 2) ℝ) : IsClosed (zeroSet p) :=
  isClosed_eq ((MvPolynomial.continuous_eval p).comp continuous_coords) continuous_const


 
theorem interior_zeroSet_eq_empty {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0) :
    interior (zeroSet p) = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  apply hp
  refine MvPolynomial.funext_set
    ![Ioo (z.re - ε / 2) (z.re + ε / 2), Ioo (z.im - ε / 2) (z.im + ε / 2)]
    (fun i => by fin_cases i <;> exact Set.Ioo_infinite (by linarith)) fun x hx => ?_
  have h0 := hx 0 (mem_univ _)
  have h1 := hx 1 (mem_univ _)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo] at h0 h1
  have hmem : (⟨x 0, x 1⟩ : ℂ) ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, Complex.dist_eq]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [Complex.sub_re, Complex.sub_im]
    have ha : |x 0 - z.re| < ε / 2 := abs_sub_lt_iff.2 ⟨by linarith [h0.2], by linarith [h0.1]⟩
    have hb : |x 1 - z.im| < ε / 2 := abs_sub_lt_iff.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
    linarith
  have hzs := interior_subset (hball hmem)
  have hx' : coords ⟨x 0, x 1⟩ = x := by funext i; fin_cases i <;> rfl
  simp only [zeroSet, mem_ofPred_eq, hx'] at hzs
  simp [hzs]

 
theorem isNowhereDense_of_subset_zeroSet {u : Set ℂ} {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0)
    (hu : u ⊆ zeroSet p) : IsNowhereDense u := by
  rw [IsNowhereDense, ← subset_empty_iff, ← interior_zeroSet_eq_empty hp]
  exact interior_mono (closure_minimal hu (isClosed_zeroSet p))

 
theorem isNowhereDense_of_notZariskiDense (h : NotZariskiDense) {u : Set ℂ}
    (hu : IsRationalDistanceSet u) : IsNowhereDense u := by
  obtain ⟨p, hp0, hpu⟩ := h u hu
  exact isNowhereDense_of_subset_zeroSet hp0 hpu

 
theorem not_dense_in_open_of_notZariskiDense (h : NotZariskiDense) :
    ¬ ∃ (u : Set ℂ) (U : Set ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ closure u ∧
      u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by
  rintro ⟨u, U, hU, hne, hUu, hr⟩
  have hnd := isNowhereDense_of_notZariskiDense h hr
  rw [IsNowhereDense, ← subset_empty_iff] at hnd
  obtain ⟨z, hz⟩ := hne
  exact hnd (interior_maximal hUu hU hz)

 
theorem not_erdos_212_of_notZariskiDense (h : NotZariskiDense) :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by
  rintro ⟨u, hd, hu⟩
  exact not_dense_in_open_of_notZariskiDense h
    ⟨u, univ, isOpen_univ, univ_nonempty, hd.closure_eq ▸ subset_rfl, hu⟩


 
example (u : Set ℂ) (hu : ∀ z ∈ u, ‖z‖ = 1) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ ∀ z ∈ u, MvPolynomial.eval (coords z) p = 0 := by
  refine ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1, ?_, fun z hz => ?_⟩
  · intro h0
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℝ))) h0
    simp at this
  · have h := hu z hz
    rw [Complex.norm_eq_sqrt_sq_add_sq] at h
    have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Real.sq_sqrt (by positivity : (0:ℝ) ≤ z.re ^ 2 + z.im ^ 2)
      rw [h] at this; linarith
    simp [coords, h2]


 
def NotZariskiDenseWeak : Prop :=
  ∀ u : Set ℂ, u.Countable → IsRationalDistanceSet u → (interior (closure u)).Nonempty →
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ ∀ z ∈ u, MvPolynomial.eval (coords z) p = 0

theorem notZariskiDenseWeak_of_notZariskiDense (h : NotZariskiDense) : NotZariskiDenseWeak :=
  fun u _ hu _ => h u hu

theorem isNowhereDense_of_notZariskiDenseWeak (h : NotZariskiDenseWeak) {u : Set ℂ}
    (hu : IsRationalDistanceSet u) : IsNowhereDense u := by
  by_contra hnd
  have hne : (interior (closure u)).Nonempty := by
    rw [IsNowhereDense, ← ne_eq, ← nonempty_iff_ne_empty] at hnd; exact hnd
  obtain ⟨t, htu, htc, hut⟩ :=
    ((TopologicalSpace.isSeparable_univ_iff.2 inferInstance).mono (subset_univ u)
      ).exists_countable_dense_subset
  have hcl : closure t = closure u :=
    (closure_mono htu).antisymm (closure_minimal hut isClosed_closure)
  have ht : IsRationalDistanceSet t := Set.Pairwise.mono htu hu
  obtain ⟨p, hp0, hpt⟩ := h t htc ht (hcl ▸ hne)
  have := isNowhereDense_of_subset_zeroSet hp0 hpt
  rw [IsNowhereDense, hcl] at this
  exact hnd this

theorem not_erdos_212_of_notZariskiDenseWeak (h : NotZariskiDenseWeak) : ¬ Erdos212Statement := by
  rintro ⟨u, hd, hu⟩
  have := isNowhereDense_of_notZariskiDenseWeak h hu
  rw [IsNowhereDense, hd.closure_eq, interior_univ] at this
  exact univ_nonempty.ne_empty this

end Erdos212
