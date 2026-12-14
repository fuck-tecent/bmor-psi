import Conjectures.EmberEdisonNumberTheory.OeisLindelofDirichletFromGrh.Littlewood
import Conjectures.EmberEdisonNumberTheory.OeisLindelofZetaStripBound.Crude

/-
SPDX-License-Identifier: MIT
Adapted from markprizmic1-source/oeis-conjecture-proofs.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/d8f3b6f06e7462ff68f4ef4a4bb251174a681e3c/LindelofGRH/Dirichlet.lean

MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section
open Complex Metric Set Filter Topology Finset ComplexConjugate

noncomputable section

 


def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

namespace LindelofGRH

open LindelofRH EtaZeta

variable {N : ℕ} [NeZero N]

 

lemma sum_range_eq_sum_univ (χ : DirichletCharacter ℂ N) :
    ∑ j ∈ range N, χ (j : ZMod N) = ∑ a : ZMod N, χ a := by
  apply Finset.sum_nbij' (fun j : ℕ => (j : ZMod N)) (fun a : ZMod N => a.val)
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro a ha
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro a _
    rfl

lemma sum_block_eq_zero {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (k : ℕ) :
    ∑ j ∈ range N, χ ((k * N + j + 1 : ℕ) : ZMod N) = 0 := by
  have h1 : ∀ j : ℕ, ((k * N + j + 1 : ℕ) : ZMod N) = ((j + 1 : ℕ) : ZMod N) := by
    intro j
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
  simp_rw [h1]
  have h2 := Finset.sum_range_succ (fun j : ℕ => χ (j : ZMod N)) N
  have h3 := Finset.sum_range_succ' (fun j : ℕ => χ (j : ZMod N)) N
  have hN : χ ((N : ℕ) : ZMod N) = χ ((0 : ℕ) : ZMod N) := by
    rw [ZMod.natCast_self, Nat.cast_zero]
  have h4 : ∑ j ∈ range N, χ ((j + 1 : ℕ) : ZMod N) = ∑ j ∈ range N, χ (j : ZMod N) := by
    have h5 := h2.symm.trans h3
    rw [hN] at h5
    exact (add_right_cancel h5).symm
  rw [h4, sum_range_eq_sum_univ]
  exact MulChar.sum_eq_zero_of_ne_one hχ

 

 
lemma norm_cpow_sub_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) {s : ℂ} (hs : 0 < s.re) :
    ‖(b : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) * (b - a) := by
  have ha0 : 0 < a := by linarith
  have hs0 : -s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hderiv : ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-s - 1)) (Icc a b) x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (by linarith [hx.1]) hs0).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico a b, ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx0]
    gcongr
    have : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos ha0 hx.1 (by linarith)
  exact norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b ⟨hab, le_rfl⟩

 
def block (χ : DirichletCharacter ℂ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ range N, χ ((k * N + j + 1 : ℕ) : ZMod N) * ((k * N + j + 1 : ℕ) : ℂ) ^ (-s)

 
def Lser (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := ∑' k : ℕ, block χ k s

lemma block_eq_sub {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    block χ k s = ∑ j ∈ range N, χ ((k * N + j + 1 : ℕ) : ZMod N) *
      (((k * N + j + 1 : ℕ) : ℂ) ^ (-s) - ((k * N + 1 : ℕ) : ℂ) ^ (-s)) := by
  unfold block
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_block_eq_zero hχ k, zero_mul, sub_zero]

lemma norm_block_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖block χ k s‖ ≤ N * (N * (‖s‖ * ((k : ℝ) + 1) ^ (-(s.re + 1)))) := by
  rw [block_eq_sub hχ]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hterm : ∀ j ∈ range N, ‖χ ((k * N + j + 1 : ℕ) : ZMod N) *
      (((k * N + j + 1 : ℕ) : ℂ) ^ (-s) - ((k * N + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
      N * (‖s‖ * ((k : ℝ) + 1) ^ (-(s.re + 1))) := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    rw [norm_mul]
    have hχn : ‖χ ((k * N + j + 1 : ℕ) : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have ha1 : (1 : ℝ) ≤ ((k * N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (k * N)
    have hab : ((k * N + 1 : ℕ) : ℝ) ≤ ((k * N + j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k * N + 1 ≤ k * N + j + 1)
    have hmv := norm_cpow_sub_le ha1 hab hs
    have eb : ((k * N + j + 1 : ℕ) : ℂ) = ((((k * N + j + 1 : ℕ) : ℝ)) : ℂ) := by push_cast; ring
    have ea : ((k * N + 1 : ℕ) : ℂ) = ((((k * N + 1 : ℕ) : ℝ)) : ℂ) := by push_cast; ring
    rw [eb, ea]
    have hba : ((k * N + j + 1 : ℕ) : ℝ) - ((k * N + 1 : ℕ) : ℝ) ≤ N := by
      push_cast
      have : (j : ℝ) ≤ N := by exact_mod_cast hjN.le
      linarith
    have hba0 : 0 ≤ ((k * N + j + 1 : ℕ) : ℝ) - ((k * N + 1 : ℕ) : ℝ) := by linarith
    have hk1 : (k : ℝ) + 1 ≤ ((k * N + 1 : ℕ) : ℝ) := by
      push_cast
      have : (k : ℝ) ≤ k * N := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      linarith
    have hapow : ((k * N + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) ≤ ((k : ℝ) + 1) ^ (-(s.re + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hk1 (by linarith)
    have h1 : ‖s‖ * ((k * N + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) ≤ ‖s‖ * ((k : ℝ) + 1) ^ (-(s.re + 1)) :=
      mul_le_mul_of_nonneg_left hapow (norm_nonneg _)
    have h2 : ‖s‖ * ((k * N + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) *
        (((k * N + j + 1 : ℕ) : ℝ) - ((k * N + 1 : ℕ) : ℝ)) ≤
        ‖s‖ * ((k : ℝ) + 1) ^ (-(s.re + 1)) * N :=
      mul_le_mul h1 hba hba0 (by positivity)
    calc ‖χ ((k * N + j + 1 : ℕ) : ZMod N)‖ *
          ‖(((((k * N + j + 1 : ℕ) : ℝ)) : ℂ)) ^ (-s) - (((((k * N + 1 : ℕ) : ℝ)) : ℂ)) ^ (-s)‖
        ≤ 1 * (‖s‖ * ((k * N + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) *
          (((k * N + j + 1 : ℕ) : ℝ) - ((k * N + 1 : ℕ) : ℝ))) :=
          mul_le_mul hχn hmv (norm_nonneg _) zero_le_one
      _ ≤ N * (‖s‖ * ((k : ℝ) + 1) ^ (-(s.re + 1))) := by
          rw [one_mul]
          linarith
  calc ‖∑ j ∈ range N, χ ((k * N + j + 1 : ℕ) : ZMod N) *
        (((k * N + j + 1 : ℕ) : ℂ) ^ (-s) - ((k * N + 1 : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑ j ∈ range N, ‖χ ((k * N + j + 1 : ℕ) : ZMod N) *
        (((k * N + j + 1 : ℕ) : ℂ) ^ (-s) - ((k * N + 1 : ℕ) : ℂ) ^ (-s))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range N, N * (‖s‖ * ((k : ℝ) + 1) ^ (-(s.re + 1))) := Finset.sum_le_sum hterm
    _ = N * (N * (‖s‖ * ((k : ℝ) + 1) ^ (-(s.re + 1)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma block_differentiable (χ : DirichletCharacter ℂ N) (k : ℕ) :
    Differentiable ℂ (block χ k) := by
  intro s
  unfold block
  apply DifferentiableAt.fun_sum
  intro j _
  apply DifferentiableAt.const_mul
  exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))

lemma summable_rpow_succ {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(1 + δ))) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (show -(1 + δ) < -1 by linarith))
  simpa [Nat.cast_add, Nat.cast_one] using this

lemma Lser_differentiableAt {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s₀ : ℂ}
    (hs₀ : 0 < s₀.re) : DifferentiableAt ℂ (Lser χ) s₀ := by
  set δ := s₀.re / 2 with hδ
  set B := ‖s₀‖ + 1 with hB
  let V : Set ℂ := {s | δ < s.re ∧ ‖s‖ < B}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hs₀V : s₀ ∈ V := ⟨by simp only [hδ]; linarith, by simp only [hB]; linarith⟩
  have hδ0 : 0 < δ := by simp only [hδ]; linarith
  have hsum : Summable (fun k : ℕ => (N : ℝ) * (N * (B * ((k : ℝ) + 1) ^ (-(1 + δ))))) :=
    (((summable_rpow_succ hδ0).mul_left B).mul_left _).mul_left _
  have hdiff : DifferentiableOn ℂ (Lser χ) V := by
    refine differentiableOn_tsum_of_summable_norm hsum
      (fun k => (block_differentiable χ k).differentiableOn) hV (fun k w hw => ?_)
    refine (norm_block_le hχ k (by linarith [hw.1])).trans ?_
    have h1 : ((k : ℝ) + 1) ^ (-(w.re + 1)) ≤ ((k : ℝ) + 1) ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        (by linarith [hw.1])
    have h2 : ‖w‖ * ((k : ℝ) + 1) ^ (-(w.re + 1)) ≤ B * ((k : ℝ) + 1) ^ (-(1 + δ)) :=
      mul_le_mul hw.2.le h1 (by positivity) (by positivity)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hN0) hN0
  exact hdiff.differentiableAt (hV.mem_nhds hs₀V)

 
lemma Lser_eq_LSeries (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    Lser χ s = LSeries (χ ·) s := by
  have h0 : HasSum (LSeries.term (χ ·) s) (LSeries (χ ·) s) :=
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
  have h1 : HasSum (fun n => LSeries.term (χ ·) s (n + 1)) (LSeries (χ ·) s) := by
    have := (hasSum_nat_add_iff' 1).mpr h0
    rwa [Finset.sum_range_one, LSeries.term_zero, sub_zero] at this
  have h2 : HasSum (fun p : ℕ × Fin N => LSeries.term (χ ·) s (p.1 * N + p.2 + 1))
      (LSeries (χ ·) s) := by
    have := (Equiv.hasSum_iff (Nat.divModEquiv N).symm).mpr h1
    simpa [Function.comp_def, Nat.divModEquiv_symm_apply] using this
  have h3 := h2.prod_fiberwise
    (fun k => hasSum_fintype (fun j : Fin N => LSeries.term (χ ·) s (k * N + j + 1)))
  have h4 : ∀ k : ℕ, ∑ j : Fin N, LSeries.term (χ ·) s (k * N + j + 1) = block χ k s := by
    intro k
    rw [Fin.sum_univ_eq_sum_range (fun j => LSeries.term (χ ·) s (k * N + j + 1)) N]
    unfold block
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LSeries.term_of_ne_zero (by omega), div_eq_mul_inv, ← Complex.cpow_neg]
  simp_rw [h4] at h3
  exact h3.tsum_eq

 
lemma LFunction_eq_Lser {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = Lser χ s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
  have hgd : DifferentiableOn ℂ (Lser χ) {z : ℂ | 0 < z.re} :=
    fun z hz => (Lser_differentiableAt hχ hz).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (Lser χ) {z : ℂ | 0 < z.re} := hgd.analyticOnNhd hU
  have hz0 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    show (0 : ℝ) < (2 : ℂ).re
    norm_num
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 2] Lser χ := by
    have hmem : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
      show (1 : ℝ) < (2 : ℂ).re
      norm_num
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz, Lser_eq_LSeries χ hz]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc hz0 hev hs

 
def K₂ : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + (1 / 10 : ℝ)))

lemma one_le_K₂ : 1 ≤ K₂ := by
  have h := (summable_rpow_succ (δ := 1 / 10) (by norm_num)).le_tsum 0 (fun j _ => by positivity)
  simpa [K₂] using h

 
lemma LFunction_norm_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 10 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ N * (N * (‖s‖ * K₂)) := by
  rw [LFunction_eq_Lser hχ (by linarith)]
  have hsum0 := summable_rpow_succ (δ := 1 / 10) (by norm_num)
  have hterm : ∀ k : ℕ, ‖block χ k s‖ ≤
      N * (N * (‖s‖ * ((k : ℝ) + 1) ^ (-(1 + (1 / 10 : ℝ))))) := by
    intro k
    refine (norm_block_le hχ k (by linarith)).trans ?_
    have h1 : ((k : ℝ) + 1) ^ (-(s.re + 1)) ≤ ((k : ℝ) + 1) ^ (-(1 + (1 / 10 : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        (by linarith)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) hN0) hN0
  have hsum : Summable (fun k : ℕ => (N : ℝ) * (N * (‖s‖ * ((k : ℝ) + 1) ^ (-(1 + (1 / 10 : ℝ)))))) :=
    ((hsum0.mul_left _).mul_left _).mul_left _
  have hn : Summable (fun k => ‖block χ k s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  calc ‖Lser χ s‖ ≤ ∑' k, ‖block χ k s‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k : ℕ, (N : ℝ) * (N * (‖s‖ * ((k : ℝ) + 1) ^ (-(1 + (1 / 10 : ℝ))))) :=
        hn.tsum_le_tsum hterm hsum
    _ = N * (N * (‖s‖ * K₂)) := by rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]; rfl

 

omit [NeZero N] in
lemma norm_term_le_rpow (χ : DirichletCharacter ℂ N) (s : ℂ) (n : ℕ) :
    ‖LSeries.term (χ ·) s n‖ ≤ if n = 0 then 0 else (n : ℝ) ^ (-s.re) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · exact le_rfl
  · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [Real.rpow_neg hn'.le, div_eq_mul_inv]
    have := DirichletCharacter.norm_le_one χ (n : ZMod N)
    have hpos : 0 ≤ ((n : ℝ) ^ s.re)⁻¹ := by positivity
    nlinarith

 
lemma norm_LSeries_le_Mz (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 5 / 4 ≤ s.re) :
    ‖LSeries (χ ·) s‖ ≤ Mz := by
  have hmaj : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
    have h := Real.summable_nat_rpow.mpr (show (-(5 / 4 : ℝ)) < -1 by norm_num)
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) h
    split_ifs
    · positivity
    · exact le_rfl
  have hterm : ∀ n : ℕ, ‖LSeries.term (χ ·) s n‖ ≤
      if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
    intro n
    refine (norm_term_le_rpow χ s n).trans ?_
    split_ifs with hn
    · exact le_rfl
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hn : Summable (fun n => ‖LSeries.term (χ ·) s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj
  have hMz : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(5 / 4 : ℝ))) = Mz := by
    rw [hmaj.tsum_eq_zero_add]
    simp only [if_true, zero_add, Nat.succ_ne_zero, if_false, Nat.cast_add, Nat.cast_one]
    rfl
  calc ‖LSeries (χ ·) s‖ ≤ ∑' n, ‖LSeries.term (χ ·) s n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(5 / 4 : ℝ))) :=
        hn.tsum_le_tsum hterm hmaj
    _ = Mz := hMz

 
lemma norm_LSeries_ge (χ : DirichletCharacter ℂ N) (t : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖LSeries (χ ·) (2 + t * I)‖ := by
  set c : ℂ := 2 + t * I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re χ (s := c) (by rw [hcre]; norm_num)
  have htail : HasSum (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    simpa [Finset.sum_range_succ] using this
  have hterm : ∀ n : ℕ, ‖LSeries.term (χ ·) c (n + 2)‖ ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    intro n
    refine (norm_term_le_rpow χ c (n + 2)).trans ?_
    rw [if_neg (by omega), hcre, Real.rpow_neg (by positivity), one_div]
    norm_cast
  have hn : Summable (fun n : ℕ => ‖LSeries.term (χ ·) c (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm htail.summable
  have hsplit : LSeries (χ ·) c =
      LSeries.term (χ ·) c 1 + ∑' n : ℕ, LSeries.term (χ ·) c (n + 2) := by
    have e1 : LSeries (χ ·) c = LSeries.term (χ ·) c 0 +
        ∑' n : ℕ, LSeries.term (χ ·) c (n + 1) := hsum.tsum_eq_zero_add
    have hsum1 : Summable (fun n : ℕ => LSeries.term (χ ·) c (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsum
    have e2 : ∑' n : ℕ, LSeries.term (χ ·) c (n + 1) = LSeries.term (χ ·) c (0 + 1) +
        ∑' n : ℕ, LSeries.term (χ ·) c (n + 1 + 1) := hsum1.tsum_eq_zero_add
    rw [e1, e2, LSeries.term_zero, zero_add, zero_add]
  have h1 : LSeries.term (χ ·) c 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp
  set X := ∑' n : ℕ, LSeries.term (χ ·) c (n + 2) with hX
  have hXle : ‖X‖ ≤ Real.pi ^ 2 / 6 - 1 :=
    (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hterm htail.summable).trans
      htail.tsum_eq.le)
  rw [hsplit, h1]
  have key := norm_add_le ((1 : ℂ) + X) (-X)
  rw [add_neg_cancel_right, norm_one, norm_neg] at key
  linarith

 

lemma norm_euler_factor_le {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ 2 ^ N.primeFactors.card := by
  calc ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖
      ≤ ∏ p ∈ N.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ _p ∈ N.primeFactors, (2 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro p hp
        have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
        have h1 : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
          rw [Complex.norm_natCast_cpow_of_pos hp0]
          apply Real.rpow_le_one_of_one_le_of_nonpos hp1
          simp only [Complex.neg_re]
          linarith
        calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
    _ = 2 ^ N.primeFactors.card := Finset.prod_const _

 
lemma zeta_crude' : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * (|s.im| + 5) := by
  obtain ⟨C, hC0, hC⟩ := zeta_crude
  refine ⟨C, hC0, fun s h1 h2 h3 => ?_⟩
  rcases le_or_gt 0 s.im with him | him
  · rw [abs_of_nonneg him] at h3 ⊢
    exact hC s h1 h2 h3
  · rw [abs_of_neg him] at h3 ⊢
    have hc := hC (conj s) (by simpa using h1) (by simpa using h2) (by simpa using h3)
    rw [riemannZeta_conj, RCLike.norm_conj] at hc
    simpa using hc

 

 
lemma LFunction_crude (χ : DirichletCharacter ℂ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
      ‖DirichletCharacter.LFunction χ s‖ ≤ C * (|s.im| + 5) := by
  by_cases hχ : χ = 1
  · subst hχ
    obtain ⟨C, hC0, hC⟩ := zeta_crude'
    refine ⟨2 ^ N.primeFactors.card * C, by positivity, fun s h1 h2 h3 => ?_⟩
    have hs1 : s ≠ 1 := by
      intro h
      rw [h] at h3
      simp at h3
      linarith
    have e := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs1
    rw [show DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s =
      DirichletCharacter.LFunctionTrivChar N s from rfl, e, norm_mul, mul_assoc]
    exact mul_le_mul (norm_euler_factor_le (by linarith)) (hC s h1 h2 h3) (norm_nonneg _)
      (by positivity)
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hK₂ : (0 : ℝ) < K₂ := by linarith [one_le_K₂]
    refine ⟨N * (N * K₂), mul_pos hNpos (mul_pos hNpos hK₂), fun s h1 h2 h3 => ?_⟩
    refine (LFunction_norm_le hχ (by linarith)).trans ?_
    have hs : ‖s‖ ≤ |s.im| + 5 := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s.re)] at this
      linarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hK := one_le_K₂
    calc (N : ℝ) * (N * (‖s‖ * K₂)) = N * (N * K₂) * ‖s‖ := by ring
      _ ≤ N * (N * K₂) * (|s.im| + 5) := mul_le_mul_of_nonneg_left hs (by positivity)

lemma ne_one_of_one_lt_im {s : ℂ} (h : 1 < s.im) : s ≠ 1 := by
  intro h1
  rw [h1, Complex.one_im] at h
  linarith

 
lemma hyp_upper (hGRH : DirichletLNonvanishingRightOfHalf) (χ : DirichletCharacter ℂ N) :
    Hyp (DirichletCharacter.LFunction χ) where
  diff s _ hs := DirichletCharacter.differentiableAt_LFunction χ s (Or.inl (ne_one_of_one_lt_im hs))
  ne s hre him := hGRH N χ s hre (Or.inr (ne_one_of_one_lt_im him))
  upper s hs _ := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by linarith)]
    exact norm_LSeries_le_Mz χ hs
  lower t _ := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by simp)]
    exact norm_LSeries_ge χ t
  crude := by
    obtain ⟨C, hC0, hC⟩ := LFunction_crude χ
    refine ⟨C, hC0, fun s h1 h2 h3 => ?_⟩
    have h3' : 2 ≤ |s.im| := by rw [abs_of_nonneg (by linarith)]; exact h3
    have := hC s h1 h2 h3'
    rwa [abs_of_nonneg (by linarith)] at this

 

lemma hyp_lower (hGRH : DirichletLNonvanishingRightOfHalf) (χ : DirichletCharacter ℂ N) :
    Hyp (fun s => conj (DirichletCharacter.LFunction χ (conj s))) where
  diff s _ hs := by
    have hs1 : conj s ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    have h := (DirichletCharacter.differentiableAt_LFunction χ (conj s) (Or.inl hs1)).conj_conj
    simpa [Function.comp_def] using h
  ne s hre him := by
    have hs1 : conj s ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    have h := hGRH N χ (conj s) (by simpa using hre) (Or.inr hs1)
    intro h0
    exact h ((map_eq_zero _).mp h0)
  upper s hs _ := by
    rw [RCLike.norm_conj, DirichletCharacter.LFunction_eq_LSeries χ (by simp; linarith)]
    exact norm_LSeries_le_Mz χ (by simpa using hs)
  lower t _ := by
    have e : conj ((2 : ℂ) + t * I) = 2 + ((-t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [RCLike.norm_conj, e, DirichletCharacter.LFunction_eq_LSeries χ (by simp)]
    exact norm_LSeries_ge χ (-t)
  crude := by
    obtain ⟨C, hC0, hC⟩ := LFunction_crude χ
    refine ⟨C, hC0, fun s h1 h2 h3 => ?_⟩
    have h3' : 2 ≤ |(conj s).im| := by
      rw [Complex.conj_im, abs_neg, abs_of_nonneg (by linarith)]
      exact h3
    have := hC (conj s) (by simpa using h1) (by simpa using h2) h3'
    rw [RCLike.norm_conj]
    rwa [Complex.conj_im, abs_neg, abs_of_nonneg (by linarith)] at this

end LindelofGRH
