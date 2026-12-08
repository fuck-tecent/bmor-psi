import Conjectures.Erdos.P1038.Part004

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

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
section
open scoped BigOperators Real
open Finset Set
namespace Erdos1038
noncomputable section
def positiveCoordinates (ι : Type*) : Set (ι → ℝ) :=
  {d | ∀ i, 0 < d i}
@[simp]
lemma mem_positiveCoordinates {ι : Type*} {d : ι → ℝ} :
    d ∈ positiveCoordinates ι ↔ ∀ i, 0 < d i := by
  rfl
lemma convex_positiveCoordinates (ι : Type*) :
    Convex ℝ (positiveCoordinates ι) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_or_eq_of_le ha with haPos | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos haPos (hx i))
      (mul_nonneg hb (hy i).le)
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab]
    simpa using! hy i
def inverseMonomial {ι : Type*} [Fintype ι]
    (γ d : ι → ℝ) : ℝ :=
  Real.exp (-(∑ i, γ i * Real.log (d i)))
lemma inverseMonomial_pos {ι : Type*} [Fintype ι]
    (γ d : ι → ℝ) : 0 < inverseMonomial γ d :=
  Real.exp_pos _
private lemma convexOn_negativeWeightedLogSum
    {ι : Type*} [Fintype ι] (γ : ι → ℝ)
    (hγ : ∀ i, 0 ≤ γ i) :
    ConvexOn ℝ (positiveCoordinates ι)
      (fun d ↦ -(∑ i, γ i * Real.log (d i))) := by
  refine ⟨convex_positiveCoordinates ι, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum :
      (∑ i, γ i *
        (a * Real.log (x i) + b * Real.log (y i))) ≤
        ∑ i, γ i * Real.log (a * x i + b * y i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2
      (hx i) (hy i) ha hb hab
    simp only [smul_eq_mul] at hlog
    exact mul_le_mul_of_nonneg_left hlog (hγ i)
  calc
    -(∑ i, γ i * Real.log (a * x i + b * y i)) ≤
        -(∑ i, γ i *
          (a * Real.log (x i) + b * Real.log (y i))) :=
      neg_le_neg hsum
    _ = a * -(∑ i, γ i * Real.log (x i)) +
        b * -(∑ i, γ i * Real.log (y i)) := by
      have hexpand :
          (∑ i, γ i *
            (a * Real.log (x i) + b * Real.log (y i))) =
            a * (∑ i, γ i * Real.log (x i)) +
              b * (∑ i, γ i * Real.log (y i)) := by
        calc
          (∑ i, γ i *
              (a * Real.log (x i) + b * Real.log (y i))) =
              ∑ i, (a * (γ i * Real.log (x i)) +
                b * (γ i * Real.log (y i))) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = (∑ i, a * (γ i * Real.log (x i))) +
              ∑ i, b * (γ i * Real.log (y i)) :=
            Finset.sum_add_distrib
          _ = _ := by rw [Finset.mul_sum, Finset.mul_sum]
      rw [hexpand]
      ring
theorem convexOn_inverseMonomial {ι : Type*} [Fintype ι]
    (γ : ι → ℝ) (hγ : ∀ i, 0 ≤ γ i) :
    ConvexOn ℝ (positiveCoordinates ι) (inverseMonomial γ) := by
  let h : (ι → ℝ) → ℝ := fun d ↦ -(∑ i, γ i * Real.log (d i))
  have hh := convexOn_negativeWeightedLogSum γ hγ
  refine ⟨convex_positiveCoordinates ι, ?_⟩
  intro x hx y hy a b ha hb hab
  change Real.exp (h (a • x + b • y)) ≤
    a • Real.exp (h x) + b • Real.exp (h y)
  calc
    Real.exp (h (a • x + b • y)) ≤
        Real.exp (a • h x + b • h y) := by
      rw [Real.exp_le_exp]
      exact hh.2 hx hy ha hb hab
    _ ≤ a • Real.exp (h x) + b • Real.exp (h y) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
private lemma convexOn_finset_sum
    {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι)
    (f : ι → E → ℝ) (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simpa using! convexOn_const (0 : ℝ) hs
  | @insert i t hi ih =>
      have hfi : ConvexOn ℝ s (f i) := hf i (Finset.mem_insert_self i t)
      have hft : ConvexOn ℝ s (fun x ↦ ∑ j ∈ t, f j x) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa [Finset.sum_insert, hi, Pi.add_apply] using! hfi.add hft
theorem convexOn_positiveCoordinates_supporting
    {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : ConvexOn ℝ (positiveCoordinates ι) f)
    {reference target : ι → ℝ}
    (href : reference ∈ positiveCoordinates ι)
    (htarget : target ∈ positiveCoordinates ι)
    {directional : ℝ}
    (hderiv : HasDerivAt
      (f ∘ AffineMap.lineMap (k := ℝ) reference target) directional 0) :
    f reference + directional ≤ f target := by
  let line : ℝ →ᵃ[ℝ] (ι → ℝ) := AffineMap.lineMap reference target
  have hline := hf.comp_affineMap line
  have hsegment : Icc (0 : ℝ) 1 ⊆ line ⁻¹' positiveCoordinates ι := by
    intro t ht i
    simp only [line, AffineMap.lineMap_apply_module, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases ht0 : t = 0
    · subst t
      simpa using! href i
    · have htPos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) (href i).le)
        (mul_pos htPos (htarget i))
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ line) :=
    hline.subset hsegment (convex_Icc 0 1)
  have hslope := hconv.le_slope_of_hasDerivAt
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_lt_one (by simpa [line] using! hderiv)
  simp only [slope, sub_zero, inv_one, one_smul, vsub_eq_sub, line,
    Function.comp_apply, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] at hslope
  linarith
def inverseMonomialDirectional {ι : Type*} [Fintype ι]
    (γ reference target : ι → ℝ) : ℝ :=
  -inverseMonomial γ reference *
    ∑ i, γ i * (target i - reference i) / reference i
lemma hasDerivAt_lineMap_coordinate
    {ι : Type*} [Fintype ι] (reference target : ι → ℝ) (i : ι) :
    HasDerivAt
      (fun t : ℝ ↦ (AffineMap.lineMap (k := ℝ) reference target t) i)
      (target i - reference i) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const
    (target i - reference i)).add_const (reference i)
  convert! h using 1
  ring
theorem hasDerivAt_inverseMonomial_line
    {ι : Type*} [Fintype ι] (γ reference target : ι → ℝ)
    (href : reference ∈ positiveCoordinates ι) :
    HasDerivAt
      (inverseMonomial γ ∘
        AffineMap.lineMap (k := ℝ) reference target)
      (inverseMonomialDirectional γ reference target) 0 := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ i, γ i * Real.log
        ((AffineMap.lineMap (k := ℝ) reference target t) i))
      (∑ i, γ i * (target i - reference i) / reference i) 0 := by
    have hs := HasDerivAt.sum (u := Finset.univ) fun i _ ↦ by
      have hnonzero :
          (AffineMap.lineMap (k := ℝ) reference target 0) i ≠ 0 := by
        simpa using! (href i).ne'
      simpa only [AffineMap.lineMap_apply_zero] using!
        ((hasDerivAt_lineMap_coordinate reference target i).log
          hnonzero).const_mul (γ i)
    convert! hs using 1
    · funext t
      simp
    · apply Finset.sum_congr rfl
      intro i hi
      ring
  have hexp := hsum.neg.exp
  convert! hexp using 1
  rw [inverseMonomialDirectional, inverseMonomial]
  simp only [Pi.neg_apply, AffineMap.lineMap_apply_zero]
  ring
theorem inverseMonomial_supporting
    {ι : Type*} [Fintype ι] (γ : ι → ℝ)
    (hγ : ∀ i, 0 ≤ γ i) {reference target : ι → ℝ}
    (href : reference ∈ positiveCoordinates ι)
    (htarget : target ∈ positiveCoordinates ι) :
    inverseMonomial γ reference +
        inverseMonomialDirectional γ reference target ≤
      inverseMonomial γ target := by
  exact convexOn_positiveCoordinates_supporting
    (convexOn_inverseMonomial γ hγ) href htarget
    (hasDerivAt_inverseMonomial_line γ reference target href)
def lagrangeMultiIndices (ι : Type*) [Fintype ι] (n : ℕ) :
    Finset (ι → Fin n) := by
  classical
  exact Finset.univ.filter fun r ↦ ∑ i, (r i : ℕ) = n - 1
def lagrangeExponent {ι : Type*} (α : ι → ℝ) (n : ℕ)
    (r : ι → Fin n) (i : ι) : ℝ :=
  (n : ℝ) * α i + (r i : ℕ)
def scaledLagrangePrefactor {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (n : ℕ) (r : ι → Fin n) : ℝ :=
  (n : ℝ)⁻¹ *
    ∏ i, (ascPochhammer ℝ (r i : ℕ)).eval ((n : ℝ) * α i) /
      ((r i : ℕ).factorial : ℝ)
def scaledLagrangeTerm {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (n : ℕ) (r : ι → Fin n) (d : ι → ℝ) : ℝ :=
  scaledLagrangePrefactor α n r *
    inverseMonomial (lagrangeExponent α n r) d
def scaledLagrangeCoefficient {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (n : ℕ) (d : ι → ℝ) : ℝ :=
  ∑ r ∈ lagrangeMultiIndices ι n, scaledLagrangeTerm α n r d
def inverseWidthOddTruncation {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (m : ℕ) (d : ι → ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range (m + 1),
    scaledLagrangeCoefficient α (2 * j + 1) d
lemma lagrangeExponent_nonneg {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i) (n : ℕ)
    (r : ι → Fin n) (i : ι) :
    0 ≤ lagrangeExponent α n r i := by
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg n) (hα i))
    (Nat.cast_nonneg (r i : ℕ))
lemma scaledLagrangePrefactor_pos {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) {n : ℕ} (hn : 0 < n)
    (r : ι → Fin n) :
    0 < scaledLagrangePrefactor α n r := by
  apply mul_pos
  · exact inv_pos.mpr (Nat.cast_pos.mpr hn)
  · apply Finset.prod_pos
    intro i hi
    apply div_pos
    · exact ascPochhammer_pos (r i : ℕ) ((n : ℝ) * α i)
        (mul_pos (Nat.cast_pos.mpr hn) (hα i))
    · exact Nat.cast_pos.mpr (Nat.factorial_pos (r i : ℕ))
theorem convexOn_scaledLagrangeTerm {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) {n : ℕ} (hn : 0 < n)
    (r : ι → Fin n) :
    ConvexOn ℝ (positiveCoordinates ι) (scaledLagrangeTerm α n r) := by
  have hmono := convexOn_inverseMonomial (lagrangeExponent α n r)
    (lagrangeExponent_nonneg α (fun i ↦ (hα i).le) n r)
  simpa only [scaledLagrangeTerm, smul_eq_mul] using!
    ConvexOn.smul (scaledLagrangePrefactor_pos α hα hn r).le hmono
theorem convexOn_scaledLagrangeCoefficient {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) {n : ℕ} (hn : 0 < n) :
    ConvexOn ℝ (positiveCoordinates ι)
      (scaledLagrangeCoefficient α n) := by
  classical
  unfold scaledLagrangeCoefficient
  exact convexOn_finset_sum (convex_positiveCoordinates ι)
    (lagrangeMultiIndices ι n) (fun r d ↦ scaledLagrangeTerm α n r d)
    fun r hr ↦ convexOn_scaledLagrangeTerm α hα hn r
theorem convexOn_inverseWidthOddTruncation {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (m : ℕ) :
    ConvexOn ℝ (positiveCoordinates ι)
      (inverseWidthOddTruncation α m) := by
  have hsum : ConvexOn ℝ (positiveCoordinates ι)
      (fun d ↦ ∑ j ∈ Finset.range (m + 1),
        scaledLagrangeCoefficient α (2 * j + 1) d) := by
    exact convexOn_finset_sum (convex_positiveCoordinates ι)
      (Finset.range (m + 1))
      (fun j d ↦ scaledLagrangeCoefficient α (2 * j + 1) d)
      fun j hj ↦ convexOn_scaledLagrangeCoefficient α hα (by omega)
  simpa only [inverseWidthOddTruncation, smul_eq_mul] using!
    ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 2) hsum
def scaledLagrangeTermDirectional {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (n : ℕ) (r : ι → Fin n)
    (reference target : ι → ℝ) : ℝ :=
  scaledLagrangePrefactor α n r *
    inverseMonomialDirectional (lagrangeExponent α n r) reference target
def scaledLagrangeCoefficientDirectional {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (n : ℕ) (reference target : ι → ℝ) : ℝ :=
  ∑ r ∈ lagrangeMultiIndices ι n,
    scaledLagrangeTermDirectional α n r reference target
def inverseWidthOddTruncationDirectional {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (m : ℕ) (reference target : ι → ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range (m + 1),
    scaledLagrangeCoefficientDirectional α (2 * j + 1)
      reference target
lemma hasDerivAt_scaledLagrangeTerm_line
    {ι : Type*} [Fintype ι] (α : ι → ℝ) (n : ℕ)
    (r : ι → Fin n) {reference target : ι → ℝ}
    (href : reference ∈ positiveCoordinates ι) :
    HasDerivAt
      (scaledLagrangeTerm α n r ∘
        AffineMap.lineMap (k := ℝ) reference target)
      (scaledLagrangeTermDirectional α n r reference target) 0 := by
  have h := (hasDerivAt_inverseMonomial_line
    (lagrangeExponent α n r) reference target href).const_mul
      (scaledLagrangePrefactor α n r)
  simpa only [scaledLagrangeTerm, scaledLagrangeTermDirectional,
    Function.comp_apply] using! h
lemma hasDerivAt_scaledLagrangeCoefficient_line
    {ι : Type*} [Fintype ι] (α : ι → ℝ) (n : ℕ)
    {reference target : ι → ℝ}
    (href : reference ∈ positiveCoordinates ι) :
    HasDerivAt
      (scaledLagrangeCoefficient α n ∘
        AffineMap.lineMap (k := ℝ) reference target)
      (scaledLagrangeCoefficientDirectional α n reference target) 0 := by
  classical
  have hs := HasDerivAt.sum (u := lagrangeMultiIndices ι n) fun r hr ↦
    hasDerivAt_scaledLagrangeTerm_line α n r (target := target) href
  convert! hs using 1
  funext t
  simp [scaledLagrangeCoefficient]
lemma hasDerivAt_inverseWidthOddTruncation_line
    {ι : Type*} [Fintype ι] (α : ι → ℝ) (m : ℕ)
    {reference target : ι → ℝ}
    (href : reference ∈ positiveCoordinates ι) :
    HasDerivAt
      (inverseWidthOddTruncation α m ∘
        AffineMap.lineMap (k := ℝ) reference target)
      (inverseWidthOddTruncationDirectional α m reference target) 0 := by
  have hs := HasDerivAt.sum (u := Finset.range (m + 1)) fun j hj ↦
    hasDerivAt_scaledLagrangeCoefficient_line α (2 * j + 1)
      (target := target) href
  have hscaled := hs.const_mul (2 : ℝ)
  convert! hscaled using 1
  funext t
  simp [inverseWidthOddTruncation]
theorem inverseWidthOddTruncation_supporting
    {ι : Type*} [Fintype ι] (α : ι → ℝ) (hα : ∀ i, 0 < α i)
    (m : ℕ) {reference target : ι → ℝ}
    (href : reference ∈ positiveCoordinates ι)
    (htarget : target ∈ positiveCoordinates ι) :
    inverseWidthOddTruncation α m reference +
        inverseWidthOddTruncationDirectional α m reference target ≤
      inverseWidthOddTruncation α m target := by
  exact convexOn_positiveCoordinates_supporting
    (convexOn_inverseWidthOddTruncation α hα m) href htarget
    (hasDerivAt_inverseWidthOddTruncation_line α m href)
def residualLagrangeAlpha {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (i : ι) : ℝ :=
  C.weight i / k
lemma residualLagrangeAlpha_pos {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {k : ℝ} (hk : 0 < k) (i : ι) :
    0 < residualLagrangeAlpha C k i :=
  div_pos (C.weight_pos i) hk
lemma sum_residualLagrangeAlpha {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) :
    ∑ i, residualLagrangeAlpha C k i = 1 / k := by
  simp only [residualLagrangeAlpha]
  rw [← Finset.sum_div, C.sum_weight]
def residualInverseWidthOddTruncation {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (m : ℕ) (d : ι → ℝ) : ℝ :=
  inverseWidthOddTruncation (residualLagrangeAlpha C k) m d
def residualInverseWidthOddTruncationDirectional
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    (k : ℝ) (m : ℕ) (reference target : ι → ℝ) : ℝ :=
  inverseWidthOddTruncationDirectional (residualLagrangeAlpha C k) m
    reference target
theorem convexOn_residualInverseWidthOddTruncation
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k : ℝ} (hk : 0 < k) (m : ℕ) :
    ConvexOn ℝ (positiveCoordinates ι)
      (residualInverseWidthOddTruncation C k m) := by
  exact convexOn_inverseWidthOddTruncation
    (residualLagrangeAlpha C k) (residualLagrangeAlpha_pos C hk) m
theorem residualInverseWidthOddTruncation_supporting
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k : ℝ} (hk : 0 < k) (m : ℕ)
    {reference target : ι → ℝ}
    (href : reference ∈ positiveCoordinates ι)
    (htarget : target ∈ positiveCoordinates ι) :
    residualInverseWidthOddTruncation C k m reference +
        residualInverseWidthOddTruncationDirectional C k m
          reference target ≤
      residualInverseWidthOddTruncation C k m target := by
  exact inverseWidthOddTruncation_supporting
    (residualLagrangeAlpha C k) (residualLagrangeAlpha_pos C hk) m
    href htarget
lemma residual_locations_mem_positiveCoordinates
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) :
    C.location ∈ positiveCoordinates ι := by
  intro i
  exact zero_lt_one.trans_le (C.location_mem i).1
theorem residualInverseWidthOddTruncation_supporting_locations
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k : ℝ} (hk : 0 < k) (m : ℕ) {reference : ι → ℝ}
    (href : reference ∈ positiveCoordinates ι) :
    residualInverseWidthOddTruncation C k m reference +
        residualInverseWidthOddTruncationDirectional C k m
          reference C.location ≤
      residualInverseWidthOddTruncation C k m C.location := by
  exact residualInverseWidthOddTruncation_supporting C hk m href
    (residual_locations_mem_positiveCoordinates C)
end
end Erdos1038
end
section
open scoped BigOperators
open Finset
noncomputable section
namespace PowerSeries
abbrev RPS := PowerSeries ℝ
private def unitOfConstantOne (phi : RPS)
    (hphi : constantCoeff phi = 1) : RPSˣ :=
  ⟨phi, phi⁻¹,
    PowerSeries.mul_inv_cancel phi (by simp [hphi]),
    PowerSeries.inv_mul_cancel phi (by simp [hphi])⟩
private lemma unitOfConstantOne_val (phi : RPS)
    (hphi : constantCoeff phi = 1) :
    ↑(unitOfConstantOne phi hphi) = phi := rfl
private lemma unitOfConstantOne_inv_val (phi : RPS)
    (hphi : constantCoeff phi = 1) :
    ↑(unitOfConstantOne phi hphi)⁻¹ = phi⁻¹ := rfl
lemma derivative_kernel (U : RPSˣ) {p : ℕ} (hp : 0 < p) :
    coeff p ((↑(U ^ (p + 1)) : RPS) *
      (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS))) = 0 := by
  change coeff p ((↑(U ^ (p + 1)) : RPS) *
      (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS))) = 0
  rw [(PowerSeries.derivative (R := ℝ)).leibniz]
  rw [show (PowerSeries.derivative (R := ℝ)) (↑(U⁻¹) : RPS) =
      -(↑(U⁻¹) : RPS) ^ 2 * (PowerSeries.derivative (R := ℝ)) (↑U : RPS) by
        exact PowerSeries.derivative_inv U,
    show (PowerSeries.derivative (R := ℝ)) (X : RPS) = 1 by
      exact PowerSeries.derivative_X]
  simp only [smul_eq_mul, mul_one, mul_add]
  rw [show (↑(U ^ (p + 1)) : RPS) *
      (X * (-((↑(U⁻¹) : RPS) ^ 2) *
        (PowerSeries.derivative (R := ℝ)) (↑U : RPS))) =
      -X * (↑(U ^ (p - 1)) : RPS) *
        (PowerSeries.derivative (R := ℝ)) (↑U : RPS) by
    rw [show p + 1 = (p - 1) + 2 by omega, pow_add]
    simp only [Units.val_pow_eq_pow_val]
    calc
      (↑(U ^ (p - 1) * U ^ 2) : RPS) *
          (X * (-((↑(U⁻¹) : RPS) ^ 2) *
            (PowerSeries.derivative (R := ℝ)) (↑U : RPS))) =
          -X * (↑(U ^ (p - 1) * U ^ 2 * (U⁻¹) ^ 2) : RPS) *
            (PowerSeries.derivative (R := ℝ)) (↑U : RPS) := by
        simp only [Units.val_pow_eq_pow_val, Units.val_mul]
        ring
      _ = _ := by simp]
  rw [show (↑(U ^ (p + 1)) : RPS) * (↑(U⁻¹) : RPS) =
      (↑(U ^ p) : RPS) by
    simp only [← Units.val_mul]
    rw [pow_succ]
    simp]
  rw [show -X * (↑(U ^ (p - 1)) : RPS) *
        (PowerSeries.derivative (R := ℝ)) (↑U : RPS) + (↑(U ^ p) : RPS) =
      (↑(U ^ p) : RPS) -
        X * ((↑(U ^ (p - 1)) : RPS) *
          (PowerSeries.derivative (R := ℝ)) (↑U : RPS)) by ring]
  rw [map_sub, show p = (p - 1) + 1 by omega, coeff_succ_X_mul]
  have hder := congrArg (coeff (p - 1))
    ((PowerSeries.derivative (R := ℝ)).leibniz_pow (a := (↑U : RPS)) p)
  change coeff (p - 1) ((PowerSeries.derivative (R := ℝ)) ((↑U : RPS) ^ p)) =
    coeff (p - 1) (p • ((↑U : RPS) ^ (p - 1)) •
      (PowerSeries.derivative (R := ℝ)) (↑U : RPS)) at hder
  rw [map_nsmul] at hder
  simp only [coeff_derivative, smul_eq_mul, nsmul_eq_mul,
    Units.val_pow_eq_pow_val] at hder ⊢
  have hp1 : p - 1 + 1 = p := by omega
  rw [hp1] at hder ⊢
  have hpCast : ((p - 1 : ℕ) : ℝ) + 1 = p := by exact_mod_cast hp1
  rw [hpCast] at hder
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  nlinarith
lemma derivative_kernel_zero (U : RPSˣ) :
    coeff 0 ((↑U : RPS) *
      (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS))) = 1 := by
  rw [(PowerSeries.derivative (R := ℝ)).leibniz]
  rw [show (PowerSeries.derivative (R := ℝ)) (↑(U⁻¹) : RPS) =
      -(↑(U⁻¹) : RPS) ^ 2 * (PowerSeries.derivative (R := ℝ)) (↑U : RPS) by
        exact PowerSeries.derivative_inv U,
    show (PowerSeries.derivative (R := ℝ)) (X : RPS) = 1 by
      exact PowerSeries.derivative_X]
  simp only [smul_eq_mul, mul_one, mul_add, map_add]
  rw [show (↑U : RPS) * (X *
        (-((↑(U⁻¹) : RPS) ^ 2) *
          (PowerSeries.derivative (R := ℝ)) (↑U : RPS))) =
      X * ((↑U : RPS) *
        (-((↑(U⁻¹) : RPS) ^ 2) *
          (PowerSeries.derivative (R := ℝ)) (↑U : RPS))) by ring,
    coeff_zero_X_mul]
  simp only [zero_add]
  rw [show (↑U : RPS) * (↑(U⁻¹) : RPS) = 1 by
    simp only [← Units.val_mul]
    simp]
  simp
lemma substitution_kernel (U : RPSˣ) {n m : ℕ} (hm : m ≤ n) :
    coeff n (((X : RPS) * (↑(U⁻¹) : RPS)) ^ m *
      ((↑(U ^ (n + 1)) : RPS) *
        (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS)))) =
      if m = n then 1 else 0 := by
  let p := n - m
  have hnp : n + 1 = m + (p + 1) := by omega
  rw [show ((X : RPS) * (↑(U⁻¹) : RPS)) ^ m *
        ((↑(U ^ (n + 1)) : RPS) *
          (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS))) =
      X ^ m * ((↑(U ^ (p + 1)) : RPS) *
        (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS))) by
    have hcancel : ((↑(U⁻¹) : RPS) ^ m) * (↑(U ^ m) : RPS) = 1 := by
      simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul]
      simp
    rw [mul_pow, hnp, pow_add]
    simp only [Units.val_pow_eq_pow_val]
    calc
      X ^ m * (↑(U⁻¹) : RPS) ^ m *
          ((↑(U ^ m) : RPS) * (↑(U ^ (p + 1)) : RPS) *
            (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS))) =
          X ^ m *
            ((((↑(U⁻¹) : RPS) ^ m) * (↑(U ^ m) : RPS)) *
              ((↑(U ^ (p + 1)) : RPS) *
                (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS)))) := by ring
      _ = _ := by
        rw [hcancel, one_mul]
        simp only [Units.val_pow_eq_pow_val]]
  rw [coeff_X_pow_mul', if_pos hm]
  by_cases hmn : m = n
  · subst m
    simpa [p] using! derivative_kernel_zero U
  · have hp : 0 < p := Nat.sub_pos_of_lt (lt_of_le_of_ne hm hmn)
    rw [if_neg hmn]
    exact derivative_kernel U hp
lemma unit_derivative_kernel_eq (U : RPSˣ) {n : ℕ} (hn : 0 < n) :
    (↑(U ^ (n + 1)) : RPS) *
        (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS)) =
      (↑(U ^ n) : RPS) - X *
        ((↑(U ^ (n - 1)) : RPS) *
          (PowerSeries.derivative (R := ℝ)) (↑U : RPS)) := by
  rw [(PowerSeries.derivative (R := ℝ)).leibniz]
  rw [show (PowerSeries.derivative (R := ℝ)) (↑(U⁻¹) : RPS) =
      -(↑(U⁻¹) : RPS) ^ 2 * (PowerSeries.derivative (R := ℝ)) (↑U : RPS) by
        exact PowerSeries.derivative_inv U,
    show (PowerSeries.derivative (R := ℝ)) (X : RPS) = 1 by
      exact PowerSeries.derivative_X]
  simp only [smul_eq_mul, mul_one, mul_add]
  rw [show (↑(U ^ (n + 1)) : RPS) *
      (X * (-((↑(U⁻¹) : RPS) ^ 2) *
        (PowerSeries.derivative (R := ℝ)) (↑U : RPS))) =
      -X * (↑(U ^ (n - 1)) : RPS) *
        (PowerSeries.derivative (R := ℝ)) (↑U : RPS) by
    rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
    simp only [Units.val_pow_eq_pow_val]
    calc
      (↑(U ^ (n - 1) * U ^ 2) : RPS) *
          (X * (-((↑(U⁻¹) : RPS) ^ 2) *
            (PowerSeries.derivative (R := ℝ)) (↑U : RPS))) =
          -X * (↑(U ^ (n - 1) * U ^ 2 * (U⁻¹) ^ 2) : RPS) *
            (PowerSeries.derivative (R := ℝ)) (↑U : RPS) := by
        simp only [Units.val_pow_eq_pow_val, Units.val_mul]
        ring
      _ = _ := by simp]
  rw [show (↑(U ^ (n + 1)) : RPS) * (↑(U⁻¹) : RPS) =
      (↑(U ^ n) : RPS) by
    simp only [← Units.val_mul]
    rw [pow_succ]
    simp]
  ring
lemma lagrange_rhs_kernel (U : RPSˣ) {n : ℕ} (hn : 0 < n) :
    coeff (n - 1) ((↑(U ^ (n + 1)) : RPS) *
        (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS))) =
      (n : ℝ)⁻¹ * coeff (n - 1) (↑(U ^ n) : RPS) := by
  rw [unit_derivative_kernel_eq U hn, map_sub]
  by_cases hn1 : n = 1
  · subst n
    norm_num [coeff_zero_X_mul]
  · have hn2 : 2 ≤ n := by omega
    rw [show n - 1 = (n - 2) + 1 by omega, coeff_succ_X_mul]
    have hder := congrArg (coeff (n - 2))
      ((PowerSeries.derivative (R := ℝ)).leibniz_pow (a := (↑U : RPS)) n)
    change coeff (n - 2) ((PowerSeries.derivative (R := ℝ)) ((↑U : RPS) ^ n)) =
      coeff (n - 2) (n • ((↑U : RPS) ^ (n - 1)) •
        (PowerSeries.derivative (R := ℝ)) (↑U : RPS)) at hder
    rw [map_nsmul] at hder
    simp only [coeff_derivative, smul_eq_mul, nsmul_eq_mul,
      Units.val_pow_eq_pow_val] at hder ⊢
    have hnidx : n - 2 + 1 = n - 1 := by omega
    rw [hnidx] at hder
    have hnCast : ((n - 2 : ℕ) : ℝ) + 1 = (n - 1 : ℕ) := by
      exact_mod_cast hnidx
    rw [hnCast] at hder
    rw [hnidx]
    have hnidx2 : n - 1 + 1 = n := by omega
    have hnCast2 : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      exact_mod_cast hnidx2
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    calc
      ((coeff (n - 1)) ((↑U : RPS) ^ n) -
          (coeff (n - 2)) ((↑U : RPS) ^ (n - 1) *
            (PowerSeries.derivative (R := ℝ)) (↑U : RPS))) * (n : ℝ) =
          (coeff (n - 1)) ((↑U : RPS) ^ n) * n -
            n * (coeff (n - 2)) ((↑U : RPS) ^ (n - 1) *
              (PowerSeries.derivative (R := ℝ)) (↑U : RPS)) := by ring
      _ = (coeff (n - 1)) ((↑U : RPS) ^ n) * n -
          (coeff (n - 1)) ((↑U : RPS) ^ n) * (n - 1 : ℕ) := by
        rw [hder]
      _ = (coeff (n - 1)) ((↑U : RPS) ^ n) := by
        rw [← hnCast2]
        ring
lemma subst_kernel_coeff (U : RPSˣ) (w : RPS) (n : ℕ) :
    coeff n ((w.subst (X * (↑(U⁻¹) : RPS))) *
        ((↑(U ^ (n + 1)) : RPS) *
          (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS)))) =
      coeff n w := by
  let f : RPS := X * (↑(U⁻¹) : RPS)
  let K : RPS := (↑(U ^ (n + 1)) : RPS) *
    (PowerSeries.derivative (R := ℝ)) f
  let tail : RPS := mk fun i ↦ coeff (i + (n + 1)) w
  have hf0 : constantCoeff f = 0 := by
    simp [f]
  let hf : PowerSeries.HasSubst f :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hwdecomp : w = tail * X ^ (n + 1) + (trunc (n + 1) w : RPS) := by
    simpa [tail] using! eq_shift_mul_X_pow_add_trunc (n + 1) w
  have htail : coeff n (((tail * X ^ (n + 1)).subst f) * K) = 0 := by
    rw [subst_mul hf, subst_pow hf, subst_X hf]
    rw [show (tail.subst f * f ^ (n + 1)) * K =
        X ^ (n + 1) *
          (tail.subst f * ((↑(U⁻¹) : RPS) ^ (n + 1)) * K) by
      dsimp [f]
      rw [mul_pow]
      ring]
    rw [coeff_X_pow_mul', if_neg (by omega)]
  have hpoly : ((trunc (n + 1) w : RPS).subst f) =
      ∑ i ∈ Finset.range (n + 1), C (coeff i w) * f ^ i := by
    rw [subst_coe hf]
    exact eval₂_trunc_eq_sum_range f C (n + 1) w
  calc
    coeff n ((w.subst (X * (↑(U⁻¹) : RPS))) *
        ((↑(U ^ (n + 1)) : RPS) *
          (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS)))) =
        coeff n ((w.subst f) * K) := by rfl
    _ = coeff n ((((tail * X ^ (n + 1)).subst f) +
          ((trunc (n + 1) w : RPS).subst f)) * K) := by
      rw [← subst_add hf, ← hwdecomp]
    _ = coeff n (((trunc (n + 1) w : RPS).subst f) * K) := by
      rw [add_mul, map_add, htail, zero_add]
    _ = coeff n ((∑ i ∈ Finset.range (n + 1),
          C (coeff i w) * f ^ i) * K) := by rw [hpoly]
    _ = ∑ i ∈ Finset.range (n + 1), coeff i w *
          (if i = n then 1 else 0) := by
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show (C (coeff i w) * f ^ i) * K =
          C (coeff i w) * (f ^ i * K) by ring, coeff_C_mul]
      congr 1
      change coeff n (((X : RPS) * (↑(U⁻¹) : RPS)) ^ i *
        ((↑(U ^ (n + 1)) : RPS) *
          (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS)))) = _
      exact substitution_kernel U (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = coeff n w := by simp
theorem lagrange_coeff_of_subst_eq_X (U : RPSˣ) (w : RPS)
    (hw : w.subst (X * (↑(U⁻¹) : RPS)) = X) {n : ℕ} (hn : 0 < n) :
    coeff n w = (n : ℝ)⁻¹ * coeff (n - 1) (↑(U ^ n) : RPS) := by
  let K : RPS := (↑(U ^ (n + 1)) : RPS) *
    (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS))
  have hmul := congrArg (fun g : RPS ↦ coeff n (g * K)) hw
  change coeff n ((w.subst (X * (↑(U⁻¹) : RPS))) *
      ((↑(U ^ (n + 1)) : RPS) *
        (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS)))) =
    coeff n (X * ((↑(U ^ (n + 1)) : RPS) *
      (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS)))) at hmul
  rw [subst_kernel_coeff U w n] at hmul
  have hx : coeff n (X * ((↑(U ^ (n + 1)) : RPS) *
        (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS)))) =
      coeff (n - 1) ((↑(U ^ (n + 1)) : RPS) *
        (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS))) := by
    let L : RPS := (↑(U ^ (n + 1)) : RPS) *
      (PowerSeries.derivative (R := ℝ)) (X * (↑(U⁻¹) : RPS))
    have hidx : n - 1 + 1 = n := by omega
    calc
      coeff n (X * L) = coeff (n - 1 + 1) (X * L) := by rw [hidx]
      _ = coeff (n - 1) L := coeff_succ_X_mul (n - 1) L
  rw [hx] at hmul
  exact hmul.trans (lagrange_rhs_kernel U hn)
noncomputable def lagrangeInverseCoeff (U : RPSˣ) (n : ℕ) : ℝ :=
  (if n = 1 then 1 else 0) -
    ∑ j : Fin n, lagrangeInverseCoeff U j *
      coeff n (((X : RPS) * (↑(U⁻¹) : RPS)) ^ (j : ℕ))
termination_by n
decreasing_by exact j.isLt
noncomputable def lagrangeInverseSeries (U : RPSˣ) : RPS :=
  mk (lagrangeInverseCoeff U)
@[simp]
lemma coeff_lagrangeInverseSeries (U : RPSˣ) (n : ℕ) :
    coeff n (lagrangeInverseSeries U) = lagrangeInverseCoeff U n := by
  simp [lagrangeInverseSeries]
@[simp]
lemma coeff_zero_lagrangeInverseSeries (U : RPSˣ) :
    coeff 0 (lagrangeInverseSeries U) = 0 := by
  rw [coeff_lagrangeInverseSeries, lagrangeInverseCoeff]
  norm_num
lemma constantCoeff_unit_inv_eq_one (U : RPSˣ)
    (hU : constantCoeff (↑U : RPS) = 1) :
    constantCoeff (↑(U⁻¹) : RPS) = 1 := by
  have hunitprod : (↑(U⁻¹) : RPS) * (↑U : RPS) = 1 := by
    simp only [← Units.val_mul]
    simp
  have hmul := congrArg constantCoeff hunitprod
  rw [map_mul, hU, mul_one, map_one] at hmul
  exact hmul
lemma coeff_forward_pow_eq_zero_of_lt (U : RPSˣ)
    {n m : ℕ} (hnm : n < m) :
    coeff n (((X : RPS) * (↑(U⁻¹) : RPS)) ^ m) = 0 := by
  rw [mul_pow, coeff_X_pow_mul', if_neg hnm.not_ge]
lemma coeff_forward_pow_diag (U : RPSˣ)
    (hU : constantCoeff (↑U : RPS) = 1) (n : ℕ) :
    coeff n (((X : RPS) * (↑(U⁻¹) : RPS)) ^ n) = 1 := by
  rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl]
  simp only [tsub_self]
  rw [coeff_zero_eq_constantCoeff, map_pow,
    constantCoeff_unit_inv_eq_one U hU, one_pow]
theorem lagrangeInverseSeries_subst_forward (U : RPSˣ)
    (hU : constantCoeff (↑U : RPS) = 1) :
    (lagrangeInverseSeries U).subst (X * (↑(U⁻¹) : RPS)) = X := by
  let f : RPS := X * (↑(U⁻¹) : RPS)
  have hf0 : constantCoeff f = 0 := by simp [f]
  let hf : PowerSeries.HasSubst f :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  ext n
  rw [coeff_subst' hf]
  rw [finsum_eq_sum_of_support_subset
    (s := Finset.range (n + 1))]
  · simp only [coeff_lagrangeInverseSeries, smul_eq_mul]
    rw [Finset.sum_range_succ]
    rw [show ∑ j ∈ Finset.range n,
          lagrangeInverseCoeff U j * coeff n (f ^ j) =
        ∑ j : Fin n, lagrangeInverseCoeff U j * coeff n (f ^ (j : ℕ)) by
      exact (Fin.sum_univ_eq_sum_range _ n).symm]
    rw [coeff_forward_pow_diag U hU]
    rw [lagrangeInverseCoeff]
    simp only [f, mul_pow, mul_one]
    rw [coeff_X]
    ring
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hmn
    have hlt : n < m := by omega
    have hz : coeff n (f ^ m) = 0 := by
      exact coeff_forward_pow_eq_zero_of_lt U hlt
    exact (Function.mem_support.mp hm) (by simp [hz])
theorem subst_forward_injective (U : RPSˣ)
    (hU : constantCoeff (↑U : RPS) = 1) :
    Function.Injective
      (fun w : RPS ↦ w.subst (X * (↑(U⁻¹) : RPS))) := by
  intro w₁ w₂ hw
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      let f : RPS := X * (↑(U⁻¹) : RPS)
      have hf0 : constantCoeff f = 0 := by simp [f]
      let hf : PowerSeries.HasSubst f :=
        PowerSeries.HasSubst.of_constantCoeff_zero' hf0
      have hsupp (w : RPS) :
          Function.support (fun m ↦ coeff m w • coeff n (f ^ m)) ⊆
            (Finset.range (n + 1) : Set ℕ) := by
        intro m hm
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hmn
        have hlt : n < m := by omega
        have hz : coeff n (f ^ m) = 0 := by
          exact coeff_forward_pow_eq_zero_of_lt U hlt
        exact (Function.mem_support.mp hm) (by simp [hz])
      have heq := congrArg (coeff n) hw
      change coeff n (w₁.subst f) = coeff n (w₂.subst f) at heq
      rw [coeff_subst' hf, coeff_subst' hf,
        finsum_eq_sum_of_support_subset
          (fun m ↦ coeff m w₁ • coeff n (f ^ m)) (hsupp w₁),
        finsum_eq_sum_of_support_subset
          (fun m ↦ coeff m w₂ • coeff n (f ^ m)) (hsupp w₂)] at heq
      simp only [smul_eq_mul] at heq
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        coeff_forward_pow_diag U hU] at heq
      have hlower :
          ∑ m ∈ Finset.range n, coeff m w₁ * coeff n (f ^ m) =
            ∑ m ∈ Finset.range n, coeff m w₂ * coeff n (f ^ m) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [ih m (Finset.mem_range.mp hm)]
      rw [hlower] at heq
      linarith
theorem lagrangeInverseSeries_fixedPoint (U : RPSˣ)
    (hU : constantCoeff (↑U : RPS) = 1) :
    lagrangeInverseSeries U =
      X * (↑U : RPS).subst (lagrangeInverseSeries U) := by
  let w : RPS := lagrangeInverseSeries U
  have hw0 : constantCoeff w = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact coeff_zero_lagrangeInverseSeries U
  let hwSubst : PowerSeries.HasSubst w :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hw0
  let f : RPS := X * (↑(U⁻¹) : RPS)
  have hf0 : constantCoeff f = 0 := by simp [f]
  let hf : PowerSeries.HasSubst f :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  apply subst_forward_injective U hU
  change w.subst f = (X * ((↑U : RPS).subst w)).subst f
  rw [show w.subst f = X by
    exact lagrangeInverseSeries_subst_forward U hU]
  rw [PowerSeries.subst_mul hf, PowerSeries.subst_X hf,
    PowerSeries.subst_comp_subst_apply hwSubst hf (↑U : RPS)]
  rw [show w.subst f = X by
    exact lagrangeInverseSeries_subst_forward U hU]
  rw [← PowerSeries.map_algebraMap_eq_subst_X]
  simp [f]
theorem coeff_lagrangeInverseSeries_lagrange (U : RPSˣ)
    (hU : constantCoeff (↑U : RPS) = 1) {n : ℕ} (hn : 0 < n) :
    coeff n (lagrangeInverseSeries U) =
      (n : ℝ)⁻¹ * coeff (n - 1) (↑(U ^ n) : RPS) := by
  exact lagrange_coeff_of_subst_eq_X U (lagrangeInverseSeries U)
    (lagrangeInverseSeries_subst_forward U hU) hn
lemma real_multichoose_eq_ascPochhammer_div (a : ℝ) (r : ℕ) :
    Ring.multichoose a r =
      (ascPochhammer ℝ r).eval a / (r.factorial : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a r
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hfac).mpr
  rw [mul_comm]
  exact h
noncomputable def lagrangeFactorSeries (a d : ℝ) : RPS :=
  rescale (-d⁻¹) (binomialSeries ℝ (-a))
lemma coeff_lagrangeFactorSeries (a d : ℝ) (r : ℕ) :
    coeff r (lagrangeFactorSeries a d) =
      (ascPochhammer ℝ r).eval a / (r.factorial : ℝ) * d⁻¹ ^ r := by
  rw [lagrangeFactorSeries, coeff_rescale, binomialSeries_coeff]
  simp only [smul_eq_mul, mul_one, Ring.choose_neg', Units.smul_def,
    zsmul_eq_mul]
  rw [Int.cast_negOnePow_natCast]
  rw [real_multichoose_eq_ascPochhammer_div]
  rw [neg_pow]
  have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    ((-1 : ℝ) ^ r * d⁻¹ ^ r) *
        ((-1 : ℝ) ^ r *
          ((ascPochhammer ℝ r).eval a / (r.factorial : ℝ))) =
        ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) *
          (((ascPochhammer ℝ r).eval a / (r.factorial : ℝ)) *
            d⁻¹ ^ r) := by ring
    _ = _ := by rw [hsign, one_mul]
lemma lagrangeFactorSeries_constantCoeff (a d : ℝ) :
    constantCoeff (lagrangeFactorSeries a d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    coeff_lagrangeFactorSeries]
  norm_num
lemma binomialSeries_pow (a : ℝ) (n : ℕ) :
    (binomialSeries ℝ a) ^ n = binomialSeries ℝ ((n : ℝ) * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, ← binomialSeries_add]
      congr 2
      push_cast
      ring
lemma lagrangeFactorSeries_pow (a d : ℝ) (n : ℕ) :
    (lagrangeFactorSeries a d) ^ n =
      lagrangeFactorSeries ((n : ℝ) * a) d := by
  rw [lagrangeFactorSeries, lagrangeFactorSeries, ← map_pow,
    binomialSeries_pow]
  congr 2
  ring
noncomputable def lagrangePhi {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) : RPS :=
  ∏ i, lagrangeFactorSeries (a i) (d i)
lemma lagrangePhi_constantCoeff {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) :
    constantCoeff (lagrangePhi a d) = 1 := by
  classical
  simp [lagrangePhi, lagrangeFactorSeries_constantCoeff]
noncomputable def lagrangePhiUnit {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) : RPSˣ :=
  unitOfConstantOne (lagrangePhi a d) (lagrangePhi_constantCoeff a d)
@[simp]
lemma lagrangePhiUnit_val {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) :
    ↑(lagrangePhiUnit a d) = lagrangePhi a d := by
  rfl
noncomputable def lagrangeInversePowerSeries
    {iota : Type*} [Fintype iota] (a d : iota → ℝ) : RPS :=
  lagrangeInverseSeries (lagrangePhiUnit a d)
@[simp]
lemma coeff_zero_lagrangeInversePowerSeries
    {iota : Type*} [Fintype iota] (a d : iota → ℝ) :
    coeff 0 (lagrangeInversePowerSeries a d) = 0 := by
  exact coeff_zero_lagrangeInverseSeries (lagrangePhiUnit a d)
theorem coeff_lagrangeInversePowerSeries
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    {n : ℕ} (hn : 0 < n) :
    coeff n (lagrangeInversePowerSeries a d) =
      (n : ℝ)⁻¹ * coeff (n - 1) ((lagrangePhi a d) ^ n) := by
  simpa [lagrangeInversePowerSeries] using!
    coeff_lagrangeInverseSeries_lagrange (lagrangePhiUnit a d)
      (by
        change constantCoeff (lagrangePhi a d) = 1
        exact lagrangePhi_constantCoeff a d) hn
theorem lagrangeInversePowerSeries_fixedPoint
    {iota : Type*} [Fintype iota] (a d : iota → ℝ) :
    lagrangeInversePowerSeries a d =
      X * (lagrangePhi a d).subst (lagrangeInversePowerSeries a d) := by
  exact lagrangeInverseSeries_fixedPoint (lagrangePhiUnit a d) <| by
    change constantCoeff (lagrangePhi a d) = 1
    exact lagrangePhi_constantCoeff a d
lemma lagrangePhi_pow {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (n : ℕ) :
    (lagrangePhi a d) ^ n =
      ∏ i, lagrangeFactorSeries ((n : ℝ) * a i) (d i) := by
  classical
  rw [lagrangePhi, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  exact lagrangeFactorSeries_pow (a i) (d i) n
lemma sum_finsuppAntidiag_eq_lagrangeMultiIndices
    {iota : Type*} [Fintype iota] [DecidableEq iota] (n : ℕ) (hn : 0 < n)
    (F : iota → ℕ → ℝ) :
    (∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset iota) (n - 1),
        ∏ i, F i (l i)) =
      ∑ r ∈ Erdos1038.lagrangeMultiIndices iota n,
        ∏ i, F i (r i : ℕ) := by
  classical
  let s := Finset.finsuppAntidiag (Finset.univ : Finset iota) (n - 1)
  let t := Erdos1038.lagrangeMultiIndices iota n
  let toR : ∀ l, l ∈ s → (iota → Fin n) := fun l hl i ↦
    ⟨l i, by
      have hle : l i ≤ ∑ j, l j :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (l j)) (Finset.mem_univ i)
      have hsum : ∑ j, l j = n - 1 :=
        (Finset.mem_finsuppAntidiag.mp hl).1
      omega⟩
  let toL : (iota → Fin n) → (iota →₀ ℕ) := fun r ↦
    Finsupp.equivFunOnFinite.symm fun i ↦ (r i : ℕ)
  have htoR (l : iota →₀ ℕ) (hl : l ∈ s) : toR l hl ∈ t := by
    have hsum : ∑ i, l i = n - 1 :=
      (Finset.mem_finsuppAntidiag.mp hl).1
    simpa [t, Erdos1038.lagrangeMultiIndices, toR] using! hsum
  have htoL (r : iota → Fin n) (hr : r ∈ t) : toL r ∈ s := by
    rw [Finset.mem_finsuppAntidiag]
    constructor
    · have hrsum : ∑ i, (r i : ℕ) = n - 1 := by
        simpa [t, Erdos1038.lagrangeMultiIndices] using! hr
      simpa [toL] using! hrsum
    · exact fun i hi ↦ Finset.mem_univ i
  rw [show Finset.finsuppAntidiag (Finset.univ : Finset iota) (n - 1) = s by rfl,
    show Erdos1038.lagrangeMultiIndices iota n = t by rfl]
  apply Finset.sum_bij' toR (fun r _ ↦ toL r) htoR (fun r hr ↦ htoL r hr)
  · intro l hl
    apply Finsupp.ext
    intro i
    simp [toL, toR]
  · intro r hr
    funext i
    apply Fin.ext
    simp [toL, toR]
  · intro l hl
    apply Finset.prod_congr rfl
    intro i hi
    simp [toR]
lemma coeff_lagrangePhi_pow
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    (a d : iota → ℝ) {n : ℕ} (hn : 0 < n) :
    coeff (n - 1) ((lagrangePhi a d) ^ n) =
      ∑ r ∈ Erdos1038.lagrangeMultiIndices iota n,
        ∏ i, ((ascPochhammer ℝ (r i : ℕ)).eval ((n : ℝ) * a i) /
          ((r i : ℕ).factorial : ℝ)) * (d i)⁻¹ ^ (r i : ℕ) := by
  classical
  rw [lagrangePhi_pow, PowerSeries.coeff_prod]
  let F : iota → ℕ → ℝ := fun i r ↦
    coeff r (lagrangeFactorSeries ((n : ℝ) * a i) (d i))
  change (∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset iota) (n - 1),
      ∏ i, F i (l i)) = _
  rw [sum_finsuppAntidiag_eq_lagrangeMultiIndices n hn F]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.prod_congr rfl
  intro i hi
  simpa [F] using! coeff_lagrangeFactorSeries
    ((n : ℝ) * a i) (d i) (r i : ℕ)
end PowerSeries
namespace Erdos1038
lemma inverseMonomial_add {iota : Type*} [Fintype iota]
    (gamma delta d : iota → ℝ) :
    inverseMonomial (fun i ↦ gamma i + delta i) d =
      inverseMonomial gamma d * inverseMonomial delta d := by
  rw [inverseMonomial, inverseMonomial, inverseMonomial, ← Real.exp_add]
  congr 1
  rw [← neg_add, ← Finset.sum_add_distrib]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma inverseMonomial_nat_eq_prod_inv_pow
    {iota : Type*} [Fintype iota] (d : iota → ℝ)
    (hd : d ∈ positiveCoordinates iota) (r : iota → ℕ) :
    inverseMonomial (fun i ↦ (r i : ℝ)) d =
      ∏ i, (d i)⁻¹ ^ r i := by
  rw [inverseMonomial]
  have hneg : -(∑ i, (r i : ℝ) * Real.log (d i)) =
      ∑ i, -((r i : ℝ) * Real.log (d i)) := by
    rw [Finset.sum_neg_distrib]
  rw [hneg, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [show -((r i : ℝ) * Real.log (d i)) =
      (r i : ℝ) * (-Real.log (d i)) by ring,
    Real.exp_nat_mul, Real.exp_neg, Real.exp_log (hd i)]
lemma inverseMonomial_lagrangeExponent_split
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (hd : d ∈ positiveCoordinates iota)
    (n : ℕ) (r : iota → Fin n) :
    inverseMonomial (lagrangeExponent a n r) d =
      inverseMonomial (fun i ↦ (n : ℝ) * a i) d *
        ∏ i, (d i)⁻¹ ^ (r i : ℕ) := by
  change inverseMonomial
      (fun i ↦ (n : ℝ) * a i + ((r i : ℕ) : ℝ)) d = _
  rw [inverseMonomial_add]
  rw [inverseMonomial_nat_eq_prod_inv_pow d hd
    (fun i ↦ (r i : ℕ))]
theorem scaledLagrangeCoefficient_eq_mul_coeff_phi_pow
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    (a d : iota → ℝ) (hd : d ∈ positiveCoordinates iota)
    {n : ℕ} (hn : 0 < n) :
    scaledLagrangeCoefficient a n d =
      inverseMonomial (fun i ↦ (n : ℝ) * a i) d *
        ((n : ℝ)⁻¹ * PowerSeries.coeff (n - 1)
          ((PowerSeries.lagrangePhi a d) ^ n)) := by
  rw [PowerSeries.coeff_lagrangePhi_pow a d hn]
  unfold scaledLagrangeCoefficient scaledLagrangeTerm
    scaledLagrangePrefactor
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [inverseMonomial_lagrangeExponent_split a d hd n r]
  rw [Finset.prod_mul_distrib]
  ring
end Erdos1038
end
end
section
open scoped BigOperators Real ENNReal NNReal Topology
open Finset Set Filter
namespace Erdos1038
noncomputable section
def lagrangePhiValue {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (y : ℝ) : ℝ :=
  ∏ i, 1 / (1 - y / d i) ^ (a i)
lemma hasSum_coeff_lagrangeFactorSeries_mul_pow
    (a d x : ℝ) (hd : 0 < d) (hx : |x| < d) :
    HasSum
      (fun r ↦ PowerSeries.coeff r
        (PowerSeries.lagrangeFactorSeries a d) * x ^ r)
      (1 / (1 - x / d) ^ a) := by
  have hnorm : ‖x / d‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hd]
    exact (div_lt_one hd).2 hx
  have hball : x / d ∈ Metric.eball (0 : ℝ) 1 := by
    rw [mem_eball_zero_iff, enorm_eq_nnnorm]
    exact_mod_cast hnorm
  have h :=
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hball
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] at h
  apply h.congr_fun
  intro r
  rw [PowerSeries.coeff_lagrangeFactorSeries,
    ← PowerSeries.real_multichoose_eq_ascPochhammer_div,
    Ring.multichoose_eq]
  simp only [div_eq_mul_inv, mul_pow]
  ring
private lemma hasSum_coeff_mul_mul_pow_of_nonneg
    (f g : PowerSeries ℝ) (x F G : ℝ)
    (hf : HasSum (fun n ↦ PowerSeries.coeff n f * x ^ n) F)
    (hg : HasSum (fun n ↦ PowerSeries.coeff n g * x ^ n) G)
    (hf0 : ∀ n, 0 ≤ PowerSeries.coeff n f * x ^ n)
    (hg0 : ∀ n, 0 ≤ PowerSeries.coeff n g * x ^ n) :
    HasSum (fun n ↦ PowerSeries.coeff n (f * g) * x ^ n) (F * G) := by
  let u : ℕ → ℝ := fun n ↦ PowerSeries.coeff n f * x ^ n
  let v : ℕ → ℝ := fun n ↦ PowerSeries.coeff n g * x ^ n
  have huv : Summable (fun p : ℕ × ℕ ↦ u p.1 * v p.2) :=
    hf.summable.mul_of_nonneg hg.summable hf0 hg0
  have hcauchy : Summable
      (fun n ↦ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u p.1 * v p.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul huv
  have hsum :
      (∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u p.1 * v p.2) = F * G := by
    rw [← hf.tsum_eq, ← hg.tsum_eq]
    exact (hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal
      hg.summable huv).symm
  rw [← hsum]
  apply hcauchy.hasSum.congr_fun
  intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hpn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  simp only [u, v]
  rw [← hpn, pow_add]
  ring
private lemma hasSum_coeff_mul_mul_pow_of_abs
    (f g : PowerSeries ℝ) (x F G : ℝ)
    (hf : HasSum (fun n ↦ PowerSeries.coeff n f * x ^ n) F)
    (hg : HasSum (fun n ↦ PowerSeries.coeff n g * x ^ n) G)
    (hfAbs : Summable (fun n ↦
      ‖PowerSeries.coeff n f * x ^ n‖))
    (hgAbs : Summable (fun n ↦
      ‖PowerSeries.coeff n g * x ^ n‖)) :
    HasSum (fun n ↦ PowerSeries.coeff n (f * g) * x ^ n) (F * G) := by
  let u : ℕ → ℝ := fun n ↦ PowerSeries.coeff n f * x ^ n
  let v : ℕ → ℝ := fun n ↦ PowerSeries.coeff n g * x ^ n
  have huv : Summable (fun p : ℕ × ℕ ↦ u p.1 * v p.2) := by
    exact summable_mul_of_summable_norm hfAbs hgAbs
  have hcauchy : Summable
      (fun n ↦ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u p.1 * v p.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul huv
  have hsum :
      (∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u p.1 * v p.2) = F * G := by
    rw [← hf.tsum_eq, ← hg.tsum_eq]
    exact (hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal
      hg.summable huv).symm
  rw [← hsum]
  apply hcauchy.hasSum.congr_fun
  intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hpn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  simp only [u, v]
  rw [← hpn, pow_add]
  ring
private lemma coeff_pow_nonneg (g : PowerSeries ℝ)
    (hg0 : ∀ n, 0 ≤ PowerSeries.coeff n g) (k n : ℕ) :
    0 ≤ PowerSeries.coeff n (g ^ k) := by
  rw [PowerSeries.coeff_pow]
  apply Finset.sum_nonneg
  intro l hl
  apply Finset.prod_nonneg
  intro i hi
  exact hg0 (l i)
private lemma hasSum_coeff_pow_mul_pow_of_nonneg
    (g : PowerSeries ℝ) (x y : ℝ)
    (hg : HasSum (fun n ↦ PowerSeries.coeff n g * x ^ n) y)
    (hg0 : ∀ n, 0 ≤ PowerSeries.coeff n g)
    (hx0 : 0 ≤ x) (k : ℕ) :
    HasSum (fun n ↦ PowerSeries.coeff n (g ^ k) * x ^ n) (y ^ k) := by
  induction k with
  | zero =>
      apply (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun
      intro n
      by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
  | succ k ih =>
      rw [pow_succ, pow_succ]
      apply hasSum_coeff_mul_mul_pow_of_nonneg
      · exact ih
      · exact hg
      · intro n
        exact mul_nonneg (coeff_pow_nonneg g hg0 k n) (pow_nonneg hx0 n)
      · intro n
        exact mul_nonneg (hg0 n) (pow_nonneg hx0 n)
private lemma summable_norm_coeff_pow_mul_pow
    (g : PowerSeries ℝ) (x yAbs : ℝ)
    (hgAbs : HasSum
      (fun n ↦ PowerSeries.coeff n g * |x| ^ n) yAbs)
    (hg0 : ∀ n, 0 ≤ PowerSeries.coeff n g) (k : ℕ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (g ^ k) * x ^ n‖) := by
  have hpos := hasSum_coeff_pow_mul_pow_of_nonneg
    g |x| yAbs hgAbs hg0 (abs_nonneg x) k
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (coeff_pow_nonneg g hg0 k _)] using! hpos.summable
private lemma hasSum_coeff_pow_mul_pow_of_abs
    (g : PowerSeries ℝ) (x y yAbs : ℝ)
    (hg : HasSum (fun n ↦ PowerSeries.coeff n g * x ^ n) y)
    (hgAbs : HasSum
      (fun n ↦ PowerSeries.coeff n g * |x| ^ n) yAbs)
    (hg0 : ∀ n, 0 ≤ PowerSeries.coeff n g) (k : ℕ) :
    HasSum (fun n ↦ PowerSeries.coeff n (g ^ k) * x ^ n) (y ^ k) := by
  have hgNorm : Summable
      (fun n ↦ ‖PowerSeries.coeff n g * x ^ n‖) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (hg0 _)] using! hgAbs.summable
  induction k with
  | zero =>
      apply (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun
      intro n
      by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact hasSum_coeff_mul_mul_pow_of_abs (g ^ k) g x (y ^ k) y
        ih hg (summable_norm_coeff_pow_mul_pow g x yAbs hgAbs hg0 k) hgNorm
private lemma coeff_subst_nonneg (f g : PowerSeries ℝ)
    (hgConst : PowerSeries.constantCoeff g = 0)
    (hf0 : ∀ n, 0 ≤ PowerSeries.coeff n f)
    (hg0 : ∀ n, 0 ≤ PowerSeries.coeff n g) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (f.subst g) := by
  let hgSubst : PowerSeries.HasSubst g :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hgConst
  rw [PowerSeries.coeff_subst' hgSubst]
  apply finsum_nonneg
  intro d
  simp only [smul_eq_mul]
  exact mul_nonneg (hf0 d) (coeff_pow_nonneg g hg0 d n)
set_option maxHeartbeats 800000 in
private theorem hasSum_coeff_subst_mul_pow_of_nonneg
    (f g : PowerSeries ℝ) (x y F : ℝ)
    (hgConst : PowerSeries.constantCoeff g = 0)
    (hf : HasSum (fun n ↦ PowerSeries.coeff n f * y ^ n) F)
    (hg : HasSum (fun n ↦ PowerSeries.coeff n g * x ^ n) y)
    (hf0 : ∀ n, 0 ≤ PowerSeries.coeff n f)
    (hg0 : ∀ n, 0 ≤ PowerSeries.coeff n g)
    (hx0 : 0 ≤ x) :
    HasSum (fun n ↦ PowerSeries.coeff n (f.subst g) * x ^ n) F := by
  let A : ℕ → ℕ → ℝ := fun d n ↦
    PowerSeries.coeff d f * PowerSeries.coeff n (g ^ d) * x ^ n
  have hpow (d : ℕ) :
      HasSum (fun n ↦ PowerSeries.coeff n (g ^ d) * x ^ n) (y ^ d) :=
    hasSum_coeff_pow_mul_pow_of_nonneg g x y hg hg0 hx0 d
  have hA0 : ∀ d n, 0 ≤ A d n := by
    intro d n
    exact mul_nonneg
      (mul_nonneg (hf0 d) (coeff_pow_nonneg g hg0 d n))
      (pow_nonneg hx0 n)
  have hfiber (d : ℕ) :
      HasSum (fun n ↦ A d n) (PowerSeries.coeff d f * y ^ d) := by
    simpa only [A, mul_assoc] using! (hpow d).mul_left (PowerSeries.coeff d f)
  have houter : Summable (fun d ↦ ∑' n, A d n) := by
    convert! hf.summable using 1
    funext d
    exact (hfiber d).tsum_eq
  have hfamily : Summable (fun p : ℕ × ℕ ↦ A p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p ↦ hA0 p.1 p.2)).2
    exact ⟨fun d ↦ (hfiber d).summable, houter⟩
  have hproduct : HasSum (fun p : ℕ × ℕ ↦ A p.1 p.2) F := by
    have htotal : (∑' p : ℕ × ℕ, A p.1 p.2) = F := by
      rw [hfamily.tsum_prod]
      simp_rw [(hfiber _).tsum_eq]
      exact hf.tsum_eq
    rw [← htotal]
    exact hfamily.hasSum
  have hswap : HasSum (fun p : ℕ × ℕ ↦ A p.2 p.1) F := by
    exact ((Equiv.prodComm ℕ ℕ).hasSum_iff).2 hproduct
  have hsigma : HasSum (fun p : Σ _n : ℕ, ℕ ↦ A p.2 p.1) F := by
    exact ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff).2 hswap
  let hgSubst : PowerSeries.HasSubst g :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hgConst
  have hinner (n : ℕ) :
      HasSum (fun d ↦ A d n)
        (PowerSeries.coeff n (f.subst g) * x ^ n) := by
    let base : ℕ → ℝ := fun d ↦
      PowerSeries.coeff d f * PowerSeries.coeff n (g ^ d)
    have hbase : (Function.support base).Finite := by
      simpa only [base, smul_eq_mul] using!
        PowerSeries.coeff_subst_finite' hgSubst f n
    have hsupport : (Function.support fun d ↦ A d n).Finite := by
      apply hbase.subset
      intro d hd
      apply Function.mem_support.mpr
      intro hzero
      apply Function.mem_support.mp hd
      dsimp only [A, base] at hzero ⊢
      rw [hzero, zero_mul]
    have hsummable : Summable (fun d ↦ A d n) :=
      summable_of_hasFiniteSupport hsupport
    have htsum : (∑' d, A d n) =
        PowerSeries.coeff n (f.subst g) * x ^ n := by
      rw [tsum_eq_finsum hsupport, PowerSeries.coeff_subst' hgSubst]
      change (∑ᶠ d, base d * x ^ n) = (∑ᶠ d, base d) * x ^ n
      exact (finsum_mul' base (x ^ n) hbase).symm
    rw [← htsum]
    exact hsummable.hasSum
  exact hsigma.sigma hinner
set_option maxHeartbeats 800000 in
private theorem hasSum_coeff_subst_mul_pow_of_abs
    (f g : PowerSeries ℝ) (x y yAbs F : ℝ)
    (hgConst : PowerSeries.constantCoeff g = 0)
    (hf : HasSum (fun n ↦ PowerSeries.coeff n f * y ^ n) F)
    (hfAbs : Summable
      (fun n ↦ PowerSeries.coeff n f * yAbs ^ n))
    (hg : HasSum (fun n ↦ PowerSeries.coeff n g * x ^ n) y)
    (hgAbs : HasSum
      (fun n ↦ PowerSeries.coeff n g * |x| ^ n) yAbs)
    (hf0 : ∀ n, 0 ≤ PowerSeries.coeff n f)
    (hg0 : ∀ n, 0 ≤ PowerSeries.coeff n g) :
    HasSum (fun n ↦ PowerSeries.coeff n (f.subst g) * x ^ n) F := by
  let A : ℕ → ℕ → ℝ := fun d n ↦
    PowerSeries.coeff d f * PowerSeries.coeff n (g ^ d) * x ^ n
  let B : ℕ → ℕ → ℝ := fun d n ↦
    PowerSeries.coeff d f * PowerSeries.coeff n (g ^ d) * |x| ^ n
  have hpow (d : ℕ) :
      HasSum (fun n ↦ PowerSeries.coeff n (g ^ d) * x ^ n) (y ^ d) :=
    hasSum_coeff_pow_mul_pow_of_abs g x y yAbs hg hgAbs hg0 d
  have hpowAbs (d : ℕ) :
      HasSum (fun n ↦ PowerSeries.coeff n (g ^ d) * |x| ^ n)
        (yAbs ^ d) :=
    hasSum_coeff_pow_mul_pow_of_nonneg
      g |x| yAbs hgAbs hg0 (abs_nonneg x) d
  have hfiber (d : ℕ) :
      HasSum (fun n ↦ A d n) (PowerSeries.coeff d f * y ^ d) := by
    simpa only [A, mul_assoc] using! (hpow d).mul_left (PowerSeries.coeff d f)
  have hfiberAbs (d : ℕ) :
      HasSum (fun n ↦ B d n) (PowerSeries.coeff d f * yAbs ^ d) := by
    simpa only [B, mul_assoc] using!
      (hpowAbs d).mul_left (PowerSeries.coeff d f)
  have hB0 : ∀ d n, 0 ≤ B d n := by
    intro d n
    exact mul_nonneg
      (mul_nonneg (hf0 d) (coeff_pow_nonneg g hg0 d n))
      (pow_nonneg (abs_nonneg x) n)
  have houterAbs : Summable (fun d ↦ ∑' n, B d n) := by
    convert! hfAbs using 1
    funext d
    exact (hfiberAbs d).tsum_eq
  have hBfamily : Summable (fun p : ℕ × ℕ ↦ B p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p ↦ hB0 p.1 p.2)).2
    exact ⟨fun d ↦ (hfiberAbs d).summable, houterAbs⟩
  have hfamily : Summable (fun p : ℕ × ℕ ↦ A p.1 p.2) := by
    apply hBfamily.of_norm_bounded
    intro p
    dsimp only [A, B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (hf0 p.1),
      abs_of_nonneg (coeff_pow_nonneg g hg0 p.1 p.2)]
  have hproduct : HasSum (fun p : ℕ × ℕ ↦ A p.1 p.2) F := by
    have htotal : (∑' p : ℕ × ℕ, A p.1 p.2) = F := by
      rw [hfamily.tsum_prod]
      simp_rw [(hfiber _).tsum_eq]
      exact hf.tsum_eq
    rw [← htotal]
    exact hfamily.hasSum
  have hswap : HasSum (fun p : ℕ × ℕ ↦ A p.2 p.1) F := by
    exact ((Equiv.prodComm ℕ ℕ).hasSum_iff).2 hproduct
  have hsigma : HasSum (fun p : Σ _n : ℕ, ℕ ↦ A p.2 p.1) F := by
    exact ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff).2 hswap
  let hgSubst : PowerSeries.HasSubst g :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hgConst
  have hinner (n : ℕ) :
      HasSum (fun d ↦ A d n)
        (PowerSeries.coeff n (f.subst g) * x ^ n) := by
    let base : ℕ → ℝ := fun d ↦
      PowerSeries.coeff d f * PowerSeries.coeff n (g ^ d)
    have hbase : (Function.support base).Finite := by
      simpa only [base, smul_eq_mul] using!
        PowerSeries.coeff_subst_finite' hgSubst f n
    have hsupport : (Function.support fun d ↦ A d n).Finite := by
      apply hbase.subset
      intro d hd
      apply Function.mem_support.mpr
      intro hzero
      apply Function.mem_support.mp hd
      dsimp only [A, base] at hzero ⊢
      rw [hzero, zero_mul]
    have hsummable : Summable (fun d ↦ A d n) :=
      summable_of_hasFiniteSupport hsupport
    have htsum : (∑' d, A d n) =
        PowerSeries.coeff n (f.subst g) * x ^ n := by
      rw [tsum_eq_finsum hsupport, PowerSeries.coeff_subst' hgSubst]
      change (∑ᶠ d, base d * x ^ n) = (∑ᶠ d, base d) * x ^ n
      exact (finsum_mul' base (x ^ n) hbase).symm
    rw [← htsum]
    exact hsummable.hasSum
  exact hsigma.sigma hinner
lemma coeff_lagrangeFactorSeries_pos (a d : ℝ)
    (ha : 0 < a) (hd : 0 < d) (r : ℕ) :
    0 < PowerSeries.coeff r (PowerSeries.lagrangeFactorSeries a d) := by
  rw [PowerSeries.coeff_lagrangeFactorSeries]
  exact mul_pos
    (div_pos (ascPochhammer_pos r a ha)
      (Nat.cast_pos.mpr (Nat.factorial_pos r)))
    (pow_pos (inv_pos.mpr hd) r)
lemma coeff_prod_lagrangeFactorSeries_nonneg
    {iota : Type*} [Fintype iota] (s : Finset iota)
    (a d : iota → ℝ) (ha : ∀ i ∈ s, 0 < a i)
    (hd : ∀ i ∈ s, 0 < d i) (r : ℕ) :
    0 ≤ PowerSeries.coeff r
      (∏ i ∈ s, PowerSeries.lagrangeFactorSeries (a i) (d i)) := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
      simp only [Finset.prod_empty, PowerSeries.coeff_one]
      split <;> positivity
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, PowerSeries.coeff_mul]
      apply Finset.sum_nonneg
      intro p hp
      exact mul_nonneg
        (coeff_lagrangeFactorSeries_pos (a i) (d i)
          (ha i (Finset.mem_insert_self i s))
          (hd i (Finset.mem_insert_self i s)) p.1).le
        (ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj)) p.2)
lemma hasSum_coeff_prod_lagrangeFactorSeries_mul_pow
    {iota : Type*} [Fintype iota] (s : Finset iota)
    (a d : iota → ℝ) (ha : ∀ i ∈ s, 0 < a i)
    (hd : ∀ i ∈ s, 0 < d i) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ i ∈ s, x < d i) :
    HasSum
      (fun r ↦ PowerSeries.coeff r
        (∏ i ∈ s, PowerSeries.lagrangeFactorSeries (a i) (d i)) * x ^ r)
      (∏ i ∈ s, 1 / (1 - x / d i) ^ (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      apply (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun
      intro r
      by_cases hr : r = 0 <;> simp [PowerSeries.coeff_one, hr]
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      apply hasSum_coeff_mul_mul_pow_of_nonneg
      · exact hasSum_coeff_lagrangeFactorSeries_mul_pow
          (a i) (d i) x (hd i (Finset.mem_insert_self i s))
          (by rw [abs_of_nonneg hx0]; exact hx i (Finset.mem_insert_self i s))
      · exact ih
          (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))
      · intro r
        exact mul_nonneg
          (coeff_lagrangeFactorSeries_pos (a i) (d i)
            (ha i (Finset.mem_insert_self i s))
            (hd i (Finset.mem_insert_self i s)) r).le
          (pow_nonneg hx0 r)
      · intro r
        exact mul_nonneg
          (coeff_prod_lagrangeFactorSeries_nonneg s a d
            (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj)) r)
          (pow_nonneg hx0 r)
private lemma hasSum_coeff_prod_lagrangeFactorSeries_mul_pow_of_abs
    {iota : Type*} [Fintype iota] (s : Finset iota)
    (a d : iota → ℝ) (ha : ∀ i ∈ s, 0 < a i)
    (hd : ∀ i ∈ s, 0 < d i) {x : ℝ}
    (hx : ∀ i ∈ s, |x| < d i) :
    HasSum
      (fun r ↦ PowerSeries.coeff r
        (∏ i ∈ s, PowerSeries.lagrangeFactorSeries (a i) (d i)) * x ^ r)
      (∏ i ∈ s, 1 / (1 - x / d i) ^ (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      apply (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun
      intro r
      by_cases hr : r = 0 <;> simp [PowerSeries.coeff_one, hr]
  | @insert i s hi ih =>
      have hai : 0 < a i := ha i (Finset.mem_insert_self i s)
      have hdi : 0 < d i := hd i (Finset.mem_insert_self i s)
      have hxi : |x| < d i := hx i (Finset.mem_insert_self i s)
      have hfac := hasSum_coeff_lagrangeFactorSeries_mul_pow
        (a i) (d i) x hdi hxi
      have hfacAbs := hasSum_coeff_lagrangeFactorSeries_mul_pow
        (a i) (d i) |x| hdi (by simpa using! hxi)
      have hfacNorm : Summable (fun r ↦
          ‖PowerSeries.coeff r
            (PowerSeries.lagrangeFactorSeries (a i) (d i)) * x ^ r‖) := by
        simpa only [Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_pos (coeff_lagrangeFactorSeries_pos (a i) (d i) hai hdi _)]
          using! hfacAbs.summable
      have hiActual := ih
        (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))
      have hiAbs := hasSum_coeff_prod_lagrangeFactorSeries_mul_pow
        s a d
        (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))
        (abs_nonneg x)
        (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))
      have hiNorm : Summable (fun r ↦
          ‖PowerSeries.coeff r
            (∏ j ∈ s, PowerSeries.lagrangeFactorSeries (a j) (d j)) *
              x ^ r‖) := by
        simpa only [Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (coeff_prod_lagrangeFactorSeries_nonneg s a d
            (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj)) _)]
          using! hiAbs.summable
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact hasSum_coeff_mul_mul_pow_of_abs _ _ x _ _
        hfac hiActual hfacNorm hiNorm
theorem hasSum_coeff_lagrangePhi_pow_mul_pow
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {n : ℕ} (hn : 0 < n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ i, x < d i) :
    HasSum
      (fun r ↦ PowerSeries.coeff r
        ((PowerSeries.lagrangePhi a d) ^ n) * x ^ r)
      ((lagrangePhiValue a d x) ^ n) := by
  classical
  rw [PowerSeries.lagrangePhi_pow]
  have h := hasSum_coeff_prod_lagrangeFactorSeries_mul_pow
    (Finset.univ : Finset iota) (fun i ↦ (n : ℝ) * a i) d
    (fun i hi ↦ mul_pos (Nat.cast_pos.mpr hn) (ha i))
    (fun i hi ↦ hd i) hx0 (fun i hi ↦ hx i)
  convert! h using 1
  rw [lagrangePhiValue, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  rw [one_div_pow]
  congr 1
  change ((1 - x / d i) ^ a i) ^ n =
    (1 - x / d i) ^ ((n : ℝ) * a i)
  have hbase : 0 ≤ 1 - x / d i :=
    sub_nonneg.mpr ((div_le_one (hd i)).2 (hx i).le)
  rw [show (n : ℝ) * a i = a i * (n : ℝ) by ring,
    Real.rpow_mul_natCast hbase]
theorem hasSum_coeff_lagrangePhi_mul_pow_of_abs_lt
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {x : ℝ} (hx : ∀ i, |x| < d i) :
    HasSum
      (fun r ↦ PowerSeries.coeff r (PowerSeries.lagrangePhi a d) * x ^ r)
      (lagrangePhiValue a d x) := by
  classical
  rw [← pow_one (PowerSeries.lagrangePhi a d),
    PowerSeries.lagrangePhi_pow]
  simpa only [Nat.cast_one, one_mul, lagrangePhiValue] using!
    hasSum_coeff_prod_lagrangeFactorSeries_mul_pow_of_abs
      (Finset.univ : Finset iota) a d
      (fun i hi ↦ ha i) (fun i hi ↦ hd i)
      (fun i hi ↦ hx i)
lemma coeff_lagrangePhi_pow_nonneg
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {n : ℕ} (hn : 0 < n) (r : ℕ) :
    0 ≤ PowerSeries.coeff r ((PowerSeries.lagrangePhi a d) ^ n) := by
  classical
  rw [PowerSeries.lagrangePhi_pow]
  exact coeff_prod_lagrangeFactorSeries_nonneg Finset.univ
    (fun i ↦ (n : ℝ) * a i) d
    (fun i hi ↦ mul_pos (Nat.cast_pos.mpr hn) (ha i))
    (fun i hi ↦ hd i) r
lemma lagrangePhiValue_pos
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    {x : ℝ} (hd : d ∈ positiveCoordinates iota)
    (hx : ∀ i, x < d i) :
    0 < lagrangePhiValue a d x := by
  classical
  unfold lagrangePhiValue
  apply Finset.prod_pos
  intro i hi
  apply div_pos zero_lt_one
  apply Real.rpow_pos_of_pos
  exact sub_pos.mpr ((div_lt_one (hd i)).2 (hx i))
theorem coeff_lagrangePhi_pow_mul_pow_le
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {n : ℕ} (hn : 0 < n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ i, x < d i) :
    PowerSeries.coeff (n - 1) ((PowerSeries.lagrangePhi a d) ^ n) *
        x ^ (n - 1) ≤
      (lagrangePhiValue a d x) ^ n := by
  have hsum := hasSum_coeff_lagrangePhi_pow_mul_pow a d ha hd hn hx0 hx
  have hle := hsum.summable.le_tsum (n - 1) (fun r hr ↦
    mul_nonneg (coeff_lagrangePhi_pow_nonneg a d ha hd hn r)
      (pow_nonneg hx0 r))
  rwa [hsum.tsum_eq] at hle
theorem summable_lagrangeInversePowerSeries_of_lt
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {s z : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hz0 : 0 ≤ z) (hz : z < s / lagrangePhiValue a d s) :
    Summable (fun n ↦ PowerSeries.coeff n
      (PowerSeries.lagrangeInversePowerSeries a d) * z ^ n) := by
  let phi := lagrangePhiValue a d s
  let q := z * phi / s
  have hphi : 0 < phi := lagrangePhiValue_pos a d hd hsd
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hzphi : z * phi < s := by
    rw [lt_div_iff₀ hphi] at hz
    exact hz
  have hq1 : q < 1 := by
    exact (div_lt_one hs).2 hzphi
  have hqnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hmajorant : Summable (fun n ↦ s * q ^ n) :=
    (summable_geometric_of_norm_lt_one hqnorm).mul_left s
  apply hmajorant.of_nonneg_of_le
  · intro n
    by_cases hn0 : n = 0
    · subst n
      simp
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      rw [PowerSeries.coeff_lagrangeInversePowerSeries a d hn]
      exact mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (coeff_lagrangePhi_pow_nonneg a d ha hd hn (n - 1)))
        (pow_nonneg hz0 n)
  · intro n
    by_cases hn0 : n = 0
    · subst n
      simp [hs.le]
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      let c := PowerSeries.coeff (n - 1)
        ((PowerSeries.lagrangePhi a d) ^ n)
      have hc0 : 0 ≤ c :=
        coeff_lagrangePhi_pow_nonneg a d ha hd hn (n - 1)
      have hcBound : c * s ^ (n - 1) ≤ phi ^ n := by
        exact coeff_lagrangePhi_pow_mul_pow_le a d ha hd hn hs.le hsd
      have hinv : (n : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0))
      rw [PowerSeries.coeff_lagrangeInversePowerSeries a d hn]
      change (n : ℝ)⁻¹ * c * z ^ n ≤ s * q ^ n
      calc
        (n : ℝ)⁻¹ * c * z ^ n ≤ c * z ^ n := by
          have hinner : (n : ℝ)⁻¹ * c ≤ c := by
            simpa using! mul_le_mul_of_nonneg_right hinv hc0
          exact mul_le_mul_of_nonneg_right hinner (pow_nonneg hz0 n)
        _ = (c * s ^ (n - 1)) * (z ^ n / s ^ (n - 1)) := by
          field_simp [hs.ne']
        _ ≤ phi ^ n * (z ^ n / s ^ (n - 1)) := by
          exact mul_le_mul_of_nonneg_right hcBound (by positivity)
        _ = s * q ^ n := by
          dsimp [q]
          calc
            phi ^ n * (z ^ n / s ^ (n - 1)) =
                (z * phi) ^ n / s ^ (n - 1) := by
              rw [mul_pow]
              ring
            _ = s * ((z * phi) ^ n / s ^ n) := by
              rw [show n = (n - 1) + 1 by omega, pow_succ s (n - 1)]
              field_simp
              simp
            _ = s * (z * phi / s) ^ n := by rw [div_pow]
lemma coeff_lagrangeInversePowerSeries_nonneg
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota) (n : ℕ) :
    0 ≤ PowerSeries.coeff n
      (PowerSeries.lagrangeInversePowerSeries a d) := by
  by_cases hn0 : n = 0
  · subst n
    rw [PowerSeries.coeff_zero_lagrangeInversePowerSeries]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [PowerSeries.coeff_lagrangeInversePowerSeries a d hn]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (coeff_lagrangePhi_pow_nonneg a d ha hd hn (n - 1))
def lagrangeInverseValue {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (z : ℝ) : ℝ :=
  ∑' n, PowerSeries.coeff n
    (PowerSeries.lagrangeInversePowerSeries a d) * z ^ n
theorem lagrangeInverseValue_fixedPoint_of_summable
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {z : ℝ} (hz0 : 0 ≤ z)
    (hsum : Summable (fun n ↦ PowerSeries.coeff n
      (PowerSeries.lagrangeInversePowerSeries a d) * z ^ n))
    (hvalue : ∀ i, lagrangeInverseValue a d z < d i) :
    lagrangeInverseValue a d z =
      z * lagrangePhiValue a d (lagrangeInverseValue a d z) := by
  let w := PowerSeries.lagrangeInversePowerSeries a d
  let phi := PowerSeries.lagrangePhi a d
  let W := lagrangeInverseValue a d z
  have hw0 : ∀ n, 0 ≤ PowerSeries.coeff n w := by
    intro n
    exact coeff_lagrangeInversePowerSeries_nonneg a d ha hd n
  have hW0 : 0 ≤ W := by
    dsimp only [W, lagrangeInverseValue]
    exact tsum_nonneg (fun n ↦ mul_nonneg (hw0 n) (pow_nonneg hz0 n))
  have hwSum : HasSum
      (fun n ↦ PowerSeries.coeff n w * z ^ n) W := by
    simpa only [w, W, lagrangeInverseValue] using! hsum.hasSum
  have hphi0 : ∀ n, 0 ≤ PowerSeries.coeff n phi := by
    intro n
    simpa only [phi, pow_one] using!
      coeff_lagrangePhi_pow_nonneg a d ha hd (n := 1) zero_lt_one n
  have hphiSum : HasSum
      (fun n ↦ PowerSeries.coeff n phi * W ^ n)
      (lagrangePhiValue a d W) := by
    simpa only [phi, pow_one] using!
      hasSum_coeff_lagrangePhi_pow_mul_pow a d ha hd
        (n := 1) zero_lt_one hW0 hvalue
  have hwConst : PowerSeries.constantCoeff w = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.coeff_zero_lagrangeInversePowerSeries a d
  have hcomp : HasSum
      (fun n ↦ PowerSeries.coeff n (phi.subst w) * z ^ n)
      (lagrangePhiValue a d W) := by
    exact hasSum_coeff_subst_mul_pow_of_nonneg phi w z W
      (lagrangePhiValue a d W) hwConst hphiSum hwSum hphi0 hw0 hz0
  have hX : HasSum
      (fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℝ) * z ^ n)
      z := by
    apply (hasSum_ite_eq (1 : ℕ) z).congr_fun
    intro n
    rw [PowerSeries.coeff_X]
    by_cases hn : n = 1
    · subst n
      simp
    · simp [hn]
  have hsubst0 : ∀ n, 0 ≤ PowerSeries.coeff n (phi.subst w) := by
    intro n
    exact coeff_subst_nonneg phi w hwConst hphi0 hw0 n
  have hrhs : HasSum
      (fun n ↦ PowerSeries.coeff n
        (PowerSeries.X * phi.subst w) * z ^ n)
      (z * lagrangePhiValue a d W) := by
    apply hasSum_coeff_mul_mul_pow_of_nonneg
    · exact hX
    · exact hcomp
    · intro n
      exact mul_nonneg (by rw [PowerSeries.coeff_X]; split <;> positivity)
        (pow_nonneg hz0 n)
    · intro n
      exact mul_nonneg (hsubst0 n) (pow_nonneg hz0 n)
  have hwFormal : w = PowerSeries.X * phi.subst w := by
    exact PowerSeries.lagrangeInversePowerSeries_fixedPoint a d
  have hrhs' : HasSum
      (fun n ↦ PowerSeries.coeff n w * z ^ n)
      (z * lagrangePhiValue a d W) := by
    rw [hwFormal]
    exact hrhs
  exact hwSum.unique hrhs'
theorem lagrangeInverseValue_neg_fixedPoint_of_pos_summable
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {z : ℝ} (hz0 : 0 ≤ z)
    (hsum : Summable (fun n ↦ PowerSeries.coeff n
      (PowerSeries.lagrangeInversePowerSeries a d) * z ^ n))
    (hvalue : ∀ i, lagrangeInverseValue a d z < d i) :
    Summable (fun n ↦ PowerSeries.coeff n
        (PowerSeries.lagrangeInversePowerSeries a d) * (-z) ^ n) ∧
      lagrangeInverseValue a d (-z) =
        (-z) * lagrangePhiValue a d (lagrangeInverseValue a d (-z)) := by
  let w := PowerSeries.lagrangeInversePowerSeries a d
  let phi := PowerSeries.lagrangePhi a d
  let Wpos := lagrangeInverseValue a d z
  let Wneg := lagrangeInverseValue a d (-z)
  have hw0 : ∀ n, 0 ≤ PowerSeries.coeff n w := by
    intro n
    exact coeff_lagrangeInversePowerSeries_nonneg a d ha hd n
  have hphi0 : ∀ n, 0 ≤ PowerSeries.coeff n phi := by
    intro n
    simpa only [phi, pow_one] using!
      coeff_lagrangePhi_pow_nonneg a d ha hd (n := 1) zero_lt_one n
  have hWpos0 : 0 ≤ Wpos := by
    dsimp only [Wpos, lagrangeInverseValue]
    exact tsum_nonneg (fun n ↦ mul_nonneg (hw0 n) (pow_nonneg hz0 n))
  have hnegNorm : Summable (fun n ↦
      ‖PowerSeries.coeff n w * (-z) ^ n‖) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg (hw0 _), abs_of_nonneg hz0] using! hsum
  have hsumNeg : Summable
      (fun n ↦ PowerSeries.coeff n w * (-z) ^ n) :=
    hnegNorm.of_norm
  have hWnegAbs : |Wneg| ≤ Wpos := by
    have hnorm := norm_tsum_le_tsum_norm hnegNorm
    simpa only [Wneg, Wpos, lagrangeInverseValue, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_neg, abs_of_nonneg (hw0 _),
      abs_of_nonneg hz0] using! hnorm
  have hWnegD (i : iota) : |Wneg| < d i :=
    hWnegAbs.trans_lt (hvalue i)
  have hwConst : PowerSeries.constantCoeff w = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.coeff_zero_lagrangeInversePowerSeries a d
  have hwPos : HasSum (fun n ↦ PowerSeries.coeff n w * |(-z)| ^ n) Wpos := by
    simpa only [abs_neg, abs_of_nonneg hz0, w, Wpos,
      lagrangeInverseValue] using! hsum.hasSum
  have hwNeg : HasSum (fun n ↦ PowerSeries.coeff n w * (-z) ^ n) Wneg := by
    simpa only [w, Wneg, lagrangeInverseValue] using! hsumNeg.hasSum
  have hphiPos : HasSum (fun n ↦ PowerSeries.coeff n phi * Wpos ^ n)
      (lagrangePhiValue a d Wpos) := by
    simpa only [phi, pow_one] using!
      hasSum_coeff_lagrangePhi_pow_mul_pow a d ha hd
        (n := 1) zero_lt_one hWpos0 hvalue
  have hphiNeg : HasSum (fun n ↦ PowerSeries.coeff n phi * Wneg ^ n)
      (lagrangePhiValue a d Wneg) := by
    simpa only [phi] using!
      hasSum_coeff_lagrangePhi_mul_pow_of_abs_lt a d ha hd hWnegD
  have hcompNeg : HasSum
      (fun n ↦ PowerSeries.coeff n (phi.subst w) * (-z) ^ n)
      (lagrangePhiValue a d Wneg) := by
    exact hasSum_coeff_subst_mul_pow_of_abs phi w (-z) Wneg Wpos
      (lagrangePhiValue a d Wneg) hwConst hphiNeg hphiPos.summable
      hwNeg hwPos hphi0 hw0
  have hcompPos : HasSum
      (fun n ↦ PowerSeries.coeff n (phi.subst w) * z ^ n)
      (lagrangePhiValue a d Wpos) := by
    exact hasSum_coeff_subst_mul_pow_of_nonneg phi w z Wpos
      (lagrangePhiValue a d Wpos) hwConst hphiPos
      (by simpa only [w, Wpos, lagrangeInverseValue] using! hsum.hasSum)
      hphi0 hw0 hz0
  have hsubst0 : ∀ n, 0 ≤ PowerSeries.coeff n (phi.subst w) := by
    intro n
    exact coeff_subst_nonneg phi w hwConst hphi0 hw0 n
  have hcompNorm : Summable (fun n ↦
      ‖PowerSeries.coeff n (phi.subst w) * (-z) ^ n‖) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg (hsubst0 _), abs_of_nonneg hz0] using! hcompPos.summable
  have hXneg : HasSum
      (fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℝ) *
        (-z) ^ n) (-z) := by
    apply (hasSum_ite_eq (1 : ℕ) (-z)).congr_fun
    intro n
    rw [PowerSeries.coeff_X]
    by_cases hn : n = 1
    · subst n
      simp
    · simp [hn]
  have hXnorm : Summable (fun n ↦
      ‖PowerSeries.coeff n (PowerSeries.X : PowerSeries ℝ) *
        (-z) ^ n‖) := hXneg.summable.norm
  have hrhs : HasSum
      (fun n ↦ PowerSeries.coeff n
        (PowerSeries.X * phi.subst w) * (-z) ^ n)
      ((-z) * lagrangePhiValue a d Wneg) :=
    hasSum_coeff_mul_mul_pow_of_abs _ _ (-z) _ _
      hXneg hcompNeg hXnorm hcompNorm
  have hwFormal : w = PowerSeries.X * phi.subst w :=
    PowerSeries.lagrangeInversePowerSeries_fixedPoint a d
  have hrhs' : HasSum
      (fun n ↦ PowerSeries.coeff n w * (-z) ^ n)
      ((-z) * lagrangePhiValue a d Wneg) := by
    rw [hwFormal]
    exact hrhs
  exact ⟨hsumNeg, hwNeg.unique hrhs'⟩
theorem abs_lagrangeInverseValue_neg_le_pos
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {z : ℝ} (hz0 : 0 ≤ z)
    (hsum : Summable (fun n ↦ PowerSeries.coeff n
      (PowerSeries.lagrangeInversePowerSeries a d) * z ^ n)) :
    |lagrangeInverseValue a d (-z)| ≤ lagrangeInverseValue a d z := by
  let w := PowerSeries.lagrangeInversePowerSeries a d
  have hw0 : ∀ n, 0 ≤ PowerSeries.coeff n w := by
    intro n
    exact coeff_lagrangeInversePowerSeries_nonneg a d ha hd n
  have hnorm : Summable (fun n ↦
      ‖PowerSeries.coeff n w * (-z) ^ n‖) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg (hw0 _), abs_of_nonneg hz0] using! hsum
  have hle := norm_tsum_le_tsum_norm hnorm
  simpa only [lagrangeInverseValue, w, Real.norm_eq_abs,
    abs_mul, abs_pow, abs_neg, abs_of_nonneg (hw0 _),
    abs_of_nonneg hz0] using! hle
theorem lagrangeInverseValue_lt_comparison
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {s z : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hz0 : 0 ≤ z) (hz : z < s / lagrangePhiValue a d s) :
    lagrangeInverseValue a d z < s := by
  let w := PowerSeries.lagrangeInversePowerSeries a d
  let c : ℕ → ℝ := fun n ↦ PowerSeries.coeff n w
  have hc0 : ∀ n, 0 ≤ c n := by
    intro n
    exact coeff_lagrangeInversePowerSeries_nonneg a d ha hd n
  have hsum : Summable (fun n ↦ c n * z ^ n) := by
    exact summable_lagrangeInversePowerSeries_of_lt a d ha hd hs hsd hz0 hz
  have hcont : ContinuousOn (lagrangeInverseValue a d) (Icc 0 z) := by
    unfold lagrangeInverseValue
    apply continuousOn_tsum
    · intro n
      fun_prop
    · simpa only [c, w] using! hsum
    · intro n t ht
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hc0 n) (pow_nonneg ht.1 n))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.1 ht.2 n) (hc0 n)
  have hzero : lagrangeInverseValue a d 0 = 0 := by
    unfold lagrangeInverseValue
    rw [show (fun n ↦ PowerSeries.coeff n
        (PowerSeries.lagrangeInversePowerSeries a d) * 0 ^ n) =
        (fun _ ↦ 0) by
      funext n
      by_cases hn : n = 0
      · subst n
        rw [PowerSeries.coeff_zero_lagrangeInversePowerSeries]
        simp
      · rw [zero_pow hn, mul_zero]]
    exact tsum_zero
  by_contra hlt
  have hsValue : s ≤ lagrangeInverseValue a d z := le_of_not_gt hlt
  have hsBetween : s ∈ Icc
      (lagrangeInverseValue a d 0) (lagrangeInverseValue a d z) := by
    rw [hzero]
    exact ⟨hs.le, hsValue⟩
  obtain ⟨t, ht, htValue⟩ :=
    intermediate_value_Icc hz0 hcont hsBetween
  have hsumt : Summable (fun n ↦ c n * t ^ n) := by
    apply hsum.of_nonneg_of_le
    · intro n
      exact mul_nonneg (hc0 n) (pow_nonneg ht.1 n)
    · intro n
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.1 ht.2 n) (hc0 n)
  have hfixed := lagrangeInverseValue_fixedPoint_of_summable
    a d ha hd ht.1 (by simpa only [c, w] using! hsumt)
    (fun i ↦ by rw [htValue]; exact hsd i)
  rw [htValue] at hfixed
  have hphi : 0 < lagrangePhiValue a d s :=
    lagrangePhiValue_pos a d hd hsd
  have htEq : t = s / lagrangePhiValue a d s := by
    apply (eq_div_iff hphi.ne').2
    exact hfixed.symm
  rw [htEq] at ht
  exact (not_le_of_gt hz) ht.2
theorem lagrangeInverseValue_fixedPoint_of_lt
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {s z : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hz0 : 0 ≤ z) (hz : z < s / lagrangePhiValue a d s) :
    lagrangeInverseValue a d z =
      z * lagrangePhiValue a d (lagrangeInverseValue a d z) := by
  have hsum := summable_lagrangeInversePowerSeries_of_lt
    a d ha hd hs hsd hz0 hz
  apply lagrangeInverseValue_fixedPoint_of_summable a d ha hd hz0 hsum
  intro i
  exact (lagrangeInverseValue_lt_comparison
    a d ha hd hs hsd hz0 hz).trans (hsd i)
private theorem sum_range_lagrangeInversePowerSeries_le_at_boundary
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {s z : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hz : z = s / lagrangePhiValue a d s) (N : ℕ) :
    ∑ n ∈ Finset.range N, PowerSeries.coeff n
      (PowerSeries.lagrangeInversePowerSeries a d) * z ^ n ≤ s := by
  let w := PowerSeries.lagrangeInversePowerSeries a d
  let c : ℕ → ℝ := fun n ↦ PowerSeries.coeff n w
  let q : ℕ → ℝ := fun m ↦ (m : ℝ) / ((m : ℝ) + 1)
  let t : ℕ → ℝ := fun m ↦ q m * z
  have hc0 : ∀ n, 0 ≤ c n := by
    intro n
    exact coeff_lagrangeInversePowerSeries_nonneg a d ha hd n
  have hphi : 0 < lagrangePhiValue a d s :=
    lagrangePhiValue_pos a d hd hsd
  have hzpos : 0 < z := by
    rw [hz]
    exact div_pos hs hphi
  have hq0 (m : ℕ) : 0 ≤ q m := by
    dsimp only [q]
    positivity
  have hq1 (m : ℕ) : q m < 1 := by
    dsimp only [q]
    rw [div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    linarith
  have ht0 (m : ℕ) : 0 ≤ t m :=
    mul_nonneg (hq0 m) hzpos.le
  have htz (m : ℕ) : t m < z := by
    exact mul_lt_of_lt_one_left hzpos (hq1 m)
  have htend : Tendsto t atTop (𝓝 z) := by
    have hqend : Tendsto q atTop (𝓝 (1 : ℝ)) := by
      exact tendsto_natCast_div_add_atTop (1 : ℝ)
    simpa only [t, one_mul] using! hqend.mul_const z
  have hlimit : Tendsto
      (fun m ↦ ∑ n ∈ Finset.range N, c n * (t m) ^ n)
      atTop (𝓝 (∑ n ∈ Finset.range N, c n * z ^ n)) := by
    apply tendsto_finsetSum
    intro n hn
    exact tendsto_const_nhds.mul (htend.pow n)
  apply le_of_tendsto hlimit
  exact Filter.Eventually.of_forall fun m ↦ by
    have hsumt : Summable (fun n ↦ c n * (t m) ^ n) := by
      exact summable_lagrangeInversePowerSeries_of_lt
        a d ha hd hs hsd (ht0 m) (by simpa only [hz] using! htz m)
    calc
      (∑ n ∈ Finset.range N, c n * (t m) ^ n) ≤
          ∑' n, c n * (t m) ^ n := by
        exact Summable.sum_le_tsum _
          (fun n hn ↦ mul_nonneg (hc0 n) (pow_nonneg (ht0 m) n)) hsumt
      _ = lagrangeInverseValue a d (t m) := by
        rfl
      _ ≤ s := (lagrangeInverseValue_lt_comparison
        a d ha hd hs hsd (ht0 m) (by simpa only [hz] using! htz m)).le
theorem summable_lagrangeInversePowerSeries_at_boundary
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {s z : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hz : z = s / lagrangePhiValue a d s) :
    Summable (fun n ↦ PowerSeries.coeff n
      (PowerSeries.lagrangeInversePowerSeries a d) * z ^ n) := by
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact (div_pos hs (lagrangePhiValue_pos a d hd hsd)).le
  apply summable_of_sum_range_le
  · intro n
    exact mul_nonneg
      (coeff_lagrangeInversePowerSeries_nonneg a d ha hd n)
      (pow_nonneg hz0 n)
  · exact sum_range_lagrangeInversePowerSeries_le_at_boundary
      a d ha hd hs hsd hz
theorem lagrangeInverseValue_le_at_boundary
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {s z : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hz : z = s / lagrangePhiValue a d s) :
    lagrangeInverseValue a d z ≤ s := by
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact (div_pos hs (lagrangePhiValue_pos a d hd hsd)).le
  unfold lagrangeInverseValue
  exact Real.tsum_le_of_sum_range_le
    (fun n ↦ mul_nonneg
      (coeff_lagrangeInversePowerSeries_nonneg a d ha hd n)
      (pow_nonneg hz0 n))
    (sum_range_lagrangeInversePowerSeries_le_at_boundary
      a d ha hd hs hsd hz)
theorem lagrangeInverseValue_fixedPoint_at_boundary
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (ha : ∀ i, 0 < a i) (hd : d ∈ positiveCoordinates iota)
    {s z : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hz : z = s / lagrangePhiValue a d s) :
    lagrangeInverseValue a d z =
      z * lagrangePhiValue a d (lagrangeInverseValue a d z) := by
  have hsum := summable_lagrangeInversePowerSeries_at_boundary
    a d ha hd hs hsd hz
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact (div_pos hs (lagrangePhiValue_pos a d hd hsd)).le
  apply lagrangeInverseValue_fixedPoint_of_summable a d ha hd
    hz0 hsum
  intro i
  exact (lagrangeInverseValue_le_at_boundary
    a d ha hd hs hsd hz).trans_lt (hsd i)
lemma inverseMonomial_nat_mul
    {iota : Type*} [Fintype iota] (a d : iota → ℝ) (n : ℕ) :
    inverseMonomial (fun i ↦ (n : ℝ) * a i) d =
      (inverseMonomial a d) ^ n := by
  rw [inverseMonomial, inverseMonomial, ← Real.exp_nat_mul]
  congr 1
  rw [mul_neg, Finset.mul_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem scaledLagrangeCoefficient_eq_inverseCoeff_mul_pow
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (hd : d ∈ positiveCoordinates iota) (n : ℕ) :
    scaledLagrangeCoefficient a n d =
      PowerSeries.coeff n (PowerSeries.lagrangeInversePowerSeries a d) *
        (inverseMonomial a d) ^ n := by
  classical
  by_cases hn0 : n = 0
  · subst n
    simp [scaledLagrangeCoefficient, scaledLagrangeTerm,
      scaledLagrangePrefactor]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [scaledLagrangeCoefficient_eq_mul_coeff_phi_pow a d hd hn]
    rw [← PowerSeries.coeff_lagrangeInversePowerSeries a d hn]
    rw [inverseMonomial_nat_mul]
    ring
def inverseWidthSeries {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) : ℝ :=
  2 * ∑' j, scaledLagrangeCoefficient a (2 * j + 1) d
def inverseWidthSeriesDirectional {iota : Type*} [Fintype iota]
    (a reference target : iota → ℝ) : ℝ :=
  2 * ∑' j, scaledLagrangeCoefficientDirectional a (2 * j + 1)
    reference target
lemma summable_odd_scaledLagrangeCoefficient
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (hsum : Summable (fun n ↦ scaledLagrangeCoefficient a n d)) :
    Summable (fun j ↦ scaledLagrangeCoefficient a (2 * j + 1) d) := by
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j + 1) := by
    intro m n hmn
    have hmul : 2 * m = 2 * n := Nat.add_right_cancel hmn
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  simpa only [Function.comp_apply] using! hsum.comp_injective hinj
theorem tendsto_inverseWidthOddTruncation
    {iota : Type*} [Fintype iota] (a d : iota → ℝ)
    (hsum : Summable (fun n ↦ scaledLagrangeCoefficient a n d)) :
    Tendsto (fun m ↦ inverseWidthOddTruncation a m d) atTop
      (𝓝 (inverseWidthSeries a d)) := by
  have hodd := summable_odd_scaledLagrangeCoefficient a d hsum
  have hshift : Tendsto (fun m : ℕ ↦ m + 1) atTop atTop := by
    exact tendsto_add_atTop_nat 1
  have hpartial := hodd.hasSum.tendsto_sum_nat.comp hshift
  simpa only [inverseWidthOddTruncation, inverseWidthSeries] using!
    hpartial.const_mul (2 : ℝ)
theorem tendsto_inverseWidthOddTruncationDirectional
    {iota : Type*} [Fintype iota]
    (a reference target : iota → ℝ)
    (hsum : Summable (fun j ↦ scaledLagrangeCoefficientDirectional a
      (2 * j + 1) reference target)) :
    Tendsto (fun m ↦ inverseWidthOddTruncationDirectional a m
      reference target) atTop
      (𝓝 (inverseWidthSeriesDirectional a reference target)) := by
  have hshift : Tendsto (fun m : ℕ ↦ m + 1) atTop atTop :=
    tendsto_add_atTop_nat 1
  have hpartial := hsum.hasSum.tendsto_sum_nat.comp hshift
  simpa only [inverseWidthOddTruncationDirectional,
    inverseWidthSeriesDirectional] using! hpartial.const_mul (2 : ℝ)
theorem inverseWidthSeries_supporting_of_summable
    {iota : Type*} [Fintype iota] (a : iota → ℝ)
    (ha : ∀ i, 0 < a i) {reference target : iota → ℝ}
    (href : reference ∈ positiveCoordinates iota)
    (htarget : target ∈ positiveCoordinates iota)
    (hsumReference : Summable (fun n ↦
      scaledLagrangeCoefficient a n reference))
    (hsumTarget : Summable (fun n ↦
      scaledLagrangeCoefficient a n target))
    (hsumDirectional : Summable (fun j ↦
      scaledLagrangeCoefficientDirectional a (2 * j + 1)
        reference target)) :
    inverseWidthSeries a reference +
        inverseWidthSeriesDirectional a reference target ≤
      inverseWidthSeries a target := by
  apply le_of_tendsto_of_tendsto
    ((tendsto_inverseWidthOddTruncation a reference hsumReference).add
      (tendsto_inverseWidthOddTruncationDirectional
        a reference target hsumDirectional))
    (tendsto_inverseWidthOddTruncation a target hsumTarget)
  exact Filter.Eventually.of_forall fun m ↦
    inverseWidthOddTruncation_supporting a ha m href htarget
lemma lagrangePhiValue_residual
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k y : ℝ} (hy : y < residualMinLocation C) :
    lagrangePhiValue (residualLagrangeAlpha C k) C.location y =
      Real.exp (-(1 / k) *
        ∑ i, C.weight i * Real.log (1 - y / C.location i)) := by
  classical
  have hbase (i : iota) : 0 < 1 - y / C.location i := by
    rw [sub_pos, div_lt_one (residual_locations_mem_positiveCoordinates C i)]
    exact hy.trans_le (residualMinLocation_le_location C i)
  unfold lagrangePhiValue
  calc
    (∏ i, 1 / (1 - y / C.location i) ^
        (residualLagrangeAlpha C k i)) =
        ∏ i, Real.exp (-(Real.log (1 - y / C.location i) *
          residualLagrangeAlpha C k i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Real.rpow_def_of_pos (hbase i), one_div, ← Real.exp_neg]
    _ = Real.exp (∑ i, -(Real.log (1 - y / C.location i) *
          residualLagrangeAlpha C k i)) := by
      rw [Real.exp_sum]
    _ = Real.exp (-(1 / k) *
        ∑ i, C.weight i * Real.log (1 - y / C.location i)) := by
      congr 1
      simp only [residualLagrangeAlpha, div_eq_mul_inv]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
theorem residualPsi_eq_div_lagrangePhiValue
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k y : ℝ} (hy : y < residualMinLocation C) :
    residualPsi C k y =
      y / lagrangePhiValue
        (residualLagrangeAlpha C k) C.location y := by
  rw [lagrangePhiValue_residual C hy]
  unfold residualPsi
  conv_rhs =>
    rw [div_eq_mul_inv, ← Real.exp_neg]
  congr 1
  ring_nf
lemma inverseMonomial_residualLagrangeAlpha
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    (k : ℝ) :
    inverseMonomial (residualLagrangeAlpha C k) C.location =
      residualScale C k := by
  rw [inverseMonomial, residualScale]
  congr 1
  simp only [residualLagrangeAlpha, div_eq_mul_inv]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem residual_scaledLagrangeCoefficient_eq
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k : ℝ} (n : ℕ) :
    scaledLagrangeCoefficient (residualLagrangeAlpha C k) n C.location =
      PowerSeries.coeff n (PowerSeries.lagrangeInversePowerSeries
        (residualLagrangeAlpha C k) C.location) *
          (residualScale C k) ^ n := by
  classical
  by_cases hn0 : n = 0
  · subst n
    simp [scaledLagrangeCoefficient, scaledLagrangeTerm,
      scaledLagrangePrefactor]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [scaledLagrangeCoefficient_eq_mul_coeff_phi_pow
      (residualLagrangeAlpha C k) C.location
      (residual_locations_mem_positiveCoordinates C) hn]
    rw [← PowerSeries.coeff_lagrangeInversePowerSeries
      (residualLagrangeAlpha C k) C.location hn]
    rw [inverseMonomial_nat_mul, inverseMonomial_residualLagrangeAlpha]
    ring
theorem lagrangeInverseValue_residualScale_eq_tsum_scaled
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    (k : ℝ) :
    lagrangeInverseValue (residualLagrangeAlpha C k) C.location
        (residualScale C k) =
      ∑' n, scaledLagrangeCoefficient
        (residualLagrangeAlpha C k) n C.location := by
  unfold lagrangeInverseValue
  apply tsum_congr
  intro n
  exact (residual_scaledLagrangeCoefficient_eq C n).symm
theorem summable_residual_lagrangeInverseSeries_of_separation
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k b : ℝ} (hk : 0 < k) (hsep : IsResidualSeparationPoint C k b) :
    Summable (fun n ↦ PowerSeries.coeff n
      (PowerSeries.lagrangeInversePowerSeries
        (residualLagrangeAlpha C k) C.location) *
          (residualScale C k) ^ n) := by
  let yc := residualCriticalPoint C k hk
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  have hpsi : residualPsi C k yc =
      yc / lagrangePhiValue
        (residualLagrangeAlpha C k) C.location yc := by
    exact residualPsi_eq_div_lagrangePhiValue C hyc.2
  rcases residual_strictSeparation_or_contact C hk hsep with
      hstrict | hcontact
  · apply summable_lagrangeInversePowerSeries_of_lt
      (residualLagrangeAlpha C k) C.location
      (residualLagrangeAlpha_pos C hk)
      (residual_locations_mem_positiveCoordinates C)
      hyc.1 (fun i ↦ hyc.2.trans_le (residualMinLocation_le_location C i))
      (residualScale_pos C k).le
    rw [← hpsi]
    exact hstrict
  · apply summable_lagrangeInversePowerSeries_at_boundary
      (residualLagrangeAlpha C k) C.location
      (residualLagrangeAlpha_pos C hk)
      (residual_locations_mem_positiveCoordinates C)
      hyc.1 (fun i ↦ hyc.2.trans_le (residualMinLocation_le_location C i))
    exact hcontact.trans hpsi
theorem summable_residual_scaledLagrangeCoefficient_of_separation
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k b : ℝ} (hk : 0 < k) (hsep : IsResidualSeparationPoint C k b) :
    Summable (fun n ↦ scaledLagrangeCoefficient
      (residualLagrangeAlpha C k) n C.location) := by
  apply (summable_residual_lagrangeInverseSeries_of_separation
    C hk hsep).congr
  intro n
  exact (residual_scaledLagrangeCoefficient_eq C n).symm
theorem tendsto_residualInverseWidthOddTruncation_of_separation
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k b : ℝ} (hk : 0 < k) (hsep : IsResidualSeparationPoint C k b) :
    Tendsto (fun m ↦ residualInverseWidthOddTruncation
      C k m C.location) atTop
      (𝓝 (inverseWidthSeries
        (residualLagrangeAlpha C k) C.location)) := by
  simpa only [residualInverseWidthOddTruncation] using!
    tendsto_inverseWidthOddTruncation
      (residualLagrangeAlpha C k) C.location
      (summable_residual_scaledLagrangeCoefficient_of_separation C hk hsep)
theorem inverseWidthSeries_residual_eq_inverseValue_sub_neg
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k b : ℝ} (hk : 0 < k) (hsep : IsResidualSeparationPoint C k b) :
    inverseWidthSeries (residualLagrangeAlpha C k) C.location =
      lagrangeInverseValue (residualLagrangeAlpha C k) C.location
          (residualScale C k) -
        lagrangeInverseValue (residualLagrangeAlpha C k) C.location
          (-residualScale C k) := by
  let c : ℕ → ℝ := fun n ↦ scaledLagrangeCoefficient
    (residualLagrangeAlpha C k) n C.location
  have hsum : Summable c :=
    summable_residual_scaledLagrangeCoefficient_of_separation C hk hsep
  have hinjEven : Function.Injective (fun j : ℕ ↦ 2 * j) := by
    intro m n hmn
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmn
  have hinjOdd : Function.Injective (fun j : ℕ ↦ 2 * j + 1) := by
    intro m n hmn
    exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel hmn)
  have hEven : Summable (fun j ↦ c (2 * j)) := by
    simpa only [Function.comp_apply] using! hsum.comp_injective hinjEven
  have hOdd : Summable (fun j ↦ c (2 * j + 1)) := by
    simpa only [Function.comp_apply] using! hsum.comp_injective hinjOdd
  let signed : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * c n
  have hSignedEven : Summable (fun j ↦ signed (2 * j)) := by
    simpa only [signed, pow_mul, neg_one_sq, one_pow, one_mul] using! hEven
  have hSignedOdd : Summable (fun j ↦ signed (2 * j + 1)) := by
    simpa [signed, pow_add, pow_mul] using! hOdd.neg
  have hsplit :
      (∑' j, c (2 * j)) + (∑' j, c (2 * j + 1)) = ∑' n, c n :=
    tsum_even_add_odd hEven hOdd
  have hsplitSigned :
      (∑' j, signed (2 * j)) + (∑' j, signed (2 * j + 1)) =
        ∑' n, signed n :=
    tsum_even_add_odd hSignedEven hSignedOdd
  have hpos : lagrangeInverseValue
      (residualLagrangeAlpha C k) C.location (residualScale C k) =
        ∑' n, c n := by
    exact lagrangeInverseValue_residualScale_eq_tsum_scaled C k
  have hneg : lagrangeInverseValue
      (residualLagrangeAlpha C k) C.location (-residualScale C k) =
        ∑' n, signed n := by
    unfold lagrangeInverseValue
    apply tsum_congr
    intro n
    change PowerSeries.coeff n (PowerSeries.lagrangeInversePowerSeries
        (residualLagrangeAlpha C k) C.location) *
          (-residualScale C k) ^ n =
      (-1 : ℝ) ^ n * scaledLagrangeCoefficient
        (residualLagrangeAlpha C k) n C.location
    rw [show -residualScale C k =
      (-1 : ℝ) * residualScale C k by ring, mul_pow]
    rw [residual_scaledLagrangeCoefficient_eq C n]
    ring
  have hsignedEven : (∑' j, signed (2 * j)) = ∑' j, c (2 * j) := by
    apply tsum_congr
    intro j
    simp [signed, pow_mul]
  have hsignedOdd : (∑' j, signed (2 * j + 1)) =
      -∑' j, c (2 * j + 1) := by
    rw [← tsum_neg]
    apply tsum_congr
    intro j
    simp [signed, pow_add, pow_mul]
  rw [inverseWidthSeries, hpos, hneg, ← hsplit, ← hsplitSigned,
    hsignedEven, hsignedOdd]
  ring
theorem residual_lagrangeInverseValue_le_critical_of_separation
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k b : ℝ} (hk : 0 < k) (hsep : IsResidualSeparationPoint C k b) :
    lagrangeInverseValue (residualLagrangeAlpha C k) C.location
        (residualScale C k) ≤ residualCriticalPoint C k hk := by
  let yc := residualCriticalPoint C k hk
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  have hpsi : residualPsi C k yc =
      yc / lagrangePhiValue
        (residualLagrangeAlpha C k) C.location yc := by
    exact residualPsi_eq_div_lagrangePhiValue C hyc.2
  rcases residual_strictSeparation_or_contact C hk hsep with
      hstrict | hcontact
  · exact (lagrangeInverseValue_lt_comparison
      (residualLagrangeAlpha C k) C.location
      (residualLagrangeAlpha_pos C hk)
      (residual_locations_mem_positiveCoordinates C)
      hyc.1 (fun i ↦ hyc.2.trans_le (residualMinLocation_le_location C i))
      (residualScale_pos C k).le (by rw [← hpsi]; exact hstrict)).le
  · apply lagrangeInverseValue_le_at_boundary
      (residualLagrangeAlpha C k) C.location
      (residualLagrangeAlpha_pos C hk)
      (residual_locations_mem_positiveCoordinates C)
      hyc.1 (fun i ↦ hyc.2.trans_le (residualMinLocation_le_location C i))
    exact hcontact.trans hpsi
theorem residual_lagrangeInverseValue_fixedPoint_of_separation
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k b : ℝ} (hk : 0 < k) (hsep : IsResidualSeparationPoint C k b) :
    lagrangeInverseValue (residualLagrangeAlpha C k) C.location
        (residualScale C k) =
      residualScale C k * lagrangePhiValue
        (residualLagrangeAlpha C k) C.location
        (lagrangeInverseValue (residualLagrangeAlpha C k) C.location
          (residualScale C k)) := by
  let yc := residualCriticalPoint C k hk
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  have hpsi : residualPsi C k yc =
      yc / lagrangePhiValue
        (residualLagrangeAlpha C k) C.location yc := by
    exact residualPsi_eq_div_lagrangePhiValue C hyc.2
  rcases residual_strictSeparation_or_contact C hk hsep with
      hstrict | hcontact
  · apply lagrangeInverseValue_fixedPoint_of_lt
      (residualLagrangeAlpha C k) C.location
      (residualLagrangeAlpha_pos C hk)
      (residual_locations_mem_positiveCoordinates C)
      hyc.1 (fun i ↦ hyc.2.trans_le (residualMinLocation_le_location C i))
      (residualScale_pos C k).le
    rw [← hpsi]
    exact hstrict
  · apply lagrangeInverseValue_fixedPoint_at_boundary
      (residualLagrangeAlpha C k) C.location
      (residualLagrangeAlpha_pos C hk)
      (residual_locations_mem_positiveCoordinates C)
      hyc.1 (fun i ↦ hyc.2.trans_le (residualMinLocation_le_location C i))
    exact hcontact.trans hpsi
theorem residualPsi_lagrangeInverseValue_eq_scale_of_separation
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k b : ℝ} (hk : 0 < k) (hsep : IsResidualSeparationPoint C k b) :
    residualPsi C k
        (lagrangeInverseValue (residualLagrangeAlpha C k) C.location
          (residualScale C k)) =
      residualScale C k := by
  let W := lagrangeInverseValue (residualLagrangeAlpha C k) C.location
    (residualScale C k)
  let yc := residualCriticalPoint C k hk
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  have hWle : W ≤ yc :=
    residual_lagrangeInverseValue_le_critical_of_separation C hk hsep
  have hWd (i : iota) : W < C.location i :=
    hWle.trans_lt (hyc.2.trans_le (residualMinLocation_le_location C i))
  have hphiW : 0 < lagrangePhiValue
      (residualLagrangeAlpha C k) C.location W :=
    lagrangePhiValue_pos _ _ (residual_locations_mem_positiveCoordinates C) hWd
  have hfixed : W = residualScale C k * lagrangePhiValue
      (residualLagrangeAlpha C k) C.location W :=
    residual_lagrangeInverseValue_fixedPoint_of_separation C hk hsep
  rw [residualPsi_eq_div_lagrangePhiValue C
    (hWle.trans_lt hyc.2)]
  exact (div_eq_iff hphiW.ne').2 hfixed
theorem residualPsi_strictMonoOn_nonpos
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (residualPsi C k) (Iic 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic 0)
  · exact (continuousOn_residualPsi_Iio C hk.ne').mono fun y hy ↦
      hy.trans_lt (residualMinLocation_pos C)
  · rw [interior_Iic]
    intro y hy
    have hyMin : y < residualMinLocation C :=
      hy.trans (residualMinLocation_pos C)
    rw [(hasDerivAt_residualPsi C hk.ne' hyMin).deriv]
    have hbalance : residualCriticalBalance C y ≤ 0 := by
      unfold residualCriticalBalance
      apply Finset.sum_nonpos
      intro i hi
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (C.weight_pos i).le hy.le)
        (residual_location_sub_pos C hyMin i).le
    exact mul_pos (Real.exp_pos _) (by
      have hdiv : residualCriticalBalance C y / k ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hbalance hk.le
      linarith)
theorem residualPsi_lagrangeInverseValue_neg_eq_neg_scale_of_separation
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k b : ℝ} (hk : 0 < k) (hsep : IsResidualSeparationPoint C k b) :
    residualPsi C k
        (lagrangeInverseValue (residualLagrangeAlpha C k) C.location
          (-residualScale C k)) =
      -residualScale C k := by
  let a := residualLagrangeAlpha C k
  let R := residualScale C k
  let Wpos := lagrangeInverseValue a C.location R
  let Wneg := lagrangeInverseValue a C.location (-R)
  let yc := residualCriticalPoint C k hk
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  have hsum := summable_residual_lagrangeInverseSeries_of_separation C hk hsep
  have hWposLe : Wpos ≤ yc :=
    residual_lagrangeInverseValue_le_critical_of_separation C hk hsep
  have hWposD (i : iota) : Wpos < C.location i :=
    hWposLe.trans_lt (hyc.2.trans_le (residualMinLocation_le_location C i))
  have hneg := lagrangeInverseValue_neg_fixedPoint_of_pos_summable
    a C.location (residualLagrangeAlpha_pos C hk)
    (residual_locations_mem_positiveCoordinates C)
    (residualScale_pos C k).le hsum hWposD
  have hWnegAbs : |Wneg| ≤ Wpos :=
    abs_lagrangeInverseValue_neg_le_pos a C.location
      (residualLagrangeAlpha_pos C hk)
      (residual_locations_mem_positiveCoordinates C)
      (residualScale_pos C k).le hsum
  have hWnegD (i : iota) : Wneg < C.location i :=
    (le_abs_self Wneg).trans hWnegAbs |>.trans_lt (hWposD i)
  have hphi : 0 < lagrangePhiValue a C.location Wneg :=
    lagrangePhiValue_pos a C.location
      (residual_locations_mem_positiveCoordinates C) hWnegD
  have hfixed : Wneg = (-R) * lagrangePhiValue a C.location Wneg :=
    hneg.2
  rw [residualPsi_eq_div_lagrangePhiValue C
    ((hWnegD (residualMinIndex C)).trans_le
      (by rw [location_residualMinIndex C]))]
  exact (div_eq_iff hphi.ne').2 hfixed
theorem residual_lagrangeInverseValue_neg_lt_zero_of_separation
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    {k b : ℝ} (hk : 0 < k) (hsep : IsResidualSeparationPoint C k b) :
    lagrangeInverseValue (residualLagrangeAlpha C k) C.location
      (-residualScale C k) < 0 := by
  let Wneg := lagrangeInverseValue (residualLagrangeAlpha C k) C.location
    (-residualScale C k)
  have hpsi := residualPsi_lagrangeInverseValue_neg_eq_neg_scale_of_separation
    C hk hsep
  rw [residualPsi] at hpsi
  have hexp : 0 < Real.exp ((1 / k) *
      ∑ i, C.weight i * Real.log (1 - Wneg / C.location i)) :=
    Real.exp_pos _
  have hR : 0 < residualScale C k := residualScale_pos C k
  nlinarith
theorem residual_lagrangeInverseValue_eq_critical_of_contact
    {iota : Type*} [Fintype iota] (C : ResidualConfiguration iota)
    (k : ℝ) (hk : 0 < k)
    (hcontact : residualScale C k =
      residualPsi C k (residualCriticalPoint C k hk)) :
    lagrangeInverseValue (residualLagrangeAlpha C k) C.location
        (residualScale C k) = residualCriticalPoint C k hk := by
  let W := lagrangeInverseValue (residualLagrangeAlpha C k) C.location
    (residualScale C k)
  let yc := residualCriticalPoint C k hk
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  have hsep : IsResidualSeparationPoint C k yc := by
    refine ⟨hyc.1, fun i ↦
      hyc.2.trans_le (residualMinLocation_le_location C i), ?_⟩
    exact (residualPotential_nonneg_iff_scale_le_psi_of_pos
      C hk hyc.1 hyc.2).2 hcontact.le
  have hWle : W ≤ yc :=
    residual_lagrangeInverseValue_le_critical_of_separation C hk hsep
  have hpsiW : residualPsi C k W = residualScale C k :=
    residualPsi_lagrangeInverseValue_eq_scale_of_separation C hk hsep
  have hW0 : 0 ≤ W := by
    unfold W lagrangeInverseValue
    exact tsum_nonneg fun n ↦ mul_nonneg
      (coeff_lagrangeInversePowerSeries_nonneg _ _
        (residualLagrangeAlpha_pos C hk)
        (residual_locations_mem_positiveCoordinates C) n)
      (pow_nonneg (residualScale_pos C k).le n)
  apply (residualPsi_strictMonoOn_left C k hk).injOn
    ⟨hW0, hWle⟩ ⟨hyc.1.le, le_rfl⟩
  rw [hpsiW, hcontact]
end
end Erdos1038
end
