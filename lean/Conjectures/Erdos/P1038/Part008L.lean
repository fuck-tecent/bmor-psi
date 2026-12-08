import Conjectures.Erdos.P1038.Part007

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
open Filter Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
def RealSequenceBoundedBy (coefficient : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ n, |coefficient n| ≤ C
lemma RealSequenceBoundedBy.nonneg
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C) : 0 ≤ C := by
  exact (abs_nonneg (coefficient 0)).trans (hbound 0)
theorem abs_evenSecondKindAngularMode_le (m : ℕ) (theta : ℝ) :
    |evenSecondKindAngularMode m theta| ≤ 2 * m + 1 := by
  unfold evenSecondKindAngularMode
  have hsum :
      |∑ l ∈ Finset.range m,
          2 * Real.cos (((2 * (l + 1) : ℕ) : ℝ) * theta)| ≤
        ∑ l ∈ Finset.range m,
          |2 * Real.cos (((2 * (l + 1) : ℕ) : ℝ) * theta)| :=
    Finset.abs_sum_le_sum_abs _ _
  calc
    |1 + ∑ l ∈ Finset.range m,
          2 * Real.cos (((2 * (l + 1) : ℕ) : ℝ) * theta)| ≤
        1 + |∑ l ∈ Finset.range m,
          2 * Real.cos (((2 * (l + 1) : ℕ) : ℝ) * theta)| := by
      simpa using! abs_add_le (1 : ℝ)
        (∑ l ∈ Finset.range m,
          2 * Real.cos (((2 * (l + 1) : ℕ) : ℝ) * theta))
    _ ≤ 1 + ∑ l ∈ Finset.range m,
          |2 * Real.cos (((2 * (l + 1) : ℕ) : ℝ) * theta)| :=
      by simpa [add_comm] using! add_le_add_left hsum 1
    _ ≤ 1 + ∑ _l ∈ Finset.range m, (2 : ℝ) := by
      gcongr with l hl
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.abs_cos_le_one
        (((2 * (l + 1) : ℕ) : ℝ) * theta)]
    _ = 2 * m + 1 := by simp; ring
theorem abs_oddSecondKindAngularMode_le (m : ℕ) (theta : ℝ) :
    |oddSecondKindAngularMode m theta| ≤ 2 * m := by
  unfold oddSecondKindAngularMode
  calc
    |∑ l ∈ Finset.range m,
        2 * Real.cos (((2 * l + 1 : ℕ) : ℝ) * theta)| ≤
      ∑ l ∈ Finset.range m,
        |2 * Real.cos (((2 * l + 1 : ℕ) : ℝ) * theta)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.range m, (2 : ℝ) := by
      gcongr with l hl
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.abs_cos_le_one
        (((2 * l + 1 : ℕ) : ℝ) * theta)]
    _ = 2 * m := by
      simp
      ring
private lemma evenFrequency_injective :
    Function.Injective (fun m : ℕ ↦ 2 * (m + 1)) := by
  intro m n h
  have h' : m + 1 = n + 1 :=
    Nat.mul_left_cancel (by norm_num : 0 < 2) h
  omega
private lemma oddFrequency_injective :
    Function.Injective (fun m : ℕ ↦ 2 * m + 1) := by
  intro m n h
  have h' : 2 * m = 2 * n := Nat.add_right_cancel h
  exact Nat.mul_left_cancel (by norm_num : 0 < 2) h'
private lemma summable_absLambda_evenFrequency
    {lambda : ℝ} (hlambda : |lambda| < 1) :
    Summable (fun m : ℕ ↦ |lambda| ^ (2 * (m + 1))) := by
  exact (summable_geometric_of_lt_one (abs_nonneg lambda) hlambda).comp_injective
    evenFrequency_injective
private lemma summable_absLambda_oddFrequency
    {lambda : ℝ} (hlambda : |lambda| < 1) :
    Summable (fun m : ℕ ↦ |lambda| ^ (2 * m + 1)) := by
  exact (summable_geometric_of_lt_one (abs_nonneg lambda) hlambda).comp_injective
    oddFrequency_injective
lemma summable_platformAbelEvenCoefficient
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    Summable (fun m : ℕ ↦
      lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) := by
  have hmajor := (summable_absLambda_evenFrequency hlambda).mul_left C
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |lambda| ^ (2 * (m + 1)) * |coefficient (2 * (m + 1))| ≤
        |lambda| ^ (2 * (m + 1)) * C :=
      mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg (abs_nonneg lambda) _)
    _ = C * |lambda| ^ (2 * (m + 1)) := by ring
lemma summable_platformAbelOddCoefficient
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    Summable (fun m : ℕ ↦
      lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) := by
  have hmajor := (summable_absLambda_oddFrequency hlambda).mul_left C
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |lambda| ^ (2 * m + 1) * |coefficient (2 * m + 1)| ≤
        |lambda| ^ (2 * m + 1) * C :=
      mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg (abs_nonneg lambda) _)
    _ = C * |lambda| ^ (2 * m + 1) := by ring
def platformAbelEvenCosineTerm
    (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) (theta : ℝ) : ℝ :=
  2 * (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) *
    Real.cos (((2 * (m + 1) : ℕ) : ℝ) * theta)
def platformAbelOddCosineTerm
    (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) (theta : ℝ) : ℝ :=
  2 * (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) *
    Real.cos (((2 * m + 1 : ℕ) : ℝ) * theta)
lemma continuous_platformAbelEvenCosineTerm
    (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) :
    Continuous (platformAbelEvenCosineTerm coefficient lambda m) := by
  unfold platformAbelEvenCosineTerm
  fun_prop
lemma continuous_platformAbelOddCosineTerm
    (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) :
    Continuous (platformAbelOddCosineTerm coefficient lambda m) := by
  unfold platformAbelOddCosineTerm
  fun_prop
lemma summable_platformAbelEvenCosineTerm
    {coefficient : ℕ → ℝ} {lambda C theta : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    Summable (fun m : ℕ ↦
      platformAbelEvenCosineTerm coefficient lambda m theta) := by
  have hmajor :=
    ((summable_absLambda_evenFrequency hlambda).mul_left (2 * C))
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_eq_abs]
  unfold platformAbelEvenCosineTerm
  rw [abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcos := Real.abs_cos_le_one
    (((2 * (m + 1) : ℕ) : ℝ) * theta)
  have hcoefficient :
      |lambda| ^ (2 * (m + 1)) *
          |coefficient (2 * (m + 1))| ≤
        |lambda| ^ (2 * (m + 1)) * C :=
    mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg (abs_nonneg lambda) _)
  have hcoefficientTwo :
      2 * (|lambda| ^ (2 * (m + 1)) *
          |coefficient (2 * (m + 1))|) ≤
        2 * (|lambda| ^ (2 * (m + 1)) * C) :=
    mul_le_mul_of_nonneg_left hcoefficient (by norm_num)
  have hmajorNonneg :
      0 ≤ 2 * (|lambda| ^ (2 * (m + 1)) * C) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg (abs_nonneg lambda) _) hbound.nonneg)
  calc
    2 * (|lambda| ^ (2 * (m + 1)) *
          |coefficient (2 * (m + 1))|) *
        |Real.cos (((2 * (m + 1) : ℕ) : ℝ) * theta)| ≤
      2 * (|lambda| ^ (2 * (m + 1)) * C) * 1 := by
        exact (mul_le_mul_of_nonneg_right hcoefficientTwo
          (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hcos hmajorNonneg)
    _ = (2 * C) * |lambda| ^ (2 * (m + 1)) := by ring
lemma summable_platformAbelOddCosineTerm
    {coefficient : ℕ → ℝ} {lambda C theta : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    Summable (fun m : ℕ ↦
      platformAbelOddCosineTerm coefficient lambda m theta) := by
  have hmajor :=
    ((summable_absLambda_oddFrequency hlambda).mul_left (2 * C))
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_eq_abs]
  unfold platformAbelOddCosineTerm
  rw [abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcos := Real.abs_cos_le_one
    (((2 * m + 1 : ℕ) : ℝ) * theta)
  have hcoefficient :
      |lambda| ^ (2 * m + 1) * |coefficient (2 * m + 1)| ≤
        |lambda| ^ (2 * m + 1) * C :=
    mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg (abs_nonneg lambda) _)
  have hcoefficientTwo :
      2 * (|lambda| ^ (2 * m + 1) * |coefficient (2 * m + 1)|) ≤
        2 * (|lambda| ^ (2 * m + 1) * C) :=
    mul_le_mul_of_nonneg_left hcoefficient (by norm_num)
  have hmajorNonneg : 0 ≤ 2 * (|lambda| ^ (2 * m + 1) * C) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg (abs_nonneg lambda) _) hbound.nonneg)
  calc
    2 * (|lambda| ^ (2 * m + 1) *
          |coefficient (2 * m + 1)|) *
        |Real.cos (((2 * m + 1 : ℕ) : ℝ) * theta)| ≤
      2 * (|lambda| ^ (2 * m + 1) * C) * 1 := by
        exact (mul_le_mul_of_nonneg_right hcoefficientTwo
          (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hcos hmajorNonneg)
    _ = (2 * C) * |lambda| ^ (2 * m + 1) := by ring
lemma abs_platformAbelEvenCosineTerm_le
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (lambda : ℝ) (m : ℕ) (theta : ℝ) :
    |platformAbelEvenCosineTerm coefficient lambda m theta| ≤
      (2 * C) * |lambda| ^ (2 * (m + 1)) := by
  unfold platformAbelEvenCosineTerm
  rw [abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcoefficient :
      |lambda| ^ (2 * (m + 1)) *
          |coefficient (2 * (m + 1))| ≤
        |lambda| ^ (2 * (m + 1)) * C :=
    mul_le_mul_of_nonneg_left (hbound _)
      (pow_nonneg (abs_nonneg lambda) _)
  calc
    2 * (|lambda| ^ (2 * (m + 1)) *
          |coefficient (2 * (m + 1))|) *
        |Real.cos (((2 * (m + 1) : ℕ) : ℝ) * theta)| ≤
      2 * (|lambda| ^ (2 * (m + 1)) * C) * 1 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hcoefficient (by norm_num))
          (Real.abs_cos_le_one _)
          (abs_nonneg _)
          (mul_nonneg (by norm_num)
            (mul_nonneg (pow_nonneg (abs_nonneg lambda) _)
              hbound.nonneg))
    _ = (2 * C) * |lambda| ^ (2 * (m + 1)) := by ring
lemma abs_platformAbelOddCosineTerm_le
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (lambda : ℝ) (m : ℕ) (theta : ℝ) :
    |platformAbelOddCosineTerm coefficient lambda m theta| ≤
      (2 * C) * |lambda| ^ (2 * m + 1) := by
  unfold platformAbelOddCosineTerm
  rw [abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcoefficient :
      |lambda| ^ (2 * m + 1) * |coefficient (2 * m + 1)| ≤
        |lambda| ^ (2 * m + 1) * C :=
    mul_le_mul_of_nonneg_left (hbound _)
      (pow_nonneg (abs_nonneg lambda) _)
  calc
    2 * (|lambda| ^ (2 * m + 1) *
          |coefficient (2 * m + 1)|) *
        |Real.cos (((2 * m + 1 : ℕ) : ℝ) * theta)| ≤
      2 * (|lambda| ^ (2 * m + 1) * C) * 1 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hcoefficient (by norm_num))
          (Real.abs_cos_le_one _)
          (abs_nonneg _)
          (mul_nonneg (by norm_num)
            (mul_nonneg (pow_nonneg (abs_nonneg lambda) _)
              hbound.nonneg))
    _ = (2 * C) * |lambda| ^ (2 * m + 1) := by ring
def platformAbelEvenCosineContinuousTerm
    (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) : C(ℝ, ℝ) where
  toFun := platformAbelEvenCosineTerm coefficient lambda m
  continuous_toFun :=
    continuous_platformAbelEvenCosineTerm coefficient lambda m
def platformAbelOddCosineContinuousTerm
    (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) : C(ℝ, ℝ) where
  toFun := platformAbelOddCosineTerm coefficient lambda m
  continuous_toFun :=
    continuous_platformAbelOddCosineTerm coefficient lambda m
lemma platformAbelEvenCosineContinuousTerm_norm_restrict_le
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (lambda : ℝ) (K : TopologicalSpace.Compacts ℝ) (m : ℕ) :
    ‖(platformAbelEvenCosineContinuousTerm
        coefficient lambda m).restrict K‖ ≤
      (2 * C) * |lambda| ^ (2 * (m + 1)) := by
  apply (ContinuousMap.norm_le _
    (mul_nonneg (mul_nonneg (by norm_num) hbound.nonneg)
      (pow_nonneg (abs_nonneg lambda) _))).2
  intro theta
  change |platformAbelEvenCosineTerm
    coefficient lambda m theta.1| ≤ _
  exact abs_platformAbelEvenCosineTerm_le hbound lambda m theta.1
lemma platformAbelOddCosineContinuousTerm_norm_restrict_le
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (lambda : ℝ) (K : TopologicalSpace.Compacts ℝ) (m : ℕ) :
    ‖(platformAbelOddCosineContinuousTerm
        coefficient lambda m).restrict K‖ ≤
      (2 * C) * |lambda| ^ (2 * m + 1) := by
  apply (ContinuousMap.norm_le _
    (mul_nonneg (mul_nonneg (by norm_num) hbound.nonneg)
      (pow_nonneg (abs_nonneg lambda) _))).2
  intro theta
  change |platformAbelOddCosineTerm
    coefficient lambda m theta.1| ≤ _
  exact abs_platformAbelOddCosineTerm_le hbound lambda m theta.1
theorem summable_platformAbelEvenCosineContinuousTerm_restrict_norm
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (K : TopologicalSpace.Compacts ℝ) :
    Summable (fun m : ℕ ↦
      ‖(platformAbelEvenCosineContinuousTerm
        coefficient lambda m).restrict K‖) := by
  have hmajor :=
    (summable_absLambda_evenFrequency hlambda).mul_left (2 * C)
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact platformAbelEvenCosineContinuousTerm_norm_restrict_le
    hbound lambda K m
theorem summable_platformAbelOddCosineContinuousTerm_restrict_norm
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (K : TopologicalSpace.Compacts ℝ) :
    Summable (fun m : ℕ ↦
      ‖(platformAbelOddCosineContinuousTerm
        coefficient lambda m).restrict K‖) := by
  have hmajor :=
    (summable_absLambda_oddFrequency hlambda).mul_left (2 * C)
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact platformAbelOddCosineContinuousTerm_norm_restrict_le
    hbound lambda K m
def platformAbelCosineSeries
    (f0 : ℝ) (coefficient : ℕ → ℝ) (lambda theta : ℝ) : ℝ :=
  f0 +
    ∑' m : ℕ, platformAbelEvenCosineTerm coefficient lambda m theta +
    ∑' m : ℕ, platformAbelOddCosineTerm coefficient lambda m theta
def platformAbelEndpointSeriesValue
    (f0 : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) : ℝ :=
  f0 +
    ∑' m : ℕ,
      2 * (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) -
    ∑' m : ℕ,
      2 * (lambda ^ (2 * m + 1) * coefficient (2 * m + 1))
lemma platformAbelFiniteCosinePolynomial_eq_fin_sums
    (f0 : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ)
    (theta : ℝ) :
    platformAbelFiniteCosinePolynomial f0 coefficient lambda N theta =
      f0 +
        ∑ m : Fin N,
          platformAbelEvenCosineTerm coefficient lambda m.1 theta +
        ∑ m : Fin N,
          platformAbelOddCosineTerm coefficient lambda m.1 theta := by
  unfold platformAbelFiniteCosinePolynomial
    finiteEndpointCosinePolynomial platformAbelEvenCosineTerm
    platformAbelOddCosineTerm platformAbelEvenCoefficient
    platformAbelOddCoefficient
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [mul_assoc]
lemma platformAbelFiniteCosinePolynomial_eq_range_sums
    (f0 : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ)
    (theta : ℝ) :
    platformAbelFiniteCosinePolynomial f0 coefficient lambda N theta =
      f0 +
        ∑ m ∈ Finset.range N,
          platformAbelEvenCosineTerm coefficient lambda m theta +
        ∑ m ∈ Finset.range N,
          platformAbelOddCosineTerm coefficient lambda m theta := by
  have heven :
      (∑ m : Fin N,
        platformAbelEvenCosineTerm coefficient lambda m.1 theta) =
        ∑ m ∈ Finset.range N,
          platformAbelEvenCosineTerm coefficient lambda m theta :=
    Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ platformAbelEvenCosineTerm
        coefficient lambda m theta) N
  have hodd :
      (∑ m : Fin N,
        platformAbelOddCosineTerm coefficient lambda m.1 theta) =
        ∑ m ∈ Finset.range N,
          platformAbelOddCosineTerm coefficient lambda m theta :=
    Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ platformAbelOddCosineTerm
        coefficient lambda m theta) N
  rw [platformAbelFiniteCosinePolynomial_eq_fin_sums, heven, hodd]
lemma platformAbelFiniteCosinePolynomial_at_pi_eq_range_sums
    (f0 : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ) :
    platformAbelFiniteCosinePolynomial f0 coefficient lambda N Real.pi =
      f0 +
        ∑ m ∈ Finset.range N,
          2 * (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) -
        ∑ m ∈ Finset.range N,
          2 * (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) := by
  have heven :
      (∑ m : Fin N,
        2 * (lambda ^ (2 * (m.1 + 1)) *
          coefficient (2 * (m.1 + 1)))) =
        ∑ m ∈ Finset.range N,
          2 * (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) :=
    Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ 2 * (lambda ^ (2 * (m + 1)) *
        coefficient (2 * (m + 1)))) N
  have hodd :
      (∑ m : Fin N,
        2 * (lambda ^ (2 * m.1 + 1) * coefficient (2 * m.1 + 1))) =
        ∑ m ∈ Finset.range N,
          2 * (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) :=
    Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ 2 * (lambda ^ (2 * m + 1) *
        coefficient (2 * m + 1))) N
  rw [platformAbelFiniteCosinePolynomial_at_pi,
    Finset.mul_sum, Finset.mul_sum, heven, hodd]
theorem tendsto_platformAbelFiniteCosinePolynomial
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (f0 theta : ℝ) :
    Tendsto
      (fun N ↦ platformAbelFiniteCosinePolynomial
        f0 coefficient lambda N theta)
      atTop (nhds (platformAbelCosineSeries
        f0 coefficient lambda theta)) := by
  have heven :=
    (summable_platformAbelEvenCosineTerm
      (theta := theta) hlambda hbound).hasSum.tendsto_sum_nat
  have hodd :=
    (summable_platformAbelOddCosineTerm
      (theta := theta) hlambda hbound).hasSum.tendsto_sum_nat
  have hconst : Tendsto (fun _N : ℕ ↦ f0) atTop (nhds f0) :=
    tendsto_const_nhds
  have hsum := (hconst.add heven).add hodd
  simpa only [platformAbelFiniteCosinePolynomial_eq_range_sums,
    platformAbelCosineSeries] using! hsum
theorem tendsto_platformAbelFiniteCosinePolynomial_at_pi
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (f0 : ℝ) :
    Tendsto
      (fun N ↦ platformAbelFiniteCosinePolynomial
        f0 coefficient lambda N Real.pi)
      atTop (nhds (platformAbelEndpointSeriesValue
        f0 coefficient lambda)) := by
  have hevenSummable :=
    (summable_platformAbelEvenCoefficient hlambda hbound).mul_left 2
  have hoddSummable :=
    (summable_platformAbelOddCoefficient hlambda hbound).mul_left 2
  have heven := hevenSummable.hasSum.tendsto_sum_nat
  have hodd := hoddSummable.hasSum.tendsto_sum_nat
  have hconst : Tendsto (fun _N : ℕ ↦ f0) atTop (nhds f0) :=
    tendsto_const_nhds
  have hsum := (hconst.add heven).sub hodd
  simpa only [platformAbelFiniteCosinePolynomial_at_pi_eq_range_sums,
    platformAbelEndpointSeriesValue] using! hsum
end
end Erdos1038
end
section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
def platformAbelEvenHilbertTerm
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ)
    (theta : ℝ) : ℝ :=
  (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) *
    ((2 / r) * (-oddSecondKindAngularMode (m + 1) theta))
def platformAbelOddHilbertTerm
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ)
    (theta : ℝ) : ℝ :=
  (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) *
    ((2 / r) * (-evenSecondKindAngularMode m theta))
lemma continuous_platformAbelEvenHilbertTerm
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) :
    Continuous (platformAbelEvenHilbertTerm r coefficient lambda m) := by
  unfold platformAbelEvenHilbertTerm
  exact continuous_const.mul
    (continuous_const.mul
      (continuous_oddSecondKindAngularMode (m + 1)).neg)
lemma continuous_platformAbelOddHilbertTerm
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) :
    Continuous (platformAbelOddHilbertTerm r coefficient lambda m) := by
  unfold platformAbelOddHilbertTerm
  exact continuous_const.mul
    (continuous_const.mul
      (continuous_evenSecondKindAngularMode m).neg)
private lemma abelHilbertEvenFrequency_injective :
    Function.Injective (fun m : ℕ ↦ 2 * (m + 1)) := by
  intro m n h
  have h' : m + 1 = n + 1 :=
    Nat.mul_left_cancel (by norm_num : 0 < 2) h
  omega
private lemma abelHilbertOddFrequency_injective :
    Function.Injective (fun m : ℕ ↦ 2 * m + 1) := by
  intro m n h
  have h' : 2 * m = 2 * n := Nat.add_right_cancel h
  exact Nat.mul_left_cancel (by norm_num : 0 < 2) h'
private lemma summable_frequency_mul_absLambda_pow
    {lambda : ℝ} (hlambda : |lambda| < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) * |lambda| ^ n) := by
  have hnorm : ‖|lambda|‖ < (1 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_abs] using! hlambda
  simpa only [pow_one, Real.norm_eq_abs, abs_abs] using!
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := |lambda|) hnorm)
private lemma summable_evenFrequency_mul_absLambda_pow
    {lambda : ℝ} (hlambda : |lambda| < 1) :
    Summable (fun m : ℕ ↦
      ((2 * (m + 1) : ℕ) : ℝ) * |lambda| ^ (2 * (m + 1))) := by
  exact (summable_frequency_mul_absLambda_pow hlambda).comp_injective
    abelHilbertEvenFrequency_injective
private lemma summable_oddFrequency_mul_absLambda_pow
    {lambda : ℝ} (hlambda : |lambda| < 1) :
    Summable (fun m : ℕ ↦
      ((2 * m + 1 : ℕ) : ℝ) * |lambda| ^ (2 * m + 1)) := by
  exact (summable_frequency_mul_absLambda_pow hlambda).comp_injective
    abelHilbertOddFrequency_injective
lemma abs_platformAbelEvenHilbertTerm_le
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (r lambda : ℝ) (m : ℕ) (theta : ℝ) :
    |platformAbelEvenHilbertTerm r coefficient lambda m theta| ≤
      (|2 / r| * C) *
        (((2 * (m + 1) : ℕ) : ℝ) * |lambda| ^ (2 * (m + 1))) := by
  have hmode :
      |oddSecondKindAngularMode (m + 1) theta| ≤
        ((2 * (m + 1) : ℕ) : ℝ) := by
    calc
      |oddSecondKindAngularMode (m + 1) theta| ≤
          2 * ((m + 1 : ℕ) : ℝ) :=
        abs_oddSecondKindAngularMode_le (m + 1) theta
      _ = ((2 * (m + 1) : ℕ) : ℝ) := by norm_num
  have hcoefficient :
      |lambda| ^ (2 * (m + 1)) * |coefficient (2 * (m + 1))| ≤
        |lambda| ^ (2 * (m + 1)) * C :=
    mul_le_mul_of_nonneg_left (hbound _)
      (pow_nonneg (abs_nonneg lambda) _)
  have hmodeFactor :
      |2 / r| * |oddSecondKindAngularMode (m + 1) theta| ≤
        |2 / r| * (((2 * (m + 1) : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hmode (abs_nonneg _)
  unfold platformAbelEvenHilbertTerm
  rw [abs_mul, abs_mul, abs_pow, abs_mul, abs_neg]
  calc
    |lambda| ^ (2 * (m + 1)) * |coefficient (2 * (m + 1))| *
          (|2 / r| * |oddSecondKindAngularMode (m + 1) theta|) ≤
        |lambda| ^ (2 * (m + 1)) * C *
          (|2 / r| * (((2 * (m + 1) : ℕ) : ℝ)) ) := by
      exact mul_le_mul hcoefficient hmodeFactor
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (pow_nonneg (abs_nonneg lambda) _) hbound.nonneg)
    _ = (|2 / r| * C) *
        (((2 * (m + 1) : ℕ) : ℝ) * |lambda| ^ (2 * (m + 1))) := by
      ring
lemma abs_platformAbelOddHilbertTerm_le
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (r lambda : ℝ) (m : ℕ) (theta : ℝ) :
    |platformAbelOddHilbertTerm r coefficient lambda m theta| ≤
      (|2 / r| * C) *
        (((2 * m + 1 : ℕ) : ℝ) * |lambda| ^ (2 * m + 1)) := by
  have hmode :
      |evenSecondKindAngularMode m theta| ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    calc
      |evenSecondKindAngularMode m theta| ≤ 2 * (m : ℝ) + 1 :=
        abs_evenSecondKindAngularMode_le m theta
      _ = ((2 * m + 1 : ℕ) : ℝ) := by norm_num
  have hcoefficient :
      |lambda| ^ (2 * m + 1) * |coefficient (2 * m + 1)| ≤
        |lambda| ^ (2 * m + 1) * C :=
    mul_le_mul_of_nonneg_left (hbound _)
      (pow_nonneg (abs_nonneg lambda) _)
  have hmodeFactor :
      |2 / r| * |evenSecondKindAngularMode m theta| ≤
        |2 / r| * (((2 * m + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hmode (abs_nonneg _)
  unfold platformAbelOddHilbertTerm
  rw [abs_mul, abs_mul, abs_pow, abs_mul, abs_neg]
  calc
    |lambda| ^ (2 * m + 1) * |coefficient (2 * m + 1)| *
          (|2 / r| * |evenSecondKindAngularMode m theta|) ≤
        |lambda| ^ (2 * m + 1) * C *
          (|2 / r| * (((2 * m + 1 : ℕ) : ℝ))) := by
      exact mul_le_mul hcoefficient hmodeFactor
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (pow_nonneg (abs_nonneg lambda) _) hbound.nonneg)
    _ = (|2 / r| * C) *
        (((2 * m + 1 : ℕ) : ℝ) * |lambda| ^ (2 * m + 1)) := by
      ring
lemma summable_platformAbelEvenHilbertTerm
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (r theta : ℝ) :
    Summable (fun m : ℕ ↦
      platformAbelEvenHilbertTerm r coefficient lambda m theta) := by
  have hmajor :=
    (summable_evenFrequency_mul_absLambda_pow hlambda).mul_left
      (|2 / r| * C)
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_eq_abs]
  exact abs_platformAbelEvenHilbertTerm_le hbound r lambda m theta
lemma summable_platformAbelOddHilbertTerm
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (r theta : ℝ) :
    Summable (fun m : ℕ ↦
      platformAbelOddHilbertTerm r coefficient lambda m theta) := by
  have hmajor :=
    (summable_oddFrequency_mul_absLambda_pow hlambda).mul_left
      (|2 / r| * C)
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_eq_abs]
  exact abs_platformAbelOddHilbertTerm_le hbound r lambda m theta
def platformAbelEvenHilbertContinuousTerm
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) : C(ℝ, ℝ) where
  toFun := platformAbelEvenHilbertTerm r coefficient lambda m
  continuous_toFun :=
    continuous_platformAbelEvenHilbertTerm r coefficient lambda m
def platformAbelOddHilbertContinuousTerm
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) : C(ℝ, ℝ) where
  toFun := platformAbelOddHilbertTerm r coefficient lambda m
  continuous_toFun :=
    continuous_platformAbelOddHilbertTerm r coefficient lambda m
lemma platformAbelEvenHilbertContinuousTerm_norm_restrict_le
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (r lambda : ℝ) (K : TopologicalSpace.Compacts ℝ) (m : ℕ) :
    ‖(platformAbelEvenHilbertContinuousTerm
        r coefficient lambda m).restrict K‖ ≤
      (|2 / r| * C) *
        (((2 * (m + 1) : ℕ) : ℝ) * |lambda| ^ (2 * (m + 1))) := by
  apply (ContinuousMap.norm_le _
    (mul_nonneg
      (mul_nonneg (abs_nonneg _) hbound.nonneg)
      (mul_nonneg (by positivity) (pow_nonneg (abs_nonneg lambda) _)))).2
  intro theta
  change |platformAbelEvenHilbertTerm
    r coefficient lambda m theta.1| ≤ _
  exact abs_platformAbelEvenHilbertTerm_le hbound r lambda m theta.1
lemma platformAbelOddHilbertContinuousTerm_norm_restrict_le
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (r lambda : ℝ) (K : TopologicalSpace.Compacts ℝ) (m : ℕ) :
    ‖(platformAbelOddHilbertContinuousTerm
        r coefficient lambda m).restrict K‖ ≤
      (|2 / r| * C) *
        (((2 * m + 1 : ℕ) : ℝ) * |lambda| ^ (2 * m + 1)) := by
  apply (ContinuousMap.norm_le _
    (mul_nonneg
      (mul_nonneg (abs_nonneg _) hbound.nonneg)
      (mul_nonneg (by positivity) (pow_nonneg (abs_nonneg lambda) _)))).2
  intro theta
  change |platformAbelOddHilbertTerm
    r coefficient lambda m theta.1| ≤ _
  exact abs_platformAbelOddHilbertTerm_le hbound r lambda m theta.1
theorem summable_platformAbelEvenHilbertContinuousTerm_restrict_norm
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (r : ℝ) (K : TopologicalSpace.Compacts ℝ) :
    Summable (fun m : ℕ ↦
      ‖(platformAbelEvenHilbertContinuousTerm
        r coefficient lambda m).restrict K‖) := by
  have hmajor :=
    (summable_evenFrequency_mul_absLambda_pow hlambda).mul_left
      (|2 / r| * C)
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact platformAbelEvenHilbertContinuousTerm_norm_restrict_le
    hbound r lambda K m
theorem summable_platformAbelOddHilbertContinuousTerm_restrict_norm
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (r : ℝ) (K : TopologicalSpace.Compacts ℝ) :
    Summable (fun m : ℕ ↦
      ‖(platformAbelOddHilbertContinuousTerm
        r coefficient lambda m).restrict K‖) := by
  have hmajor :=
    (summable_oddFrequency_mul_absLambda_pow hlambda).mul_left
      (|2 / r| * C)
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact platformAbelOddHilbertContinuousTerm_norm_restrict_le
    hbound r lambda K m
def platformAbelHilbertSeries
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda theta : ℝ) : ℝ :=
  (∑' m : ℕ, platformAbelEvenHilbertTerm
      r coefficient lambda m theta) +
    ∑' m : ℕ, platformAbelOddHilbertTerm
      r coefficient lambda m theta
theorem continuous_platformAbelHilbertSeries
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) (r : ℝ) :
    Continuous (platformAbelHilbertSeries r coefficient lambda) := by
  have hevenMajorant : Summable (fun m : ℕ ↦
      (|2 / r| * C) *
        (((2 * (m + 1) : ℕ) : ℝ) * |lambda| ^ (2 * (m + 1)))) :=
    (summable_evenFrequency_mul_absLambda_pow hlambda).mul_left
      (|2 / r| * C)
  have hoddMajorant : Summable (fun m : ℕ ↦
      (|2 / r| * C) *
        (((2 * m + 1 : ℕ) : ℝ) * |lambda| ^ (2 * m + 1))) :=
    (summable_oddFrequency_mul_absLambda_pow hlambda).mul_left
      (|2 / r| * C)
  have heven : Continuous (fun theta : ℝ ↦
      ∑' m : ℕ, platformAbelEvenHilbertTerm
        r coefficient lambda m theta) := by
    apply continuous_tsum
    · exact continuous_platformAbelEvenHilbertTerm r coefficient lambda
    · exact hevenMajorant
    · intro m theta
      rw [Real.norm_eq_abs]
      exact abs_platformAbelEvenHilbertTerm_le hbound r lambda m theta
  have hodd : Continuous (fun theta : ℝ ↦
      ∑' m : ℕ, platformAbelOddHilbertTerm
        r coefficient lambda m theta) := by
    apply continuous_tsum
    · exact continuous_platformAbelOddHilbertTerm r coefficient lambda
    · exact hoddMajorant
    · intro m theta
      rw [Real.norm_eq_abs]
      exact abs_platformAbelOddHilbertTerm_le hbound r lambda m theta
  exact heven.add hodd
theorem evenSecondKindAngularMode_mul_sin
    (m : ℕ) (theta : ℝ) :
    evenSecondKindAngularMode m theta * Real.sin theta =
      Real.sin (((2 * m + 1 : ℕ) : ℝ) * theta) := by
  rw [evenSecondKindAngularMode_eq_chebyshevU,
    Polynomial.Chebyshev.U_real_cos]
  congr 1
  simp [evenSecondKindIndex]
theorem oddSecondKindAngularMode_mul_sin
    (m : ℕ) (theta : ℝ) :
    oddSecondKindAngularMode m theta * Real.sin theta =
      Real.sin (((2 * m : ℕ) : ℝ) * theta) := by
  rw [oddSecondKindAngularMode_eq_chebyshevU,
    Polynomial.Chebyshev.U_real_cos]
  congr 1
  simp [oddSecondKindIndex]
def platformAbelSineTerm
    (coefficient : ℕ → ℝ) (lambda : ℝ) (n : ℕ) (theta : ℝ) : ℝ :=
  lambda ^ (n + 1) * coefficient (n + 1) *
    Real.sin (((n + 1 : ℕ) : ℝ) * theta)
lemma summable_platformAbelSineTerm
    {coefficient : ℕ → ℝ} {lambda C theta : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    Summable (fun n : ℕ ↦ platformAbelSineTerm
      coefficient lambda n theta) := by
  have hgeom : Summable (fun n : ℕ ↦ |lambda| ^ (n + 1)) :=
    (summable_geometric_of_lt_one (abs_nonneg lambda) hlambda).comp_injective
      Nat.succ_injective
  have hmajor := hgeom.mul_left C
  apply Summable.of_norm_bounded hmajor
  intro n
  rw [Real.norm_eq_abs]
  unfold platformAbelSineTerm
  rw [abs_mul, abs_mul, abs_pow]
  have hsine := Real.abs_sin_le_one (((n + 1 : ℕ) : ℝ) * theta)
  have hcoefficient :
      |lambda| ^ (n + 1) * |coefficient (n + 1)| ≤
        |lambda| ^ (n + 1) * C :=
    mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg (abs_nonneg _) _)
  calc
    |lambda| ^ (n + 1) * |coefficient (n + 1)| *
          |Real.sin (((n + 1 : ℕ) : ℝ) * theta)| ≤
        (|lambda| ^ (n + 1) * C) * 1 :=
      mul_le_mul hcoefficient hsine (abs_nonneg _)
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) hbound.nonneg)
    _ = C * |lambda| ^ (n + 1) := by ring
theorem platformAbelHilbertSeries_mul_sin_eq_tsum_sine
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (r theta : ℝ) :
    platformAbelHilbertSeries r coefficient lambda theta * Real.sin theta =
      -(2 / r) *
        ∑' n : ℕ, platformAbelSineTerm coefficient lambda n theta := by
  let g : ℕ → ℝ := fun n ↦
    platformAbelSineTerm coefficient lambda n theta
  have hg : Summable g := by
    simpa only [g] using!
      summable_platformAbelSineTerm (theta := theta) hlambda hbound
  have hevenIndex : Function.Injective (fun m : ℕ ↦ 2 * m) := by
    intro m n h
    exact Nat.mul_left_cancel (by norm_num : 0 < 2) h
  have hoddIndex : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := by
    intro m n h
    have h' : 2 * m = 2 * n := Nat.add_right_cancel h
    exact Nat.mul_left_cancel (by norm_num : 0 < 2) h'
  have hsplit :
      (∑' m : ℕ, g (2 * m + 1)) + (∑' m : ℕ, g (2 * m)) =
        ∑' n : ℕ, g n := by
    rw [add_comm]
    exact tsum_even_add_odd (hg.comp_injective hevenIndex)
      (hg.comp_injective hoddIndex)
  have hevenTerm (m : ℕ) :
      platformAbelEvenHilbertTerm r coefficient lambda m theta *
          Real.sin theta =
        -(2 / r) * g (2 * m + 1) := by
    unfold platformAbelEvenHilbertTerm g platformAbelSineTerm
    calc
      lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1)) *
            (2 / r * -oddSecondKindAngularMode (m + 1) theta) *
            Real.sin theta =
          -(2 / r) *
            (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1)) *
              (oddSecondKindAngularMode (m + 1) theta * Real.sin theta)) := by
        ring
      _ = -(2 / r) *
          (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1)) *
            Real.sin (((2 * (m + 1) : ℕ) : ℝ) * theta)) := by
        rw [oddSecondKindAngularMode_mul_sin]
      _ = -(2 / r) *
          (lambda ^ (2 * m + 1 + 1) * coefficient (2 * m + 1 + 1) *
            Real.sin (((2 * m + 1 + 1 : ℕ) : ℝ) * theta)) := by
        have hfreq : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
        rw [hfreq]
  have hoddTerm (m : ℕ) :
      platformAbelOddHilbertTerm r coefficient lambda m theta *
          Real.sin theta =
        -(2 / r) * g (2 * m) := by
    unfold platformAbelOddHilbertTerm g platformAbelSineTerm
    calc
      lambda ^ (2 * m + 1) * coefficient (2 * m + 1) *
            (2 / r * -evenSecondKindAngularMode m theta) * Real.sin theta =
          -(2 / r) *
            (lambda ^ (2 * m + 1) * coefficient (2 * m + 1) *
              (evenSecondKindAngularMode m theta * Real.sin theta)) := by
        ring
      _ = -(2 / r) *
          (lambda ^ (2 * m + 1) * coefficient (2 * m + 1) *
            Real.sin (((2 * m + 1 : ℕ) : ℝ) * theta)) := by
        rw [evenSecondKindAngularMode_mul_sin]
  have heven :=
    (summable_platformAbelEvenHilbertTerm hlambda hbound r theta).hasSum
      |>.mul_right (Real.sin theta)
  have hodd :=
    (summable_platformAbelOddHilbertTerm hlambda hbound r theta).hasSum
      |>.mul_right (Real.sin theta)
  have hevenEq :
      (∑' m : ℕ, platformAbelEvenHilbertTerm
          r coefficient lambda m theta) * Real.sin theta =
        -(2 / r) * ∑' m : ℕ, g (2 * m + 1) := by
    rw [← heven.tsum_eq, ← tsum_mul_left]
    apply tsum_congr
    exact hevenTerm
  have hoddEq :
      (∑' m : ℕ, platformAbelOddHilbertTerm
          r coefficient lambda m theta) * Real.sin theta =
        -(2 / r) * ∑' m : ℕ, g (2 * m) := by
    rw [← hodd.tsum_eq, ← tsum_mul_left]
    apply tsum_congr
    exact hoddTerm
  unfold platformAbelHilbertSeries
  rw [add_mul, hevenEq, hoddEq, ← mul_add, hsplit]
lemma platformAbelFiniteHilbertTransform_eq_range_sums
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ)
    (theta : ℝ) :
    platformAbelFiniteHilbertTransform r coefficient lambda N theta =
      (∑ m ∈ Finset.range N,
        platformAbelEvenHilbertTerm r coefficient lambda m theta) +
      ∑ m ∈ Finset.range N,
        platformAbelOddHilbertTerm r coefficient lambda m theta := by
  have heven :
      (∑ m : Fin N,
        platformAbelEvenHilbertTerm r coefficient lambda m.1 theta) =
        ∑ m ∈ Finset.range N,
          platformAbelEvenHilbertTerm r coefficient lambda m theta :=
    Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ platformAbelEvenHilbertTerm
        r coefficient lambda m theta) N
  have hodd :
      (∑ m : Fin N,
        platformAbelOddHilbertTerm r coefficient lambda m.1 theta) =
        ∑ m ∈ Finset.range N,
          platformAbelOddHilbertTerm r coefficient lambda m theta :=
    Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ platformAbelOddHilbertTerm
        r coefficient lambda m theta) N
  change
    (∑ m : Fin N,
        platformAbelEvenHilbertTerm r coefficient lambda m.1 theta) +
      (∑ m : Fin N,
        platformAbelOddHilbertTerm r coefficient lambda m.1 theta) = _
  rw [heven, hodd]
theorem tendsto_platformAbelFiniteHilbertTransform
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (r theta : ℝ) :
    Tendsto
      (fun N ↦ platformAbelFiniteHilbertTransform
        r coefficient lambda N theta)
      atTop (nhds (platformAbelHilbertSeries
        r coefficient lambda theta)) := by
  have heven :=
    (summable_platformAbelEvenHilbertTerm hlambda hbound r theta).hasSum
      |>.tendsto_sum_nat
  have hodd :=
    (summable_platformAbelOddHilbertTerm hlambda hbound r theta).hasSum
      |>.tendsto_sum_nat
  have hsum := heven.add hodd
  simpa only [platformAbelFiniteHilbertTransform_eq_range_sums,
    platformAbelHilbertSeries] using! hsum
end
end Erdos1038
end
section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
private def platformAdjointIntervalCompact : TopologicalSpace.Compacts ℝ :=
  ⟨uIcc (0 : ℝ) Real.pi, isCompact_uIcc⟩
def endpointAdjointDensityContinuousMap
    (sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ)
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1) : C(ℝ, ℝ) where
  toFun := endpointAdjointAngularDensity
    sigmaMinus sigmaPlus rhoMinus rhoPlus
  continuous_toFun :=
    continuous_endpointAdjointAngularDensity hm0 hm1 hp0 hp1
def endpointAdjointAbelEvenIntegrandTerm
    (sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ)
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) : C(ℝ, ℝ) :=
  endpointAdjointDensityContinuousMap sigmaMinus sigmaPlus
      rhoMinus rhoPlus hm0 hm1 hp0 hp1 *
    platformAbelEvenHilbertContinuousTerm r coefficient lambda m
def endpointAdjointAbelOddIntegrandTerm
    (sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ)
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) : C(ℝ, ℝ) :=
  endpointAdjointDensityContinuousMap sigmaMinus sigmaPlus
      rhoMinus rhoPlus hm0 hm1 hp0 hp1 *
    platformAbelOddHilbertContinuousTerm r coefficient lambda m
def endpointAdjointAbelIntegrandTerm
    (sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ)
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) :
    ℕ ⊕ ℕ → C(ℝ, ℝ)
  | Sum.inl m => endpointAdjointAbelEvenIntegrandTerm
      sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
        r coefficient lambda m
  | Sum.inr m => endpointAdjointAbelOddIntegrandTerm
      sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
        r coefficient lambda m
private lemma endpointAdjointAbelEvenIntegrandTerm_norm_restrict_le
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) :
    ‖(endpointAdjointAbelEvenIntegrandTerm
        sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
          r coefficient lambda m).restrict platformAdjointIntervalCompact‖ ≤
      ‖(endpointAdjointDensityContinuousMap sigmaMinus sigmaPlus
          rhoMinus rhoPlus hm0 hm1 hp0 hp1).restrict
            platformAdjointIntervalCompact‖ *
        ‖(platformAbelEvenHilbertContinuousTerm
          r coefficient lambda m).restrict platformAdjointIntervalCompact‖ := by
  apply (ContinuousMap.norm_le _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro theta
  have hdensity :
      |endpointAdjointAngularDensity sigmaMinus sigmaPlus
          rhoMinus rhoPlus theta.1| ≤
        ‖(endpointAdjointDensityContinuousMap sigmaMinus sigmaPlus
          rhoMinus rhoPlus hm0 hm1 hp0 hp1).restrict
            platformAdjointIntervalCompact‖ := by
    simpa only [endpointAdjointDensityContinuousMap,
      ContinuousMap.restrict_apply, Real.norm_eq_abs] using!
      ((endpointAdjointDensityContinuousMap sigmaMinus sigmaPlus
        rhoMinus rhoPlus hm0 hm1 hp0 hp1).restrict
          platformAdjointIntervalCompact).norm_coe_le_norm theta
  have hterm :
      |platformAbelEvenHilbertTerm r coefficient lambda m theta.1| ≤
        ‖(platformAbelEvenHilbertContinuousTerm
          r coefficient lambda m).restrict platformAdjointIntervalCompact‖ := by
    simpa only [platformAbelEvenHilbertContinuousTerm,
      ContinuousMap.restrict_apply, Real.norm_eq_abs] using!
      ((platformAbelEvenHilbertContinuousTerm
        r coefficient lambda m).restrict
          platformAdjointIntervalCompact).norm_coe_le_norm theta
  change
    |endpointAdjointAngularDensity sigmaMinus sigmaPlus
        rhoMinus rhoPlus theta.1 *
      platformAbelEvenHilbertTerm r coefficient lambda m theta.1| ≤ _
  rw [abs_mul]
  exact mul_le_mul hdensity hterm (abs_nonneg _) (norm_nonneg _)
private lemma endpointAdjointAbelOddIntegrandTerm_norm_restrict_le
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) :
    ‖(endpointAdjointAbelOddIntegrandTerm
        sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
          r coefficient lambda m).restrict platformAdjointIntervalCompact‖ ≤
      ‖(endpointAdjointDensityContinuousMap sigmaMinus sigmaPlus
          rhoMinus rhoPlus hm0 hm1 hp0 hp1).restrict
            platformAdjointIntervalCompact‖ *
        ‖(platformAbelOddHilbertContinuousTerm
          r coefficient lambda m).restrict platformAdjointIntervalCompact‖ := by
  apply (ContinuousMap.norm_le _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro theta
  have hdensity :
      |endpointAdjointAngularDensity sigmaMinus sigmaPlus
          rhoMinus rhoPlus theta.1| ≤
        ‖(endpointAdjointDensityContinuousMap sigmaMinus sigmaPlus
          rhoMinus rhoPlus hm0 hm1 hp0 hp1).restrict
            platformAdjointIntervalCompact‖ := by
    simpa only [endpointAdjointDensityContinuousMap,
      ContinuousMap.restrict_apply, Real.norm_eq_abs] using!
      ((endpointAdjointDensityContinuousMap sigmaMinus sigmaPlus
        rhoMinus rhoPlus hm0 hm1 hp0 hp1).restrict
          platformAdjointIntervalCompact).norm_coe_le_norm theta
  have hterm :
      |platformAbelOddHilbertTerm r coefficient lambda m theta.1| ≤
        ‖(platformAbelOddHilbertContinuousTerm
          r coefficient lambda m).restrict platformAdjointIntervalCompact‖ := by
    simpa only [platformAbelOddHilbertContinuousTerm,
      ContinuousMap.restrict_apply, Real.norm_eq_abs] using!
      ((platformAbelOddHilbertContinuousTerm
        r coefficient lambda m).restrict
          platformAdjointIntervalCompact).norm_coe_le_norm theta
  change
    |endpointAdjointAngularDensity sigmaMinus sigmaPlus
        rhoMinus rhoPlus theta.1 *
      platformAbelOddHilbertTerm r coefficient lambda m theta.1| ≤ _
  rw [abs_mul]
  exact mul_le_mul hdensity hterm (abs_nonneg _) (norm_nonneg _)
theorem summable_endpointAdjointAbelEvenIntegrandTerm_restrict_norm
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) (r : ℝ) :
    Summable (fun m : ℕ ↦
      ‖(endpointAdjointAbelEvenIntegrandTerm
        sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
          r coefficient lambda m).restrict platformAdjointIntervalCompact‖) := by
  have hmajor :=
    (summable_platformAbelEvenHilbertContinuousTerm_restrict_norm
      hlambda hbound r platformAdjointIntervalCompact).mul_left
        ‖(endpointAdjointDensityContinuousMap sigmaMinus sigmaPlus
          rhoMinus rhoPlus hm0 hm1 hp0 hp1).restrict
            platformAdjointIntervalCompact‖
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact endpointAdjointAbelEvenIntegrandTerm_norm_restrict_le
    hm0 hm1 hp0 hp1 r coefficient lambda m
theorem summable_endpointAdjointAbelOddIntegrandTerm_restrict_norm
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) (r : ℝ) :
    Summable (fun m : ℕ ↦
      ‖(endpointAdjointAbelOddIntegrandTerm
        sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
          r coefficient lambda m).restrict platformAdjointIntervalCompact‖) := by
  have hmajor :=
    (summable_platformAbelOddHilbertContinuousTerm_restrict_norm
      hlambda hbound r platformAdjointIntervalCompact).mul_left
        ‖(endpointAdjointDensityContinuousMap sigmaMinus sigmaPlus
          rhoMinus rhoPlus hm0 hm1 hp0 hp1).restrict
            platformAdjointIntervalCompact‖
  apply Summable.of_norm_bounded hmajor
  intro m
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact endpointAdjointAbelOddIntegrandTerm_norm_restrict_le
    hm0 hm1 hp0 hp1 r coefficient lambda m
theorem summable_endpointAdjointAbelIntegrandTerm_restrict_norm
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) (r : ℝ) :
    Summable (fun i : ℕ ⊕ ℕ ↦
      ‖(endpointAdjointAbelIntegrandTerm
        sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
          r coefficient lambda i).restrict platformAdjointIntervalCompact‖) := by
  apply Summable.sum _
  · exact summable_endpointAdjointAbelEvenIntegrandTerm_restrict_norm
      hm0 hm1 hp0 hp1 hlambda hbound r
  · exact summable_endpointAdjointAbelOddIntegrandTerm_restrict_norm
      hm0 hm1 hp0 hp1 hlambda hbound r
set_option maxHeartbeats 1000000 in
theorem tsum_endpointAdjointAbelIntegrandTerm_apply
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (r theta : ℝ) :
    (∑' i : ℕ ⊕ ℕ,
      endpointAdjointAbelIntegrandTerm
        sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
          r coefficient lambda i theta) =
      endpointAdjointAngularDensity sigmaMinus sigmaPlus
          rhoMinus rhoPlus theta *
        platformAbelHilbertSeries r coefficient lambda theta := by
  let d : ℝ := endpointAdjointAngularDensity sigmaMinus sigmaPlus
    rhoMinus rhoPlus theta
  let e : ℕ → ℝ := fun m ↦
    platformAbelEvenHilbertTerm r coefficient lambda m theta
  let o : ℕ → ℝ := fun m ↦
    platformAbelOddHilbertTerm r coefficient lambda m theta
  have he : Summable e := by
    simpa only [e] using!
      summable_platformAbelEvenHilbertTerm hlambda hbound r theta
  have ho : Summable o := by
    simpa only [o] using!
      summable_platformAbelOddHilbertTerm hlambda hbound r theta
  have hcombined (i : ℕ ⊕ ℕ) :
      endpointAdjointAbelIntegrandTerm
        sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
          r coefficient lambda i theta =
        Sum.elim (fun m ↦ d * e m) (fun m ↦ d * o m) i := by
    cases i <;> rfl
  have hsplit :
      (∑' i : ℕ ⊕ ℕ,
        Sum.elim (fun m ↦ d * e m) (fun m ↦ d * o m) i) =
        d * (∑' m : ℕ, e m) + d * ∑' m : ℕ, o m := by
    have hsum : HasSum
        (fun i : ℕ ⊕ ℕ ↦
          Sum.elim (fun m ↦ d * e m) (fun m ↦ d * o m) i)
        (d * (∑' m : ℕ, e m) + d * ∑' m : ℕ, o m) := by
      exact (he.hasSum.mul_left d).sum (ho.hasSum.mul_left d)
    exact hsum.tsum_eq
  calc
    (∑' i : ℕ ⊕ ℕ,
        endpointAdjointAbelIntegrandTerm
          sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
            r coefficient lambda i theta) =
        ∑' i : ℕ ⊕ ℕ,
          Sum.elim (fun m ↦ d * e m) (fun m ↦ d * o m) i := by
      apply tsum_congr
      exact hcombined
    _ = d * (∑' m : ℕ, e m) + d * ∑' m : ℕ, o m := hsplit
    _ = d * ((∑' m : ℕ, e m) + ∑' m : ℕ, o m) := by
      rw [mul_add]
    _ = endpointAdjointAngularDensity sigmaMinus sigmaPlus
          rhoMinus rhoPlus theta *
        platformAbelHilbertSeries r coefficient lambda theta := by
      simp only [d, e, o, platformAbelHilbertSeries]
theorem integral_endpointAdjointDensity_mul_platformAbelHilbertSeries_eq_tsum
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) (r : ℝ) :
    (∫ theta in 0..Real.pi,
      endpointAdjointAngularDensity sigmaMinus sigmaPlus
          rhoMinus rhoPlus theta *
        platformAbelHilbertSeries r coefficient lambda theta) =
      ∑' i : ℕ ⊕ ℕ,
        ∫ theta in 0..Real.pi,
          endpointAdjointAbelIntegrandTerm
            sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
              r coefficient lambda i theta := by
  have hnorm := summable_endpointAdjointAbelIntegrandTerm_restrict_norm
    (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hm0 hm1 hp0 hp1 hlambda hbound r
  have hnorm' : Summable (fun i : ℕ ⊕ ℕ ↦
      ‖(endpointAdjointAbelIntegrandTerm
        sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
          r coefficient lambda i).restrict
        (⟨uIcc (0 : ℝ) Real.pi, isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖) := by
    simpa only [platformAdjointIntervalCompact] using! hnorm
  have hswap :=
    intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
      (a := (0 : ℝ)) (b := Real.pi)
      (f := endpointAdjointAbelIntegrandTerm
        sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
          r coefficient lambda) hnorm'
  calc
    (∫ theta in 0..Real.pi,
        endpointAdjointAngularDensity sigmaMinus sigmaPlus
            rhoMinus rhoPlus theta *
          platformAbelHilbertSeries r coefficient lambda theta) =
        ∫ theta in 0..Real.pi,
          ∑' i : ℕ ⊕ ℕ,
            endpointAdjointAbelIntegrandTerm
              sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
                r coefficient lambda i theta := by
      apply intervalIntegral.integral_congr
      intro theta _htheta
      exact (tsum_endpointAdjointAbelIntegrandTerm_apply
        (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
          hm0 hm1 hp0 hp1 hlambda hbound r theta).symm
    _ = _ := hswap.symm
theorem one_div_pi_mul_integral_endpointAdjointAbelEvenIntegrandTerm
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAbelEvenIntegrandTerm
            sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
              r coefficient lambda m theta) =
      (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) *
        endpointAdjointEvenCosCoefficient
          r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by
  let c : ℝ := lambda ^ (2 * (m + 1)) *
    coefficient (2 * (m + 1))
  have hpoint :
      (fun theta : ℝ ↦
        endpointAdjointAbelEvenIntegrandTerm
          sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
            r coefficient lambda m theta) =
      fun theta ↦ (c * (2 / r)) *
        (endpointAdjointAngularDensity sigmaMinus sigmaPlus
            rhoMinus rhoPlus theta *
          (-oddSecondKindAngularMode (m + 1) theta)) := by
    funext theta
    change endpointAdjointAngularDensity sigmaMinus sigmaPlus
        rhoMinus rhoPlus theta *
          platformAbelEvenHilbertTerm
            r coefficient lambda m theta = _
    unfold platformAbelEvenHilbertTerm c
    ring
  rw [hpoint, intervalIntegral.integral_const_mul]
  have hpair := finiteHilbert_evenMode_adjointPairing
    (r := r) (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hm0 hm1 hp0 hp1 m
  calc
    (1 / Real.pi) *
        ((c * (2 / r)) *
          (∫ theta in 0..Real.pi,
            endpointAdjointAngularDensity sigmaMinus sigmaPlus
                rhoMinus rhoPlus theta *
              (-oddSecondKindAngularMode (m + 1) theta))) =
      c * ((2 / r) * (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity sigmaMinus sigmaPlus
              rhoMinus rhoPlus theta *
            (-oddSecondKindAngularMode (m + 1) theta))) := by ring
    _ = c * endpointAdjointEvenCosCoefficient
        r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by rw [hpair]
    _ = _ := by rfl
theorem one_div_pi_mul_integral_endpointAdjointAbelOddIntegrandTerm
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    (coefficient : ℕ → ℝ) (lambda : ℝ) (m : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAbelOddIntegrandTerm
            sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
              r coefficient lambda m theta) =
      (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) *
        endpointAdjointOddCosCoefficient
          r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by
  let c : ℝ := lambda ^ (2 * m + 1) * coefficient (2 * m + 1)
  have hpoint :
      (fun theta : ℝ ↦
        endpointAdjointAbelOddIntegrandTerm
          sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
            r coefficient lambda m theta) =
      fun theta ↦ (c * (2 / r)) *
        (endpointAdjointAngularDensity sigmaMinus sigmaPlus
            rhoMinus rhoPlus theta *
          (-evenSecondKindAngularMode m theta)) := by
    funext theta
    change endpointAdjointAngularDensity sigmaMinus sigmaPlus
        rhoMinus rhoPlus theta *
          platformAbelOddHilbertTerm
            r coefficient lambda m theta = _
    unfold platformAbelOddHilbertTerm c
    ring
  rw [hpoint, intervalIntegral.integral_const_mul]
  have hpair := finiteHilbert_oddMode_adjointPairing
    (r := r) (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hm0 hm1 hp0 hp1 m
  calc
    (1 / Real.pi) *
        ((c * (2 / r)) *
          (∫ theta in 0..Real.pi,
            endpointAdjointAngularDensity sigmaMinus sigmaPlus
                rhoMinus rhoPlus theta *
              (-evenSecondKindAngularMode m theta))) =
      c * ((2 / r) * (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity sigmaMinus sigmaPlus
              rhoMinus rhoPlus theta *
            (-evenSecondKindAngularMode m theta))) := by ring
    _ = c * endpointAdjointOddCosCoefficient
        r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by rw [hpair]
    _ = _ := by rfl
def platformAbelAdjointPairingSeries
    (r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ)
    (coefficient : ℕ → ℝ) (lambda : ℝ) : ℝ :=
  (∑' m : ℕ,
    (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) *
      endpointAdjointEvenCosCoefficient
        r sigmaMinus sigmaPlus rhoMinus rhoPlus m) +
  ∑' m : ℕ,
    (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) *
      endpointAdjointOddCosCoefficient
        r sigmaMinus sigmaPlus rhoMinus rhoPlus m
private theorem summable_one_div_pi_mul_integral_evenIntegrand
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    Summable (fun m : ℕ ↦
      (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAbelEvenIntegrandTerm
            sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
              r coefficient lambda m theta)) := by
  have hnorm :=
    summable_endpointAdjointAbelEvenIntegrandTerm_restrict_norm
      (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
        hm0 hm1 hp0 hp1 hlambda hbound r
  have hnorm' : Summable (fun m : ℕ ↦
      ‖(endpointAdjointAbelEvenIntegrandTerm
        sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
          r coefficient lambda m).restrict
        (⟨uIcc (0 : ℝ) Real.pi, isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖) := by
    simpa only [platformAdjointIntervalCompact] using! hnorm
  exact (intervalIntegral.hasSum_intervalIntegral_of_summable_norm
    hnorm').summable.mul_left (1 / Real.pi)
private theorem summable_one_div_pi_mul_integral_oddIntegrand
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    Summable (fun m : ℕ ↦
      (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAbelOddIntegrandTerm
            sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
              r coefficient lambda m theta)) := by
  have hnorm :=
    summable_endpointAdjointAbelOddIntegrandTerm_restrict_norm
      (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
        hm0 hm1 hp0 hp1 hlambda hbound r
  have hnorm' : Summable (fun m : ℕ ↦
      ‖(endpointAdjointAbelOddIntegrandTerm
        sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
          r coefficient lambda m).restrict
        (⟨uIcc (0 : ℝ) Real.pi, isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖) := by
    simpa only [platformAdjointIntervalCompact] using! hnorm
  exact (intervalIntegral.hasSum_intervalIntegral_of_summable_norm
    hnorm').summable.mul_left (1 / Real.pi)
set_option maxHeartbeats 1000000 in
theorem one_div_pi_mul_integral_endpointAdjointDensity_mul_abelHilbertSeries
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity sigmaMinus sigmaPlus
              rhoMinus rhoPlus theta *
            platformAbelHilbertSeries r coefficient lambda theta) =
      platformAbelAdjointPairingSeries r sigmaMinus sigmaPlus
        rhoMinus rhoPlus coefficient lambda := by
  have hintegral :=
    integral_endpointAdjointDensity_mul_platformAbelHilbertSeries_eq_tsum
      (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
        hm0 hm1 hp0 hp1 hlambda hbound r
  have heven := summable_one_div_pi_mul_integral_evenIntegrand
    (r := r) (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hm0 hm1 hp0 hp1 hlambda hbound
  have hodd := summable_one_div_pi_mul_integral_oddIntegrand
    (r := r) (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hm0 hm1 hp0 hp1 hlambda hbound
  let evenIntegral : ℕ → ℝ := fun m ↦
    (1 / Real.pi) *
      (∫ theta in 0..Real.pi,
        endpointAdjointAbelEvenIntegrandTerm
          sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
            r coefficient lambda m theta)
  let oddIntegral : ℕ → ℝ := fun m ↦
    (1 / Real.pi) *
      (∫ theta in 0..Real.pi,
        endpointAdjointAbelOddIntegrandTerm
          sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
            r coefficient lambda m theta)
  have heven' : Summable evenIntegral := by
    simpa only [evenIntegral] using! heven
  have hodd' : Summable oddIntegral := by
    simpa only [oddIntegral] using! hodd
  have hsplit :
      (∑' i : ℕ ⊕ ℕ,
        Sum.elim evenIntegral oddIntegral i) =
        (∑' m : ℕ, evenIntegral m) + ∑' m : ℕ, oddIntegral m := by
    have hsum : HasSum (fun i : ℕ ⊕ ℕ ↦
        Sum.elim evenIntegral oddIntegral i)
        ((∑' m : ℕ, evenIntegral m) + ∑' m : ℕ, oddIntegral m) :=
      heven'.hasSum.sum hodd'.hasSum
    exact hsum.tsum_eq
  rw [hintegral]
  calc
    (1 / Real.pi) *
        (∑' i : ℕ ⊕ ℕ,
          ∫ theta in 0..Real.pi,
            endpointAdjointAbelIntegrandTerm
              sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
                r coefficient lambda i theta) =
      ∑' i : ℕ ⊕ ℕ,
        (1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            endpointAdjointAbelIntegrandTerm
              sigmaMinus sigmaPlus rhoMinus rhoPlus hm0 hm1 hp0 hp1
                r coefficient lambda i theta) := by
      rw [tsum_mul_left]
    _ = ∑' i : ℕ ⊕ ℕ, Sum.elim evenIntegral oddIntegral i := by
      apply tsum_congr
      intro i
      cases i <;> rfl
    _ = (∑' m : ℕ, evenIntegral m) +
        ∑' m : ℕ, oddIntegral m := hsplit
    _ = platformAbelAdjointPairingSeries r sigmaMinus sigmaPlus
        rhoMinus rhoPlus coefficient lambda := by
      unfold platformAbelAdjointPairingSeries
      congr 1
      · apply tsum_congr
        intro m
        exact one_div_pi_mul_integral_endpointAdjointAbelEvenIntegrandTerm
          hm0 hm1 hp0 hp1 coefficient lambda m
      · apply tsum_congr
        intro m
        exact one_div_pi_mul_integral_endpointAdjointAbelOddIntegrandTerm
          hm0 hm1 hp0 hp1 coefficient lambda m
theorem one_div_pi_mul_integral_platformAdjointDensity_mul_abelHilbertSeries
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              coefficient lambda theta) =
      platformAbelAdjointPairingSeries (platformRadius a)
        sigmaMinus sigmaPlus (platformRho a xMinus)
          (platformRho a xPlus) coefficient lambda := by
  have hrhoMinus := platformRho_mem_Ioo hxMinus ha2
  have hrhoPlus := platformRho_mem_Ioo hxPlus ha2
  have hIntegral :
      (∫ theta in 0..Real.pi,
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformAbelHilbertSeries (platformRadius a)
            coefficient lambda theta) =
        ∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity sigmaMinus sigmaPlus
              (platformRho a xMinus) (platformRho a xPlus) theta *
            platformAbelHilbertSeries (platformRadius a)
              coefficient lambda theta := by
    apply intervalIntegral.integral_congr
    intro theta htheta
    rw [uIcc_of_le Real.pi_pos.le] at htheta
    change platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformAbelHilbertSeries (platformRadius a)
            coefficient lambda theta =
      endpointAdjointAngularDensity sigmaMinus sigmaPlus
          (platformRho a xMinus) (platformRho a xPlus) theta *
        platformAbelHilbertSeries (platformRadius a)
          coefficient lambda theta
    rw [endpointAdjointAngularDensity_platformRho_eq
      hxMinus hxPlus ha2 htheta]
  rw [hIntegral]
  exact one_div_pi_mul_integral_endpointAdjointDensity_mul_abelHilbertSeries
    hrhoMinus.1.le hrhoMinus.2 hrhoPlus.1.le hrhoPlus.2 hlambda hbound
theorem summable_platformAbelEvenAdjointPairingTerm
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    Summable (fun m : ℕ ↦
      (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) *
        endpointAdjointEvenCosCoefficient
          r sigmaMinus sigmaPlus rhoMinus rhoPlus m) := by
  exact (summable_one_div_pi_mul_integral_evenIntegrand
    (r := r) (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hm0 hm1 hp0 hp1 hlambda hbound).congr fun m ↦
        one_div_pi_mul_integral_endpointAdjointAbelEvenIntegrandTerm
          hm0 hm1 hp0 hp1 coefficient lambda m
theorem summable_platformAbelOddAdjointPairingTerm
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    Summable (fun m : ℕ ↦
      (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) *
        endpointAdjointOddCosCoefficient
          r sigmaMinus sigmaPlus rhoMinus rhoPlus m) := by
  exact (summable_one_div_pi_mul_integral_oddIntegrand
    (r := r) (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hm0 hm1 hp0 hp1 hlambda hbound).congr fun m ↦
        one_div_pi_mul_integral_endpointAdjointAbelOddIntegrandTerm
          hm0 hm1 hp0 hp1 coefficient lambda m
theorem one_div_pi_mul_integral_endpointAdjointDensity_finiteAbelTransform_eq_range_sums
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity sigmaMinus sigmaPlus
              rhoMinus rhoPlus theta *
            platformAbelFiniteHilbertTransform
              r coefficient lambda N theta) =
      (∑ m ∈ Finset.range N,
        (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) *
          endpointAdjointEvenCosCoefficient
            r sigmaMinus sigmaPlus rhoMinus rhoPlus m) +
      ∑ m ∈ Finset.range N,
        (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) *
          endpointAdjointOddCosCoefficient
            r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by
  have hfinite :=
    one_div_pi_mul_integral_endpointAdjointDensity_finiteTransform
      (r := r) (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
        hm0 hm1 hp0 hp1
        (fun m : Fin N ↦ m.1) (fun m : Fin N ↦ m.1)
        (platformAbelEvenCoefficient coefficient lambda)
        (platformAbelOddCoefficient coefficient lambda)
  have heven :
      (∑ m : Fin N,
        platformAbelEvenCoefficient coefficient lambda m *
          endpointAdjointEvenCosCoefficient
            r sigmaMinus sigmaPlus rhoMinus rhoPlus m.1) =
      ∑ m ∈ Finset.range N,
        (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) *
          endpointAdjointEvenCosCoefficient
            r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by
    simpa only [platformAbelEvenCoefficient] using!
      Fin.sum_univ_eq_sum_range
        (fun m : ℕ ↦
          (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) *
            endpointAdjointEvenCosCoefficient
              r sigmaMinus sigmaPlus rhoMinus rhoPlus m) N
  have hodd :
      (∑ m : Fin N,
        platformAbelOddCoefficient coefficient lambda m *
          endpointAdjointOddCosCoefficient
            r sigmaMinus sigmaPlus rhoMinus rhoPlus m.1) =
      ∑ m ∈ Finset.range N,
        (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) *
          endpointAdjointOddCosCoefficient
            r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by
    simpa only [platformAbelOddCoefficient] using!
      Fin.sum_univ_eq_sum_range
        (fun m : ℕ ↦
          (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) *
            endpointAdjointOddCosCoefficient
              r sigmaMinus sigmaPlus rhoMinus rhoPlus m) N
  unfold platformAbelFiniteHilbertTransform
  rw [hfinite, heven, hodd]
theorem tendsto_one_div_pi_mul_integral_endpointAdjointDensity_finiteAbelTransform
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    Tendsto
      (fun N ↦ (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity sigmaMinus sigmaPlus
              rhoMinus rhoPlus theta *
            platformAbelFiniteHilbertTransform
              r coefficient lambda N theta))
      atTop
      (nhds (platformAbelAdjointPairingSeries r sigmaMinus sigmaPlus
        rhoMinus rhoPlus coefficient lambda)) := by
  have heven :=
    (summable_platformAbelEvenAdjointPairingTerm
      (r := r) (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
        hm0 hm1 hp0 hp1 hlambda hbound).hasSum.tendsto_sum_nat
  have hodd :=
    (summable_platformAbelOddAdjointPairingTerm
      (r := r) (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
        hm0 hm1 hp0 hp1 hlambda hbound).hasSum.tendsto_sum_nat
  have hsum := heven.add hodd
  unfold platformAbelAdjointPairingSeries
  apply hsum.congr'
  exact Eventually.of_forall fun N ↦
    (one_div_pi_mul_integral_endpointAdjointDensity_finiteAbelTransform_eq_range_sums
      hm0 hm1 hp0 hp1 coefficient lambda N).symm
end
end Erdos1038
end
section
open Filter MeasureTheory Set
open scoped BigOperators Topology Interval
namespace Erdos1038
noncomputable section
lemma platformAngularDistance_ge_all
    {a : ℝ} (ha2 : a ≤ 2) (theta : ℝ) :
    a ≤ platformAngularDistance a theta := by
  have hr : 0 ≤ platformRadius a := by
    unfold platformRadius
    linarith
  have hcos := Real.cos_le_one theta
  unfold platformAngularDistance platformCenter platformRadius
  nlinarith
lemma platformAngularDistance_sub_pos_all
    {a x : ℝ} (hx : x < a) (ha2 : a ≤ 2) (theta : ℝ) :
    0 < platformAngularDistance a theta - x :=
  sub_pos.mpr (hx.trans_le (platformAngularDistance_ge_all ha2 theta))
def platformAbelExteriorVariation
    (a xMinus xPlus sigmaMinus sigmaPlus f0 : ℝ)
    (coefficient : ℕ → ℝ) (lambda : ℝ) : ℝ :=
  -sigmaMinus * (1 / Real.pi) *
      (∫ theta in 0..Real.pi,
        platformAbelCosineSeries f0 coefficient lambda theta /
          (platformAngularDistance a theta - xMinus)) -
    sigmaPlus * (1 / Real.pi) *
      (∫ theta in 0..Real.pi,
        platformAbelCosineSeries f0 coefficient lambda theta /
          (platformAngularDistance a theta - xPlus))
private def abelExteriorIntervalCompact : TopologicalSpace.Compacts ℝ :=
  ⟨uIcc (0 : ℝ) Real.pi, isCompact_uIcc⟩
private lemma continuous_platformAbelFiniteCosinePolynomial
    (f0 : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ) :
    Continuous (platformAbelFiniteCosinePolynomial
      f0 coefficient lambda N) := by
  unfold platformAbelFiniteCosinePolynomial
    finiteEndpointCosinePolynomial platformAbelEvenCoefficient
    platformAbelOddCoefficient
  fun_prop
private lemma continuous_platformAbelFiniteCosinePolynomial_div_distance
    {a x : ℝ} (hx : x < a) (ha2 : a ≤ 2)
    (f0 : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ) :
    Continuous (fun theta : ℝ ↦
      platformAbelFiniteCosinePolynomial f0 coefficient lambda N theta /
        (platformAngularDistance a theta - x)) := by
  apply Continuous.div
  · exact continuous_platformAbelFiniteCosinePolynomial
      f0 coefficient lambda N
  · have hD : Continuous (fun theta : ℝ =>
        platformCenter a - platformRadius a * Real.cos theta - x) :=
      (continuous_const.sub (continuous_const.mul Real.continuous_cos)).sub
        continuous_const
    exact hD
  · intro theta
    exact (platformAngularDistance_sub_pos_all hx ha2 theta).ne'
theorem tendsto_integral_platformAbelFiniteCosinePolynomial_div_distance
    {a x : ℝ} (hx : x < a) (ha2 : a ≤ 2)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (f0 : ℝ) :
    Tendsto
      (fun N ↦ ∫ theta in 0..Real.pi,
        platformAbelFiniteCosinePolynomial f0 coefficient lambda N theta /
          (platformAngularDistance a theta - x))
      atTop
      (nhds (∫ theta in 0..Real.pi,
        platformAbelCosineSeries f0 coefficient lambda theta /
          (platformAngularDistance a theta - x))) := by
  let evenNorm : ℕ → ℝ := fun m ↦
    ‖(platformAbelEvenCosineContinuousTerm
      coefficient lambda m).restrict abelExteriorIntervalCompact‖
  let oddNorm : ℕ → ℝ := fun m ↦
    ‖(platformAbelOddCosineContinuousTerm
      coefficient lambda m).restrict abelExteriorIntervalCompact‖
  have heven : Summable evenNorm := by
    simpa only [evenNorm] using!
      summable_platformAbelEvenCosineContinuousTerm_restrict_norm
        hlambda hbound abelExteriorIntervalCompact
  have hodd : Summable oddNorm := by
    simpa only [oddNorm] using!
      summable_platformAbelOddCosineContinuousTerm_restrict_norm
        hlambda hbound abelExteriorIntervalCompact
  let B : ℝ := |f0| + (∑' m : ℕ, evenNorm m) + ∑' m : ℕ, oddNorm m
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hax : 0 < a - x := sub_pos.mpr hx
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
    (F := fun N theta ↦
      platformAbelFiniteCosinePolynomial f0 coefficient lambda N theta /
        (platformAngularDistance a theta - x))
    (f := fun theta ↦
      platformAbelCosineSeries f0 coefficient lambda theta /
        (platformAngularDistance a theta - x))
    (fun _theta ↦ B / (a - x))
  · exact Eventually.of_forall fun N ↦
      (continuous_platformAbelFiniteCosinePolynomial_div_distance
        hx ha2 f0 coefficient lambda N).aestronglyMeasurable
  · exact Eventually.of_forall fun N ↦
      ae_of_all _ fun theta htheta ↦ by
        rw [uIoc_of_le Real.pi_pos.le] at htheta
        have hthetaIcc : theta ∈ Icc (0 : ℝ) Real.pi :=
          ⟨htheta.1.le, htheta.2⟩
        have hthetaCompact : theta ∈
            (abelExteriorIntervalCompact : Set ℝ) := by
          change theta ∈ uIcc (0 : ℝ) Real.pi
          rw [uIcc_of_le Real.pi_pos.le]
          exact hthetaIcc
        have hden : 0 < platformAngularDistance a theta - x :=
          platformAngularDistance_sub_pos_all hx ha2 theta
        have hdenLower : a - x ≤ platformAngularDistance a theta - x := by
          linarith [platformAngularDistance_ge_all ha2 theta]
        have heval (m : ℕ) :
            |platformAbelEvenCosineTerm
                coefficient lambda m theta| ≤ evenNorm m := by
          simpa only [evenNorm, abelExteriorIntervalCompact,
            platformAbelEvenCosineContinuousTerm,
            ContinuousMap.restrict_apply, Real.norm_eq_abs] using!
            ((platformAbelEvenCosineContinuousTerm
              coefficient lambda m).restrict
                abelExteriorIntervalCompact).norm_coe_le_norm
                  ⟨theta, hthetaCompact⟩
        have hoval (m : ℕ) :
            |platformAbelOddCosineTerm
                coefficient lambda m theta| ≤ oddNorm m := by
          simpa only [oddNorm, abelExteriorIntervalCompact,
            platformAbelOddCosineContinuousTerm,
            ContinuousMap.restrict_apply, Real.norm_eq_abs] using!
            ((platformAbelOddCosineContinuousTerm
              coefficient lambda m).restrict
                abelExteriorIntervalCompact).norm_coe_le_norm
                  ⟨theta, hthetaCompact⟩
        have hevenPartial :
            (∑ m ∈ Finset.range N,
              |platformAbelEvenCosineTerm
                coefficient lambda m theta|) ≤
              ∑' m : ℕ, evenNorm m := by
          calc
            (∑ m ∈ Finset.range N,
                |platformAbelEvenCosineTerm
                  coefficient lambda m theta|) ≤
                ∑ m ∈ Finset.range N, evenNorm m := by
              gcongr with m hm
              exact heval m
            _ ≤ ∑' m : ℕ, evenNorm m :=
              heven.sum_le_tsum (Finset.range N)
                (fun _m _hm ↦ norm_nonneg _)
        have hoddPartial :
            (∑ m ∈ Finset.range N,
              |platformAbelOddCosineTerm
                coefficient lambda m theta|) ≤
              ∑' m : ℕ, oddNorm m := by
          calc
            (∑ m ∈ Finset.range N,
                |platformAbelOddCosineTerm
                  coefficient lambda m theta|) ≤
                ∑ m ∈ Finset.range N, oddNorm m := by
              gcongr with m hm
              exact hoval m
            _ ≤ ∑' m : ℕ, oddNorm m :=
              hodd.sum_le_tsum (Finset.range N)
                (fun _m _hm ↦ norm_nonneg _)
        have hpoly :
            |platformAbelFiniteCosinePolynomial
                f0 coefficient lambda N theta| ≤ B := by
          rw [platformAbelFiniteCosinePolynomial_eq_range_sums]
          calc
            |f0 +
                (∑ m ∈ Finset.range N,
                  platformAbelEvenCosineTerm
                    coefficient lambda m theta) +
                ∑ m ∈ Finset.range N,
                  platformAbelOddCosineTerm
                    coefficient lambda m theta| ≤
              (|f0| +
                |∑ m ∈ Finset.range N,
                  platformAbelEvenCosineTerm
                    coefficient lambda m theta|) +
                |∑ m ∈ Finset.range N,
                  platformAbelOddCosineTerm
                    coefficient lambda m theta| := by
              exact (abs_add_le _ _).trans
                (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ |f0| +
                (∑ m ∈ Finset.range N,
                  |platformAbelEvenCosineTerm
                    coefficient lambda m theta|) +
                ∑ m ∈ Finset.range N,
                  |platformAbelOddCosineTerm
                    coefficient lambda m theta| := by
              gcongr
              · exact Finset.abs_sum_le_sum_abs _ _
              · exact Finset.abs_sum_le_sum_abs _ _
            _ ≤ B := by
              dsimp [B]
              linarith
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
        exact div_le_div₀ hB hpoly hax hdenLower
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun theta _htheta ↦ by
      simpa only [div_eq_mul_inv] using!
        (tendsto_platformAbelFiniteCosinePolynomial
          hlambda hbound f0 theta).mul_const
            (platformAngularDistance a theta - x)⁻¹
theorem tendsto_platformAbelFiniteExteriorVariation
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (f0 : ℝ) :
    Tendsto
      (fun N ↦ platformAbelFiniteExteriorVariation
        a xMinus xPlus sigmaMinus sigmaPlus
          f0 coefficient lambda N)
      atTop
      (nhds (platformAbelExteriorVariation
        a xMinus xPlus sigmaMinus sigmaPlus
          f0 coefficient lambda)) := by
  have hminus :=
    tendsto_integral_platformAbelFiniteCosinePolynomial_div_distance
      hxMinus ha2.le hlambda hbound f0
  have hplus :=
    tendsto_integral_platformAbelFiniteCosinePolynomial_div_distance
      hxPlus ha2.le hlambda hbound f0
  have hscaledMinus := hminus.const_mul
    (-sigmaMinus * (1 / Real.pi))
  have hscaledPlus := hplus.const_mul
    (sigmaPlus * (1 / Real.pi))
  have hsub := hscaledMinus.sub hscaledPlus
  simpa only [platformAbelFiniteExteriorVariation,
    finitePlatformExteriorVariation,
    platformAbelExteriorVariation] using! hsub
end
end Erdos1038
end
section
open MeasureTheory Set
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
theorem platformReferenceExteriorPotentialLimit_eq_angularIntegral
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) :
    platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold x =
      Real.log |x| + (1 / k) * (1 / Real.pi) *
        (∫ theta in (0 : ℝ)..Real.pi,
          platformAngularDensity k a theta *
            Real.log (platformAngularDistance a theta - x)) := by
  unfold platformReferenceExteriorPotentialLimit
  rw [platformReferenceBlockObservableLimit_const_eq_angularIntegral]
  exact (continuousOn_id.sub continuousOn_const).log fun d hd ↦
    (sub_pos.mpr (hxa.trans_le hd.1)).ne'
theorem k_mul_platformReferenceExteriorPotentialLimit_eq_platformExteriorW
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) (hx0 : x ≠ 0) :
    k * platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold x =
      platformExteriorW k a x := by
  rw [platformReferenceExteriorPotentialLimit_eq_angularIntegral
    C k a hk ha ha2 hthreshold hxa,
    platformExteriorW_eq_angularPotential ha ha2 hxa hx0]
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  ring_nf
  field_simp [hk0]
  congr 1
  apply intervalIntegral.integral_congr
  intro theta _htheta
  ring_nf
theorem one_div_pi_mul_integral_one_div_platformDistance_sub
    {a x : ℝ} (hxa : x < a) (ha2 : a < 2) :
    (1 / Real.pi) *
        (∫ theta in (0 : ℝ)..Real.pi,
          1 / (platformAngularDistance a theta - x)) =
      1 / platformCrossingScale a x := by
  have hK : 0 < platformCrossingScale a x :=
    platformCrossingScale_pos hxa ha2
  have hrho := platformRho_mem_Ioo hxa ha2
  have hIntegral :
      (∫ theta in (0 : ℝ)..Real.pi,
          1 / (platformAngularDistance a theta - x)) =
        (1 / platformCrossingScale a x) *
          (∫ theta in (0 : ℝ)..Real.pi,
            platformPoissonKernel (platformRho a x) theta) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro theta htheta
    rw [uIcc_of_le Real.pi_pos.le] at htheta
    have hden : 0 < platformAngularDistance a theta - x :=
      sub_pos.mpr (hxa.trans_le
        (platformAngularDistance_mem_Icc ha2.le htheta).1)
    have hpoisson := platformCrossingScale_div_distance_eq_poisson
      hxa ha2 htheta
    change 1 / (platformAngularDistance a theta - x) =
      (1 / platformCrossingScale a x) *
        platformPoissonKernel (platformRho a x) theta
    rw [← hpoisson]
    field_simp [hK.ne', hden.ne']
  rw [hIntegral, integral_platformPoissonKernel hrho.1.le hrho.2]
  field_simp [Real.pi_ne_zero, hK.ne']
theorem one_div_pi_mul_integral_platformAngularDensity_div_distance_sub
    {k a x : ℝ} (ha : 0 < a) (hxa : x < a) (ha2 : a < 2)
    (hx0 : x ≠ 0) :
    (1 / Real.pi) *
        (∫ theta in (0 : ℝ)..Real.pi,
          platformAngularDensity k a theta /
            (platformAngularDistance a theta - x)) =
      (k + 1) / platformCrossingScale a x -
        k * Real.sqrt (2 * a) / x *
          (1 / platformCrossingScale a x - 1 / Real.sqrt (2 * a)) := by
  let D : ℝ → ℝ := platformAngularDistance a
  let K : ℝ := platformCrossingScale a x
  let S : ℝ := Real.sqrt (2 * a)
  have hK : 0 < K := platformCrossingScale_pos hxa ha2
  have hS : 0 < S := Real.sqrt_pos.2 (mul_pos (by norm_num) ha)
  have hDpos : ∀ theta ∈ Set.uIcc (0 : ℝ) Real.pi, 0 < D theta := by
    intro theta htheta
    rw [uIcc_of_le Real.pi_pos.le] at htheta
    exact platformAngularDistance_pos ha ha2.le htheta
  have hDxpos : ∀ theta ∈ Set.uIcc (0 : ℝ) Real.pi,
      0 < D theta - x := by
    intro theta htheta
    rw [uIcc_of_le Real.pi_pos.le] at htheta
    exact sub_pos.mpr (hxa.trans_le
      (platformAngularDistance_mem_Icc ha2.le htheta).1)
  have hID : IntervalIntegrable (fun theta ↦ 1 / D theta)
      volume 0 Real.pi := by
    simpa only [D] using!
      intervalIntegrable_one_div_platformAngularDistance ha ha2.le
  have hIDx : IntervalIntegrable (fun theta ↦ 1 / (D theta - x))
      volume 0 Real.pi := by
    have hDcontinuous : Continuous D := by
      dsimp only [D]
      unfold platformAngularDistance
      fun_prop
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div
      (hDcontinuous.continuousOn.sub continuousOn_const)
      (fun theta htheta ↦ (hDxpos theta htheta).ne')
  have hfun :
      (fun theta ↦ platformAngularDensity k a theta /
          (platformAngularDistance a theta - x)) =
        fun theta ↦
          (k + 1) * (1 / (D theta - x)) -
            (k * S / x) * (1 / (D theta - x) - 1 / D theta) := by
    funext theta
    have hD0 : D theta ≠ 0 := by
      have hge := platformAngularDistance_ge_all ha2.le theta
      exact (ha.trans_le hge).ne'
    have hDx0 : D theta - x ≠ 0 := by
      have hge := platformAngularDistance_ge_all ha2.le theta
      exact (sub_pos.mpr (hxa.trans_le hge)).ne'
    dsimp only [D] at hD0 hDx0
    dsimp only [D, S]
    unfold platformAngularDensity platformDensityCoefficient
    field_simp [hx0, hD0, hDx0]
    ring
  rw [hfun, intervalIntegral.integral_sub
      (hIDx.const_mul (k + 1))
      ((hIDx.sub hID).const_mul (k * S / x)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hIDx hID]
  have hIx := one_div_pi_mul_integral_one_div_platformDistance_sub hxa ha2
  have hI0 := integral_one_div_platformAngularDistance ha ha2.le
  have hIxRaw :
      (∫ theta in (0 : ℝ)..Real.pi,
        1 / (platformAngularDistance a theta - x)) =
          Real.pi / platformCrossingScale a x := by
    calc
      (∫ theta in (0 : ℝ)..Real.pi,
          1 / (platformAngularDistance a theta - x)) =
          Real.pi * ((1 / Real.pi) *
            (∫ theta in (0 : ℝ)..Real.pi,
              1 / (platformAngularDistance a theta - x))) := by
            field_simp [Real.pi_ne_zero]
      _ = Real.pi * (1 / platformCrossingScale a x) := by rw [hIx]
      _ = Real.pi / platformCrossingScale a x := by ring
  dsimp only [K, S] at hK hS ⊢
  rw [hIxRaw, hI0]
  field_simp [Real.pi_ne_zero, hK.ne', hS.ne', hx0]
theorem platformExteriorWx_eq_simple
    {k a x : ℝ} (ha : 0 < a) (hxa : x < a) (ha2 : a < 2)
    (hx0 : x ≠ 0) :
    platformExteriorWx k a x =
      (k * Real.sqrt (2 * a) / x - (k + 1)) /
        platformCrossingScale a x := by
  let S : ℝ := Real.sqrt (2 * a)
  let K : ℝ := platformCrossingScale a x
  let Z : ℝ := platformCenter a - x + K
  let R : ℝ := ((Real.sqrt 2 - Real.sqrt a) /
    (Real.sqrt 2 + Real.sqrt a)) * platformRho a x
  have hS : 0 < S := Real.sqrt_pos.2 (mul_pos (by norm_num) ha)
  have hK : 0 < K := platformCrossingScale_pos hxa ha2
  have hCenter : a < platformCenter a := by
    unfold platformCenter
    linarith
  have hZ : 0 < Z := by
    dsimp only [Z]
    exact add_pos (sub_pos.mpr (hxa.trans hCenter)) hK
  have hSa : a < S := by
    have hSsq : S ^ 2 = 2 * a := by
      dsimp only [S]
      exact Real.sq_sqrt (mul_nonneg (by norm_num) ha.le)
    nlinarith [sq_nonneg (S + a)]
  have hN : 0 < S + K - x := by linarith
  have hcorr : 1 - R = (S + K - x) / Z := by
    dsimp only [R, S, K, Z]
    exact platformExteriorCorrection_eq ha ha2 hxa
  have hR : R = 1 - (S + K - x) / Z := by linarith
  have hSsq : S ^ 2 = 2 * a := by
    dsimp only [S]
    exact Real.sq_sqrt (mul_nonneg (by norm_num) ha.le)
  have hKsq : K ^ 2 = (a - x) * (2 - x) := by
    dsimp only [K]
    exact platformCrossingScale_sq hxa ha2
  have hratio : 2 * R / (1 - R) = (S - K - x) / x := by
    rw [hR]
    field_simp [hx0, hZ.ne', hN.ne']
    dsimp only [Z]
    unfold platformCenter
    nlinarith [hSsq, hKsq]
  rw [platformExteriorWx_eq]
  have hnum :
      2 * k * ((Real.sqrt 2 - Real.sqrt a) /
          (Real.sqrt 2 + Real.sqrt a)) * platformRho a x = 2 * k * R := by
    dsimp only [R]
    ring
  have hdenR :
      1 - ((Real.sqrt 2 - Real.sqrt a) /
          (Real.sqrt 2 + Real.sqrt a)) * platformRho a x = 1 - R := rfl
  rw [hnum, hdenR]
  change k / x - 1 / K + (2 * k * R) / (K * (1 - R)) =
    (k * S / x - (k + 1)) / K
  have hOneR : 1 - R ≠ 0 := by
    rw [hcorr]
    exact div_ne_zero hN.ne' hZ.ne'
  rw [show (2 * k * R) / (K * (1 - R)) =
      k * ((S - K - x) / x) / K by
        rw [← hratio]
        field_simp [hK.ne', hOneR]]
  field_simp [hx0, hK.ne']
  ring
theorem k_mul_platformReferenceExteriorPotentialXDerivativeLimit_eq_platformExteriorWx
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) (hx0 : x ≠ 0) :
    k * platformReferenceExteriorPotentialXDerivativeLimit C k a
        hk ha ha2 hthreshold x =
      platformExteriorWx k a x := by
  unfold platformReferenceExteriorPotentialXDerivativeLimit
  rw [platformReferenceBlockObservableLimit_const_eq_angularIntegral]
  · have hresolvent :=
      one_div_pi_mul_integral_platformAngularDensity_div_distance_sub
        (k := k) ha hxa ha2 hx0
    let I : ℝ :=
      ∫ theta in (0 : ℝ)..Real.pi,
        platformAngularDensity k a theta *
          (1 / (platformAngularDistance a theta - x))
    have hresolvent' :
        (1 / Real.pi) * I =
          (k + 1) / platformCrossingScale a x -
            k * Real.sqrt (2 * a) / x *
              (1 / platformCrossingScale a x - 1 / Real.sqrt (2 * a)) := by
      dsimp only [I]
      rw [show (fun theta : ℝ ↦
          platformAngularDensity k a theta *
            (1 / (platformAngularDistance a theta - x))) =
        (fun theta ↦ platformAngularDensity k a theta /
          (platformAngularDistance a theta - x)) by
            funext theta
            ring]
      exact hresolvent
    change k * (1 / x - (1 / k) * (1 / Real.pi) * I) =
      platformExteriorWx k a x
    rw [show (1 / k) * (1 / Real.pi) * I =
        (1 / k) * ((1 / Real.pi) * I) by ring,
      hresolvent',
      platformExteriorWx_eq_simple ha hxa ha2 hx0]
    have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
    have hK : platformCrossingScale a x ≠ 0 :=
      (platformCrossingScale_pos hxa ha2).ne'
    have hS : Real.sqrt (2 * a) ≠ 0 :=
      (Real.sqrt_pos.2 (mul_pos (by norm_num) ha)).ne'
    field_simp [hk0, hx0, hK, hS]
    ring
  · exact continuousOn_const.div
      (continuousOn_id.sub continuousOn_const) fun d hd ↦
        (sub_pos.mpr (hxa.trans_le hd.1)).ne'
end
end Erdos1038
end
section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1038
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
def platformResidualMaterialField
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (theta : ℝ) : ℝ :=
  ∑ i,
    (Ioc
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)).indicator
      (fun phi ↦
        platformAngularDensity k a phi *
          (C.location i - platformAngularDistance a phi)) theta
omit [LinearOrder ι] in
private lemma continuous_platformResidualMaterialTerm
    (C : ResidualConfiguration ι) (k a : ℝ) (ha : 0 < a) (ha2 : a < 2)
    (i : ι) :
    Continuous (fun theta ↦
      platformAngularDensity k a theta *
        (C.location i - platformAngularDistance a theta)) := by
  have hd : Continuous (platformAngularDistance a) := by
    unfold platformAngularDistance
    fun_prop
  have hdpos (theta : ℝ) : 0 < platformAngularDistance a theta := by
    have hr : 0 ≤ platformRadius a := by
      unfold platformRadius
      linarith
    have hcos := Real.cos_le_one theta
    have hmul : platformRadius a * Real.cos theta ≤ platformRadius a :=
      by simpa only [mul_one] using! mul_le_mul_of_nonneg_left hcos hr
    have hge : a ≤ platformAngularDistance a theta := by
      unfold platformAngularDistance
      linarith [platformCenter_sub_radius a]
    exact ha.trans_le hge
  have hA : Continuous (platformAngularDensity k a) := by
    unfold platformAngularDensity platformDensityCoefficient
    exact continuous_const.sub
      (continuous_const.div hd (fun theta ↦ (hdpos theta).ne'))
  exact hA.mul (continuous_const.sub hd)
theorem measurable_platformResidualMaterialField
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Measurable
      (platformResidualMaterialField C k a hk ha ha2 hthreshold) := by
  classical
  unfold platformResidualMaterialField
  apply Finset.measurable_sum
  intro i _hi
  exact (continuous_platformResidualMaterialTerm C k a ha ha2 i).measurable.indicator
    measurableSet_Ioc
theorem intervalIntegrable_platformResidualMaterialField
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    IntervalIntegrable
      (platformResidualMaterialField C k a hk ha ha2 hthreshold)
      volume 0 Real.pi := by
  classical
  unfold platformResidualMaterialField
  have hterm (i : ι) : IntervalIntegrable
      ((Ioc
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i)).indicator
        (fun theta ↦
          platformAngularDensity k a theta *
            (C.location i - platformAngularDistance a theta)))
      volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    have hbase : IntegrableOn
        (fun theta ↦
          platformAngularDensity k a theta *
            (C.location i - platformAngularDistance a theta))
        (Ioc (0 : ℝ) Real.pi) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
      exact (continuous_platformResidualMaterialTerm C k a ha ha2 i).intervalIntegrable
        0 Real.pi
    exact hbase.indicator measurableSet_Ioc
  have hsum := IntervalIntegrable.sum Finset.univ (fun i _hi ↦ hterm i)
  refine hsum.congr ?_
  intro theta _htheta
  simp only [Finset.sum_apply]
theorem platformResidualMaterialField_eq_on_block
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) {theta : ℝ}
    (htheta : theta ∈ Ioc
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    platformResidualMaterialField C k a hk ha ha2 hthreshold theta =
      platformAngularDensity k a theta *
        (C.location i - platformAngularDistance a theta) := by
  classical
  unfold platformResidualMaterialField
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem htheta _
  · intro j _hj hji
    rcases lt_or_gt_of_ne hji with hji | hij
    · have hordered := platformResidualBlocks_ordered C k a hk ha ha2
        hthreshold hji
      have hright_lt :
          platformResidualBlockRight C k a hk ha ha2 hthreshold j < theta :=
        hordered.trans_lt htheta.1
      rw [indicator_of_notMem]
      exact fun hmem ↦ (not_le_of_gt hright_lt) hmem.2
    · have hordered := platformResidualBlocks_ordered C k a hk ha ha2
        hthreshold hij
      have htheta_le : theta ≤
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j :=
        htheta.2.trans hordered
      rw [indicator_of_notMem]
      exact fun hmem ↦ (not_lt_of_ge htheta_le) hmem.1
  · simp
def platformResidualLastIndex (C : ResidualConfiguration ι) : ι :=
  Finset.max' Finset.univ (residual_index_univ_nonempty C)
lemma le_platformResidualLastIndex
    (C : ResidualConfiguration ι) (i : ι) :
    i ≤ platformResidualLastIndex C := by
  unfold platformResidualLastIndex
  exact Finset.le_max' Finset.univ i (Finset.mem_univ i)
theorem orderedResidualRightMass_lastIndex
    (C : ResidualConfiguration ι) :
    orderedResidualRightMass C (platformResidualLastIndex C) = 1 := by
  have hfilter :
      Finset.filter (fun j : ι ↦ j ≤ platformResidualLastIndex C)
          Finset.univ = Finset.univ := by
    ext j
    simp [le_platformResidualLastIndex C j]
  unfold orderedResidualRightMass
  rw [hfilter, C.sum_weight]
theorem platformResidualBlockRight_lastIndex
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformResidualBlockRight C k a hk ha ha2 hthreshold
        (platformResidualLastIndex C) = Real.pi := by
  unfold platformResidualBlockRight
  let u : Icc (0 : ℝ) 1 :=
    ⟨orderedResidualRightMass C (platformResidualLastIndex C),
      orderedResidualRightMass_mem_Icc C (platformResidualLastIndex C)⟩
  have hu : u = ⟨1, by constructor <;> norm_num⟩ := by
    apply Subtype.ext
    exact orderedResidualRightMass_lastIndex C
  change platformReferenceCut k a hk ha ha2 hthreshold u = Real.pi
  rw [hu]
  exact platformReferenceCut_one k a hk ha ha2 hthreshold
theorem platformResidualMaterialField_pi
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformResidualMaterialField C k a hk ha ha2 hthreshold Real.pi =
      platformAPi k a *
        (C.location (platformResidualLastIndex C) - 2) := by
  have hright := platformResidualBlockRight_lastIndex C k a hk ha ha2 hthreshold
  have hleftRight := platformResidualBlockLeft_lt_right C k a hk ha ha2
    hthreshold (platformResidualLastIndex C)
  have hpi : Real.pi ∈ Ioc
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold
        (platformResidualLastIndex C))
      (platformResidualBlockRight C k a hk ha ha2 hthreshold
        (platformResidualLastIndex C)) := by
    constructor
    · simpa only [hright] using! hleftRight
    · exact hright.ge
  rw [platformResidualMaterialField_eq_on_block C k a hk ha ha2
      hthreshold (platformResidualLastIndex C) hpi,
    platformAngularDistance_pi]
  rfl
theorem platformResidualMaterialField_pi_nonpos
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformResidualMaterialField C k a hk ha ha2 hthreshold Real.pi ≤ 0 := by
  rw [platformResidualMaterialField_pi C k a hk ha ha2 hthreshold]
  exact mul_nonpos_of_nonneg_of_nonpos
    (platformAPi_pos (le_trans (by norm_num) hk) ha ha2.le).le
    (sub_nonpos.mpr (C.location_mem (platformResidualLastIndex C)).2)
theorem continuousWithinAt_platformResidualMaterialField_pi
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    ContinuousWithinAt
      (platformResidualMaterialField C k a hk ha ha2 hthreshold)
      (Icc (0 : ℝ) Real.pi) Real.pi := by
  let i := platformResidualLastIndex C
  let G : ℝ → ℝ := fun theta ↦
    platformAngularDensity k a theta *
      (C.location i - platformAngularDistance a theta)
  have hG : Continuous G := by
    dsimp only [G, i]
    exact continuous_platformResidualMaterialTerm C k a ha ha2
      (platformResidualLastIndex C)
  have hright := platformResidualBlockRight_lastIndex
    C k a hk ha ha2 hthreshold
  have hleftPi :
      platformResidualBlockLeft C k a hk ha ha2 hthreshold i < Real.pi := by
    have hleftRight := platformResidualBlockLeft_lt_right C k a hk ha ha2
      hthreshold i
    simpa only [i, hright] using! hleftRight
  have hnear : Ioi
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) ∈
      nhdsWithin Real.pi (Icc (0 : ℝ) Real.pi) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hleftPi)
  have hevent :
      platformResidualMaterialField C k a hk ha ha2 hthreshold =ᶠ[
        nhdsWithin Real.pi (Icc (0 : ℝ) Real.pi)] G := by
    filter_upwards [hnear, self_mem_nhdsWithin] with theta hthetaNear hthetaFull
    apply platformResidualMaterialField_eq_on_block
      C k a hk ha ha2 hthreshold i
    constructor
    · exact hthetaNear
    · simpa only [i, hright] using! hthetaFull.2
  exact hG.continuousWithinAt.congr_of_eventuallyEq_of_mem hevent
    ⟨Real.pi_pos.le, le_rfl⟩
end
end Erdos1038
end
section
open MeasureTheory Set
namespace Erdos1038
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
def platformResidualMaterialCosineCoefficient
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) : ℝ :=
  (1 / Real.pi) *
    ∫ theta in 0..Real.pi,
      platformResidualMaterialField C k a hk ha ha2 hthreshold theta *
        Real.cos ((n : ℝ) * theta)
def platformResidualMaterialMean
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) : ℝ :=
  (1 / Real.pi) *
    ∫ theta in 0..Real.pi,
      platformResidualMaterialField C k a hk ha ha2 hthreshold theta
def platformResidualMaterialCoefficientBound
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) : ℝ :=
  (1 / Real.pi) *
    ∫ theta in 0..Real.pi,
      |platformResidualMaterialField C k a hk ha ha2 hthreshold theta|
theorem platformResidualMaterialCosineCoefficient_zero
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformResidualMaterialCosineCoefficient C k a hk ha ha2 hthreshold 0 =
      platformResidualMaterialMean C k a hk ha ha2 hthreshold := by
  unfold platformResidualMaterialCosineCoefficient
    platformResidualMaterialMean
  simp
theorem platformResidualMaterialCoefficientBound_nonneg
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    0 ≤ platformResidualMaterialCoefficientBound
      C k a hk ha ha2 hthreshold := by
  unfold platformResidualMaterialCoefficientBound
  exact mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le)
    (intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le
      (fun theta ↦ abs_nonneg _))
theorem platformResidualMaterialCosineCoefficient_bounded
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    RealSequenceBoundedBy
      (platformResidualMaterialCosineCoefficient
        C k a hk ha ha2 hthreshold)
      (platformResidualMaterialCoefficientBound
        C k a hk ha ha2 hthreshold) := by
  let F := platformResidualMaterialField C k a hk ha ha2 hthreshold
  have hF : IntervalIntegrable F volume 0 Real.pi :=
    intervalIntegrable_platformResidualMaterialField
      C k a hk ha ha2 hthreshold
  intro n
  have hcos : Continuous (fun theta : ℝ ↦ Real.cos ((n : ℝ) * theta)) := by
    fun_prop
  have hprod : IntervalIntegrable
      (fun theta ↦ F theta * Real.cos ((n : ℝ) * theta))
      volume 0 Real.pi :=
    hF.mul_continuousOn hcos.continuousOn
  have hmono :
      (∫ theta in 0..Real.pi,
          |F theta * Real.cos ((n : ℝ) * theta)|) ≤
        ∫ theta in 0..Real.pi, |F theta| := by
    apply intervalIntegral.integral_mono_on Real.pi_pos.le hprod.abs hF.abs
    intro theta _htheta
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg (F theta))
      (Real.abs_cos_le_one ((n : ℝ) * theta))
  have habs :
      |∫ theta in 0..Real.pi,
          F theta * Real.cos ((n : ℝ) * theta)| ≤
        ∫ theta in 0..Real.pi, |F theta| :=
    (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans hmono
  unfold platformResidualMaterialCosineCoefficient
    platformResidualMaterialCoefficientBound
  rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  exact mul_le_mul_of_nonneg_left habs (one_div_nonneg.mpr Real.pi_pos.le)
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
private lemma complex_geometric_term_re (rho theta : ℝ) (n : ℕ) :
    ((((rho : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)) ^ n).re) =
      rho ^ n * Real.cos ((n : ℝ) * theta) := by
  have hexp : (Complex.exp ((theta : ℂ) * Complex.I)) ^ n =
      Complex.exp ((((n : ℝ) * theta : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow]
  have hrpowRe : (((rho : ℂ) ^ n).re) = rho ^ n := by
    norm_cast
  have hrpowIm : (((rho : ℂ) ^ n).im) = 0 := by
    have hrpow : ((rho : ℂ) ^ n) = ((rho ^ n : ℝ) : ℂ) := by
      norm_cast
    rw [hrpow]
    rfl
  rw [Complex.mul_re, hrpowRe, hrpowIm, zero_mul, sub_zero, hexp,
    Complex.exp_ofReal_mul_I_re]
private lemma complex_geometric_term_im (rho theta : ℝ) (n : ℕ) :
    ((((rho : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)) ^ n).im) =
      rho ^ n * Real.sin ((n : ℝ) * theta) := by
  have hexp : (Complex.exp ((theta : ℂ) * Complex.I)) ^ n =
      Complex.exp ((((n : ℝ) * theta : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow]
  have hrpowRe : (((rho : ℂ) ^ n).re) = rho ^ n := by
    norm_cast
  have hrpowIm : (((rho : ℂ) ^ n).im) = 0 := by
    have hrpow : ((rho : ℂ) ^ n) = ((rho ^ n : ℝ) : ℂ) := by
      norm_cast
    rw [hrpow]
    rfl
  rw [Complex.mul_im, hrpowRe, hrpowIm, zero_mul, add_zero, hexp,
    Complex.exp_ofReal_mul_I_im]
theorem tsum_rho_pow_mul_cos
    {rho : ℝ} (hrho : |rho| < 1) (theta : ℝ) :
    (∑' n : ℕ, rho ^ n * Real.cos ((n : ℝ) * theta)) =
      (1 - rho * Real.cos theta) /
        (1 - 2 * rho * Real.cos theta + rho ^ 2) := by
  let z : ℂ := (rho : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)
  have hnormExp : ‖Complex.exp ((theta : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.exp_mul_I]
    exact Complex.norm_cos_add_sin_mul_I theta
  have hnorm : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, hnormExp, mul_one]
    exact hrho
  have hsum := Complex.hasSum_re (hasSum_geometric_of_norm_lt_one hnorm)
  have hterm : (fun n : ℕ ↦ (z ^ n).re) =
      fun n : ℕ ↦ rho ^ n * Real.cos ((n : ℝ) * theta) := by
    funext n
    exact complex_geometric_term_re rho theta n
  rw [hterm] at hsum
  have hre : z.re = rho * Real.cos theta := by
    dsimp only [z]
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have him : z.im = rho * Real.sin theta := by
    dsimp only [z]
    rw [Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      Complex.exp_ofReal_mul_I_im]
    ring
  have hnormSq : Complex.normSq (1 - z) =
      1 - 2 * rho * Real.cos theta + rho ^ 2 := by
    rw [Complex.normSq_apply]
    change (1 - z.re) * (1 - z.re) + (0 - z.im) * (0 - z.im) = _
    rw [hre, him]
    have htrig := Real.sin_sq_add_cos_sq theta
    nlinarith
  have hlimit : ((1 - z)⁻¹).re =
      (1 - rho * Real.cos theta) /
        (1 - 2 * rho * Real.cos theta + rho ^ 2) := by
    rw [Complex.inv_re, hnormSq]
    change (1 - z.re) / (1 - 2 * rho * Real.cos theta + rho ^ 2) = _
    rw [hre]
  rw [hlimit] at hsum
  exact hsum.tsum_eq
theorem tsum_rho_pow_mul_sin
    {rho : ℝ} (hrho : |rho| < 1) (theta : ℝ) :
    (∑' n : ℕ, rho ^ n * Real.sin ((n : ℝ) * theta)) =
      rho * Real.sin theta /
        (1 - 2 * rho * Real.cos theta + rho ^ 2) := by
  let z : ℂ := (rho : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)
  have hnormExp : ‖Complex.exp ((theta : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.exp_mul_I]
    exact Complex.norm_cos_add_sin_mul_I theta
  have hnorm : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, hnormExp, mul_one]
    exact hrho
  have hsum := Complex.hasSum_im (hasSum_geometric_of_norm_lt_one hnorm)
  have hterm : (fun n : ℕ ↦ (z ^ n).im) =
      fun n : ℕ ↦ rho ^ n * Real.sin ((n : ℝ) * theta) := by
    funext n
    exact complex_geometric_term_im rho theta n
  rw [hterm] at hsum
  have hre : z.re = rho * Real.cos theta := by
    dsimp only [z]
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have him : z.im = rho * Real.sin theta := by
    dsimp only [z]
    rw [Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      Complex.exp_ofReal_mul_I_im]
    ring
  have hnormSq : Complex.normSq (1 - z) =
      1 - 2 * rho * Real.cos theta + rho ^ 2 := by
    rw [Complex.normSq_apply]
    change (1 - z.re) * (1 - z.re) + (0 - z.im) * (0 - z.im) = _
    rw [hre, him]
    have htrig := Real.sin_sq_add_cos_sq theta
    nlinarith
  have hlimit : ((1 - z)⁻¹).im =
      rho * Real.sin theta /
        (1 - 2 * rho * Real.cos theta + rho ^ 2) := by
    rw [Complex.inv_im, hnormSq]
    change -(0 - z.im) / (1 - 2 * rho * Real.cos theta + rho ^ 2) = _
    rw [him]
    ring
  rw [hlimit] at hsum
  exact hsum.tsum_eq
def platformConjugatePoissonKernel (rho theta : ℝ) : ℝ :=
  2 * rho * Real.sin theta /
    (1 - 2 * rho * Real.cos theta + rho ^ 2)
theorem platformConjugatePoissonKernel_eq_two_tsum
    {rho : ℝ} (hrho : |rho| < 1) (theta : ℝ) :
    platformConjugatePoissonKernel rho theta =
      2 * ∑' n : ℕ,
        rho ^ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * theta) := by
  have hsum := tsum_rho_pow_mul_sin hrho theta
  have hsummable : Summable
      (fun n : ℕ ↦ rho ^ n * Real.sin ((n : ℝ) * theta)) := by
    apply Summable.of_norm_bounded
      (summable_geometric_of_lt_one (abs_nonneg rho) hrho)
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg rho) n)
      (Real.abs_sin_le_one ((n : ℝ) * theta))
  rw [hsummable.tsum_eq_zero_add] at hsum
  simp only [Nat.cast_zero, zero_mul, Real.sin_zero, pow_zero, mul_zero,
    zero_add] at hsum
  calc
    platformConjugatePoissonKernel rho theta =
        2 * (rho * Real.sin theta /
          (1 - 2 * rho * Real.cos theta + rho ^ 2)) := by
      unfold platformConjugatePoissonKernel
      ring
    _ = 2 * ∑' n : ℕ,
        rho ^ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * theta) := by
      rw [← hsum]
theorem tsum_rho_pow_mul_sin_mul_cos
    {rho : ℝ} (hrho : |rho| < 1) (theta phi : ℝ) :
    (∑' n : ℕ,
        rho ^ (n + 1) *
          Real.sin (((n + 1 : ℕ) : ℝ) * theta) *
          Real.cos (((n + 1 : ℕ) : ℝ) * phi)) =
      (platformConjugatePoissonKernel rho (theta + phi) +
        platformConjugatePoissonKernel rho (theta - phi)) / 4 := by
  let plusTerm : ℕ → ℝ := fun n ↦
    rho ^ (n + 1) *
      Real.sin (((n + 1 : ℕ) : ℝ) * (theta + phi))
  let minusTerm : ℕ → ℝ := fun n ↦
    rho ^ (n + 1) *
      Real.sin (((n + 1 : ℕ) : ℝ) * (theta - phi))
  have hgeom : Summable (fun n : ℕ ↦ |rho| ^ (n + 1)) :=
    (summable_geometric_of_lt_one (abs_nonneg rho) hrho).comp_injective
      Nat.succ_injective
  have hplus : Summable plusTerm := by
    apply Summable.of_norm_bounded hgeom
    intro n
    rw [Real.norm_eq_abs]
    dsimp only [plusTerm]
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg rho) _)
      (Real.abs_sin_le_one _)
  have hminus : Summable minusTerm := by
    apply Summable.of_norm_bounded hgeom
    intro n
    rw [Real.norm_eq_abs]
    dsimp only [minusTerm]
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg rho) _)
      (Real.abs_sin_le_one _)
  have hterm (n : ℕ) :
      rho ^ (n + 1) *
          Real.sin (((n + 1 : ℕ) : ℝ) * theta) *
          Real.cos (((n + 1 : ℕ) : ℝ) * phi) =
        (plusTerm n + minusTerm n) / 2 := by
    have hplusAngle :
        (((n + 1 : ℕ) : ℝ) * (theta + phi)) =
          ((n + 1 : ℕ) : ℝ) * theta +
            ((n + 1 : ℕ) : ℝ) * phi := by ring
    have hminusAngle :
        (((n + 1 : ℕ) : ℝ) * (theta - phi)) =
          ((n + 1 : ℕ) : ℝ) * theta -
            ((n + 1 : ℕ) : ℝ) * phi := by ring
    dsimp only [plusTerm, minusTerm]
    rw [hplusAngle, hminusAngle, Real.sin_add, Real.sin_sub]
    ring
  have hsum :
      (∑' n : ℕ,
          rho ^ (n + 1) *
            Real.sin (((n + 1 : ℕ) : ℝ) * theta) *
            Real.cos (((n + 1 : ℕ) : ℝ) * phi)) =
        ((∑' n : ℕ, plusTerm n) + ∑' n : ℕ, minusTerm n) / 2 := by
    calc
      (∑' n : ℕ,
          rho ^ (n + 1) *
            Real.sin (((n + 1 : ℕ) : ℝ) * theta) *
            Real.cos (((n + 1 : ℕ) : ℝ) * phi)) =
          ∑' n : ℕ, (plusTerm n + minusTerm n) / 2 := by
        apply tsum_congr
        exact hterm
      _ = ((∑' n : ℕ, plusTerm n) + ∑' n : ℕ, minusTerm n) / 2 := by
        rw [show (fun n : ℕ ↦ (plusTerm n + minusTerm n) / 2) =
            fun n ↦ (1 / 2) * (plusTerm n + minusTerm n) by
          funext n
          ring,
          (hplus.add hminus).tsum_mul_left (1 / 2),
          hplus.tsum_add hminus]
        ring
  rw [hsum,
    platformConjugatePoissonKernel_eq_two_tsum hrho (theta + phi),
    platformConjugatePoissonKernel_eq_two_tsum hrho (theta - phi)]
  dsimp only [plusTerm, minusTerm]
  ring
theorem platformPoissonKernel_eq_one_add_two_tsum
    {rho : ℝ} (hrho : |rho| < 1) (theta : ℝ) :
    platformPoissonKernel rho theta =
      1 + 2 * ∑' n : ℕ,
        rho ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * theta) := by
  have hsum := tsum_rho_pow_mul_cos hrho theta
  have hsummable : Summable
      (fun n : ℕ ↦ rho ^ n * Real.cos ((n : ℝ) * theta)) := by
    apply Summable.of_norm_bounded
      (summable_geometric_of_lt_one (abs_nonneg rho) hrho)
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg rho) n)
      (Real.abs_cos_le_one ((n : ℝ) * theta))
  rw [hsummable.tsum_eq_zero_add] at hsum
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, pow_zero, one_mul] at hsum
  have hmulAbs : |rho * Real.cos theta| ≤ |rho| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg rho)
      (Real.abs_cos_le_one theta)
  have hmul : rho * Real.cos theta ≤ |rho| :=
    (le_abs_self (rho * Real.cos theta)).trans hmulAbs
  have hden : 0 < 1 - 2 * rho * Real.cos theta + rho ^ 2 := by
    have hsquare : 0 < (1 - |rho|) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr hrho)
    have habssq : |rho| ^ 2 = rho ^ 2 := sq_abs rho
    nlinarith
  unfold platformPoissonKernel
  let S := ∑' n : ℕ,
    rho ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * theta)
  have hS : S =
      (1 - rho * Real.cos theta) /
          (1 - 2 * rho * Real.cos theta + rho ^ 2) - 1 := by
    dsimp only [S]
    linarith [hsum]
  change (1 - rho ^ 2) /
      (1 - 2 * rho * Real.cos theta + rho ^ 2) = 1 + 2 * S
  rw [hS]
  rw [show 1 + 2 *
      ((1 - rho * Real.cos theta) /
          (1 - 2 * rho * Real.cos theta + rho ^ 2) - 1) =
      2 * ((1 - rho * Real.cos theta) /
          (1 - 2 * rho * Real.cos theta + rho ^ 2)) - 1 by ring]
  apply (div_eq_iff hden.ne').2
  calc
    1 - rho ^ 2 =
        2 * (1 - rho * Real.cos theta) -
          (1 - 2 * rho * Real.cos theta + rho ^ 2) := by ring
    _ = (2 * ((1 - rho * Real.cos theta) /
          (1 - 2 * rho * Real.cos theta + rho ^ 2)) - 1) *
          (1 - 2 * rho * Real.cos theta + rho ^ 2) := by
      rw [sub_mul]
      rw [show 2 * ((1 - rho * Real.cos theta) /
            (1 - 2 * rho * Real.cos theta + rho ^ 2)) *
            (1 - 2 * rho * Real.cos theta + rho ^ 2) =
          2 * (((1 - rho * Real.cos theta) /
            (1 - 2 * rho * Real.cos theta + rho ^ 2)) *
              (1 - 2 * rho * Real.cos theta + rho ^ 2)) by ring,
        div_mul_cancel₀ _ hden.ne']
      ring
end
end Erdos1038
end
