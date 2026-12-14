import Mathlib
import Conjectures.Goldbach.Ogp00ElliottAll.Trace27

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

def DegreeGrowth (C : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, ∀ j, f j ≤ K * (j + 1) ^ C

namespace DegreeGrowth

theorem const (a : ℕ) : DegreeGrowth 0 (fun _ => a) :=
  ⟨a, fun _ => by simp⟩

theorem id : DegreeGrowth 1 (fun j => j) :=
  ⟨1, fun _ => by simp⟩

theorem add {C D : ℕ} {f g : ℕ → ℕ} (hf : DegreeGrowth C f) (hg : DegreeGrowth D g) :
    DegreeGrowth (C+D) (fun j => f j + g j) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨K + L, fun j => ?_⟩
  calc
    _ ≤ K * (j + 1) ^ C + L * (j + 1) ^ D := Nat.add_le_add (hK j) (hL j)
    _ ≤ K * (j + 1) ^ (C + D) + L * (j + 1) ^ (C + D) := by
      gcongr <;> omega
    _ = _ := by ring

theorem mul {C D : ℕ} {f g : ℕ → ℕ} (hf : DegreeGrowth C f) (hg : DegreeGrowth D g) :
    DegreeGrowth (C+D) (fun j => f j * g j) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨K * L, fun j => ?_⟩
  calc
    _ ≤ (K * (j + 1) ^ C) * (L * (j + 1) ^ D) := Nat.mul_le_mul (hK j) (hL j)
    _ = _ := by rw [pow_add]; ring

theorem pow {C : ℕ} {f : ℕ → ℕ} (hf : DegreeGrowth C f) (k : ℕ) :
    DegreeGrowth (C*k) (fun j => f j ^ k) := by
  obtain ⟨K, hK⟩ := hf
  refine ⟨K ^ k, fun j => ?_⟩
  calc
    _ ≤ (K * (j + 1) ^ C) ^ k := Nat.pow_le_pow_left (hK j) k
    _ = _ := by rw [mul_pow, pow_mul]

end DegreeGrowth

set_option maxHeartbeats 1000000 in
theorem bravermanDegree_polynomial : DegreeGrowth 8457 bravermanDegree := by
  have hid := DegreeGrowth.id
  have hbase :=
    ((DegreeGrowth.const 40).mul (hid.add (DegreeGrowth.const 1))).mul
      (hid.add (DegreeGrowth.const 3))
  have hnorm :=
    ((DegreeGrowth.const 2).mul hid |>.add (DegreeGrowth.const 3)).mul
      (((DegreeGrowth.const 2).mul hbase |>.add (DegreeGrowth.const 2)).pow 22)
  have herror :=
    (DegreeGrowth.const 20).mul (hid.add (DegreeGrowth.const 3))
  have hr :=
    ((((DegreeGrowth.const 2).mul hnorm).add herror).add hid).add
      (DegreeGrowth.const 10)
  have hden :=
    (DegreeGrowth.const 24).mul
      ((((DegreeGrowth.const 2).mul hr).add (DegreeGrowth.const 3)).pow 2)
  have hD :=
    (((DegreeGrowth.const 8).mul (hr.add (DegreeGrowth.const 1))).mul
      (hden.pow 89))
  have hf := (DegreeGrowth.const 2).mul ((hbase.pow 22).add hD)
  exact hf


theorem bravermanDegree_polynomial_positive :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ C ≤ 9000 ∧ ∀ j, bravermanDegree j ≤ K * (j + 1) ^ C := by
  obtain ⟨K, h⟩ := bravermanDegree_polynomial
  exact ⟨K+1, 8457, by omega, by decide, by decide, fun j => (h j).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ K))⟩

theorem bravermanDegree_logarithmic_budget :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ C ≤ 9000 ∧ ∀ m : ℕ, 1 ≤ m →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((m : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∃ j : ℕ, m ≤ 2 ^ j ∧ (1 / 2 : ℝ) ^ j ≤ ε ∧ bravermanDegree j ≤ t := by
  obtain ⟨K, C, hK, hC, hC9, hbound⟩ := bravermanDegree_polynomial_positive
  refine ⟨K * 6 ^ C, C, by positivity, hC, hC9, ?_⟩
  intro m hm ε hε hεhalf t ht
  obtain ⟨j, hmj, hjε, hjlog⟩ := dyadic_index_of_ratio m hm ε hε hεhalf
  refine ⟨j, hmj, hjε, ?_⟩
  have hj : (bravermanDegree j : ℝ) ≤ (K : ℝ) * ((j : ℝ) + 1) ^ C := by
    exact_mod_cast hbound j
  have hdeg : (bravermanDegree j : ℝ) ≤ (t : ℝ) := by
    calc
      _ ≤ _ := hj
      _ ≤ (K : ℝ) * (6 * Real.log ((m : ℝ) / ε)) ^ C := by gcongr
      _ = ((K * 6 ^ C : ℕ) : ℝ) * (Real.log ((m : ℝ) / ε)) ^ C := by
        push_cast
        rw [mul_pow]
        ring
      _ ≤ _ := ht
  exact_mod_cast hdeg

def CircuitBound : Prop :=
  ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ C ≤ 9000 ∧ ∀ (n : ℕ) (c : AC0Circuit n), c.depth ≤ 22 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
      (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
      ∀ g : BooleanCube n → ℝ, (∀ x, 0 ≤ g x) → cubeAverage g = 1 →
        TWiseUniformDensity g t →
        |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| ≤ ε

theorem circuitBound : CircuitBound := by
  obtain ⟨K, C, hK, hC, hC9, hbudget⟩ := bravermanDegree_logarithmic_budget
  refine ⟨K, C, hK, hC, hC9, ?_⟩
  intro n c hc ε hε hεhalf t ht g hg hmean hwise
  obtain ⟨j, hmj, hεj, htj⟩ := hbudget c.size c.size_pos ε hε hεhalf t ht
  exact (c.dyadic_comparison hc hmj htj g hg hmean hwise).trans hεj

theorem CircuitBound.fourier_comparison (hBraverman : CircuitBound) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ C ≤ 9000 ∧ ∀ (n : ℕ) (c : AC0Circuit n), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (f : BooleanCube n → ℝ) (a : ℝ),
          (∀ x, 0 ≤ f x) → cubeAverage f = 1 → 0 ≤ a → lowWalshMass f t ≤ a →
          |cubeAverage (fun x => f x * c.indicator x) - cubeAverage c.indicator| ≤
            3 * a / 2 + ε := by
  obtain ⟨K, C, hK, hC, hC9, hbound⟩ := hBraverman
  refine ⟨K, C, hK, hC, hC9, ?_⟩
  intro n c hdepth ε hε hεmax t ht f a hf hmean ha hmass
  let g := correctedCubeDensity f t a
  have hcorr := fourierCorrection f t a hf hmean ha hmass
  have hBrav := hbound n c hdepth ε hε hεmax t ht g hcorr.1 hcorr.2.1 hcorr.2.2.1
  have hTV := circuit_event_le_totalVariation c f g (hmean.trans hcorr.2.1.symm)
  have hTVbound : cubeAverage (fun x => |f x - g x|) / 2 ≤ 3 * a / 2 := by
    simpa only [abs_sub_comm] using hcorr.2.2.2
  calc
    |cubeAverage (fun x => f x * c.indicator x) - cubeAverage c.indicator| ≤
        |cubeAverage (fun x => f x * c.indicator x) -
          cubeAverage (fun x => g x * c.indicator x)| +
        |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| :=
      abs_sub_le _ _ _
    _ ≤ 3 * a / 2 + ε := add_le_add (hTV.trans hTVbound) hBrav

theorem CircuitBound.coefficient_comparison (hBraverman : CircuitBound) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ C ≤ 9000 ∧ ∀ (n : ℕ), 0 < n →
      ∀ (c : AC0Circuit n), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (f : BooleanCube n → ℝ) (δ a : ℝ),
          (∀ x, 0 ≤ f x) → cubeAverage f = 1 → 0 ≤ δ →
          (∀ S ∈ lowWalshSets n t, |walshCoefficient f S| ≤ δ) →
          δ * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t ≤ a →
          |cubeAverage (fun x => f x * c.indicator x) - cubeAverage c.indicator| ≤
            3 * a / 2 + ε := by
  obtain ⟨K, C, hK, hC, hC9, hbound⟩ := hBraverman.fourier_comparison
  refine ⟨K, C, hK, hC, hC9, ?_⟩
  intro n hn c hc ε hε hεmax t ht f δ a hf hmean hδ hcoeff ha
  have hmass := lowWalshMass_le_of_coefficients hn f t δ hδ hcoeff
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  exact hbound n c hc ε hε hεmax t ht f a hf hmean ha0 (hmass.trans ha)
