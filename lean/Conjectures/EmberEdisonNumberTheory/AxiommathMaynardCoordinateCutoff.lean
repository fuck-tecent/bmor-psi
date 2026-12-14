import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardTransforms.PrimeGapsTheory.ArithmeticFunction.LYTransform.Basic
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardCoordinateSupportBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

open scoped BigOperators

open ArithmeticFunction in

private theorem ym_coord_lt_of_ne_zero {k : ℕ} {l : (Fin k → ℕ) →₀ ℝ}
    {R : ℝ} {W : ℕ} (hSS : l.HasPermissibleSupport ⌊R⌋₊ W)
    {m : Fin k} {r : Fin k → ℕ} (hr : (PrimeGaps.ym m) l r ≠ 0) :
    ∀ i, (r i : ℝ) ≤ R := by
  intro i
  rw [PrimeGaps.ym_apply', Finsupp.sum] at hr
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hr).2
  obtain ⟨hdvd, hsqd⟩ : r i ∣ d i ∧ Squarefree (d i) := by
    by_contra hcon
    exact hterm (if_neg fun h ↦ hcon (h.2 i))
  exact Conjectures.EmberEdisonNumberTheory.AxiommathMaynardCoordinateSupportBound k R W l hSS d i _ (Finsupp.mem_support_iff.mp hd) hdvd hsqd

private theorem ym_eq_zero_of_coord_ge {k : ℕ} {l : (Fin k → ℕ) →₀ ℝ}
    {R : ℝ} {W : ℕ} (hSS : l.HasPermissibleSupport ⌊R⌋₊ W)
    {m i : Fin k} {r : Fin k → ℕ}
    (hri : R < (r i : ℝ)) :
    (PrimeGaps.ym m) l r = 0 := by
  by_contra h
  exact absurd (ym_coord_lt_of_ne_zero hSS h i) (not_le.mpr hri)

private theorem lToY_coord_lt_of_ne_zero {k : ℕ} {l : (Fin k → ℕ) →₀ ℝ}
    {R : ℝ} {W : ℕ} (hSS : l.HasPermissibleSupport ⌊R⌋₊ W)
    {x : Fin k → ℕ} (hx : (PrimeGaps.lToY l) x ≠ 0) :
    ∀ i, (x i : ℝ) ≤ R := by
  intro i
  rw [PrimeGaps.lToY_apply', Finsupp.sum] at hx
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hx).2
  obtain ⟨hdvd, hsqd⟩ : x i ∣ d i ∧ Squarefree (d i) := by
    by_contra hcon
    exact hterm (if_neg fun h ↦ hcon (h i))
  exact Conjectures.EmberEdisonNumberTheory.AxiommathMaynardCoordinateSupportBound k R W l hSS d i _ (Finsupp.mem_support_iff.mp hd) hdvd hsqd

private theorem lToY_eq_zero_of_coord_ge {k : ℕ} {l : (Fin k → ℕ) →₀ ℝ}
    {R : ℝ} {W : ℕ} (hSS : l.HasPermissibleSupport ⌊R⌋₊ W)
    {i : Fin k} {x : Fin k → ℕ}
    (hxi : R < (x i : ℝ)) :
    (PrimeGaps.lToY l) x = 0 := by
  by_contra h
  exact absurd (lToY_coord_lt_of_ne_zero hSS h i) (not_le.mpr hxi)

theorem Conjectures.EmberEdisonNumberTheory.AxiommathMaynardCoordinateCutoff :
    (∀ (k : ℕ) (R : ℝ) (W : ℕ) (l : (Fin k → ℕ) →₀ ℝ),
    l.HasPermissibleSupport ⌊R⌋₊ W →
    ∀ (r : Fin k → ℕ) (i : Fin k), R < (r i : ℝ) →
      PrimeGaps.lToY l r = 0 ∧
      (∀ m : Fin k, PrimeGaps.ym m l r = 0) ∧
      (∀ m : Fin k, i ≠ m →
        (∑' a : ℕ, PrimeGaps.lToY l (Function.update r m a) / (a.totient : ℝ)) = 0)) := by
  intro k R W l hSS r i hi
  refine ⟨lToY_eq_zero_of_coord_ge hSS hi, fun _ => ym_eq_zero_of_coord_ge hSS hi, ?_⟩
  intro m him
  have hterm (a : ℕ) : PrimeGaps.lToY l (Function.update r m a) = 0 :=
    lToY_eq_zero_of_coord_ge (i := i) hSS (by rwa [Function.update_of_ne him])
  simp [hterm]
