import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.ApproximationDomain
import Mathlib.NumberTheory.Height.NumberField

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.ExponentGrid
section

open Finset Module NumberField NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable {ρ : Type*}

section Grid

variable [Fintype ρ] {Sfin : Finset (FinitePlace K)}
  {L : AbsoluteValue K ℝ → ρ → Dual K (ρ → K)} {f g : AbsoluteValue K ℝ → ρ → ℝ} {Q : ℝ}

omit [Fintype ρ] in

theorem approxDomain_subset_of_le (hQ : 1 ≤ Q)
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxDomain Sfin L f Q ⊆ approxDomain Sfin L g Q := by
  rintro x ⟨h1, h2, h3⟩
  exact ⟨fun w i ↦ (h1 w i).trans (Real.rpow_le_rpow_of_exponent_le hQ (hinf w i)),
    fun v hv i ↦ (h2 v hv i).trans (Real.rpow_le_rpow_of_exponent_le hQ (hfin v hv i)),
    h3⟩

theorem approxWeight_le_of_le {ε : ℝ}
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i + ε)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxWeight Sfin f ≤ approxWeight Sfin g + ε * (finrank ℚ K * Fintype.card ρ) := by
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = finrank ℚ K := by
    rw [← Nat.cast_sum, ← NumberField.totalWeight_eq_sum_mult K,
      NumberField.totalWeight_eq_finrank]
  have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
      ≤ (w.mult : ℝ) * ∑ i, g w.1 i + (w.mult : ℝ) * (ε * Fintype.card ρ) := by
    intro w
    have hsum : ∑ i, f w.1 i ≤ ∑ i, g w.1 i + ε * Fintype.card ρ := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hinf w i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith [this]
    have hm : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
    nlinarith [hsum]
  have h2 : ∀ v ∈ Sfin, ∑ i, f v.1 i ≤ ∑ i, g v.1 i :=
    fun v hv ↦ Finset.sum_le_sum fun i _ ↦ hfin v hv i
  have hA : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
      ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, g w.1 i)
        + ε * (finrank ℚ K * Fintype.card ρ) := by
    have := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) ↦ h1 w)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmult] at this
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
        ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, g w.1 i)
          + finrank ℚ K * (ε * Fintype.card ρ) := this
      _ = _ := by ring
  have hB : ∑ v ∈ Sfin, ∑ i, f v.1 i ≤ ∑ v ∈ Sfin, ∑ i, g v.1 i :=
    Finset.sum_le_sum h2
  rw [approxWeight, approxWeight]
  linarith

end Grid

section GridExponent

variable {γ : ℝ} {cT e : AbsoluteValue K ℝ → ρ → ℝ}

open scoped Classical in

noncomputable def gridExponent (cT : AbsoluteValue K ℝ → ρ → ℝ) (γ : ℝ)
    (g : InfinitePlace K → ρ → ℤ) : AbsoluteValue K ℝ → ρ → ℝ :=
  fun v T ↦ cT v T + γ * ∑ w : InfinitePlace K, if w.1 = v then (g w T : ℝ) else 0

open scoped Classical in

theorem gridExponent_infinitePlace (cT : AbsoluteValue K ℝ → ρ → ℝ)
    (g : InfinitePlace K → ρ → ℤ) (w₀ : InfinitePlace K) (T : ρ) :
    gridExponent cT γ g w₀.1 T = cT w₀.1 T + γ * (g w₀ T : ℝ) := by
  have hsum : (∑ w : InfinitePlace K, if w.1 = w₀.1 then (g w T : ℝ) else 0) = (g w₀ T : ℝ) := by
    rw [Finset.sum_eq_single w₀ (fun w _ hw ↦ ?_) (fun h ↦ absurd (Finset.mem_univ w₀) h)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun hc ↦ absurd (Subtype.ext hc) hw
  rw [gridExponent, hsum]

open scoped Classical in

theorem gridExponent_of_forall_ne (cT : AbsoluteValue K ℝ → ρ → ℝ)
    (g : InfinitePlace K → ρ → ℤ) {v : AbsoluteValue K ℝ} (hv : ∀ w : InfinitePlace K, w.1 ≠ v)
    (T : ρ) : gridExponent cT γ g v T = cT v T := by
  have hsum : (∑ w : InfinitePlace K, if w.1 = v then (g w T : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp only [ite_eq_right_iff]
    exact fun hc ↦ absurd hc (hv w)
  rw [gridExponent, hsum, mul_zero, add_zero]

open scoped Classical in

noncomputable def roundExponent (cT e : AbsoluteValue K ℝ → ρ → ℝ) (γ : ℝ) :
    InfinitePlace K → ρ → ℤ :=
  fun w T ↦ ⌈(e w.1 T - cT w.1 T) / γ⌉

theorem le_gridExponent_roundExponent (hγ : 0 < γ) (w : InfinitePlace K) (T : ρ) :
    e w.1 T ≤ gridExponent cT γ (roundExponent cT e γ) w.1 T := by
  rw [gridExponent_infinitePlace, roundExponent]
  have h := Int.le_ceil ((e w.1 T - cT w.1 T) / γ)
  have := (div_le_iff₀ hγ).1 h
  linarith

theorem gridExponent_roundExponent_le (hγ : 0 < γ) (w : InfinitePlace K) (T : ρ) :
    gridExponent cT γ (roundExponent cT e γ) w.1 T ≤ e w.1 T + γ := by
  rw [gridExponent_infinitePlace, roundExponent]
  have h := Int.ceil_lt_add_one ((e w.1 T - cT w.1 T) / γ)
  have h2 : γ * ((⌈(e w.1 T - cT w.1 T) / γ⌉ : ℤ) : ℝ)
      ≤ γ * ((e w.1 T - cT w.1 T) / γ + 1) :=
    mul_le_mul_of_nonneg_left h.le hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at h2
  linarith

omit [NumberField K] in

theorem abs_roundExponent_le {G : ℝ} (hγ : 0 < γ)
    (h : ∀ (w : InfinitePlace K) (T : ρ), |e w.1 T - cT w.1 T| ≤ G)
    (w : InfinitePlace K) (T : ρ) : |roundExponent cT e γ w T| ≤ ⌈G / γ⌉ := by
  rw [roundExponent, abs_le]
  have habs := abs_le.1 (h w T)
  constructor
  · have h1 : (-G) / γ ≤ (e w.1 T - cT w.1 T) / γ := by
      gcongr
      exact habs.1
    have h2 : ⌈(-G) / γ⌉ ≤ ⌈(e w.1 T - cT w.1 T) / γ⌉ := Int.ceil_mono h1
    have h3 : -⌈G / γ⌉ ≤ ⌈(-G) / γ⌉ := by
      rw [neg_div, Int.ceil_neg, neg_le_neg_iff]
      exact Int.floor_le_ceil _
    omega
  · refine Int.ceil_mono ?_
    gcongr
    exact habs.2

theorem finite_setOf_abs_le (σ : Type*) [Finite σ] (m : ℤ) :
    {g : InfinitePlace K → σ → ℤ | ∀ w T, |g w T| ≤ m}.Finite := by
  refine Set.Finite.subset (Set.Finite.pi fun w ↦ Set.Finite.pi fun T ↦ Set.finite_Icc (-m) m) ?_
  intro g hg
  simp only [Set.mem_pi, Set.mem_univ, forall_const]
  exact fun w ↦ fun T ↦ Set.mem_Icc.2 (abs_le.1 (hg w T))

end GridExponent

end NumberField
