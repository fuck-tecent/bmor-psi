import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.ConjugatePlaces
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.LocalExtension
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.PlacesOver

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.PlaceConjugation
section

open NumberField

namespace Real

theorem iSup_pow_eq {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ⨆ i, f i ^ n = (⨆ i, f i) ^ n := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max f
  have h1 : ⨆ i, f i = f i₀ :=
    le_antisymm (Real.iSup_le hi₀ (hf i₀)) (Finite.le_ciSup_of_le i₀ le_rfl)
  have h2 : ⨆ i, f i ^ n = f i₀ ^ n :=
    le_antisymm (Real.iSup_le (fun i ↦ pow_le_pow_left₀ (hf i) (hi₀ i) n) (pow_nonneg (hf i₀) n))
      (Finite.le_ciSup_of_le i₀ le_rfl)
  rw [h1, h2]

end Real

namespace NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem InfinitePlace.exists_algEquiv_apply_eq [IsGalois K E] (v : InfinitePlace K)
    (w' : AbsoluteValue E ℝ) [w'.LiesOver v.1] (V : InfinitePlace E) (hV : V.LiesOver v) :
    ∃ σ : E ≃ₐ[K] E, ∀ z : E, V (σ z) = w' z := by
  have hmem : V.1 ∈ {w' : AbsoluteValue E ℝ | w'.LiesOver v.1} := hV
  rw [setOf_liesOver_eq_range_smul v.1 (Or.inl (isInfinitePlace v)) w'] at hmem
  obtain ⟨σ, hσ⟩ := hmem
  exact ⟨σ, fun z ↦ by rw [show V (σ z) = V.1 (σ z) from rfl, ← hσ]; simp⟩

theorem FinitePlace.exists_algEquiv_apply_eq [IsGalois K E] (v : FinitePlace K)
    (w' : AbsoluteValue E ℝ) [w'.LiesOver v.1] (V : FinitePlace E) (hV : V.LiesOver v) :
    ∃ σ : E ≃ₐ[K] E, ∀ z : E, V (σ z) = w' z ^ V.localDegree K := by
  have := hV
  have he : 0 < V.localDegree K := V.localDegree_pos
  have hna : IsNonarchimedean (V.1 : E → ℝ) := by
    rw [← V.mk_maximalIdeal]
    exact isNonarchimedean_mk _
  have hinv : (0 : ℝ) < ((V.localDegree K : ℝ))⁻¹ := by positivity
  set Vt := AbsoluteValue.nonarchRpow hna hinv with hVt
  have hpow : ∀ z : E, Vt z ^ V.localDegree K = V z := by
    intro z
    rw [hVt, AbsoluteValue.nonarchRpow_apply, ← Real.rpow_natCast (V.1 z ^ _) _,
      ← Real.rpow_mul (V.1.nonneg z), inv_mul_cancel₀ (by exact_mod_cast he.ne'),
      Real.rpow_one]
    rfl
  have hVtover : Vt.LiesOver v.1 := by
    refine ⟨AbsoluteValue.ext fun y ↦ ?_⟩
    change Vt (algebraMap K E y) = v y
    have hy : (0 : ℝ) ≤ v y := apply_nonneg _ _
    rw [hVt, AbsoluteValue.nonarchRpow_apply,
      show V.1 (algebraMap K E y) = v y ^ V.localDegree K from V.apply_algebraMap v y,
      ← Real.rpow_natCast (v y) (V.localDegree K), ← Real.rpow_mul hy,
      mul_inv_cancel₀ (by exact_mod_cast he.ne'), Real.rpow_one]
  have hmem : Vt ∈ {w' : AbsoluteValue E ℝ | w'.LiesOver v.1} := hVtover
  rw [setOf_liesOver_eq_range_smul v.1 (Or.inr (isFinitePlace v)) w'] at hmem
  obtain ⟨σ, hσ⟩ := hmem
  refine ⟨σ, fun z ↦ ?_⟩
  rw [← hpow (σ z), ← hσ]
  simp

end NumberField
