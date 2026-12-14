import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.PlacesOver
import Mathlib.NumberTheory.RamificationInertia.Galois

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.ConjugatePlaces
section

open IsDedekindDomain NumberField

namespace AbsoluteValue

section Action

variable {K F S : Type*} [CommSemiring K] [Semiring F] [Algebra K F] [Semiring S] [PartialOrder S]

instance instMulActionAlgEquiv : MulAction (F ≃ₐ[K] F) (AbsoluteValue F S) where
  smul σ w := w.comp (f := (σ.symm : F →+* F)) (EquivLike.injective σ.symm)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_apply (σ : F ≃ₐ[K] F) (w : AbsoluteValue F S) (x : F) :
    (σ • w) x = w (σ.symm x) := rfl

end Action

theorem liesOver_smul {K F : Type*} [Field K] [Field F] [Algebra K F] {v : AbsoluteValue K ℝ}
    (w : AbsoluteValue F ℝ) [w.LiesOver v] (σ : F ≃ₐ[K] F) : (σ • w).LiesOver v :=
  ⟨AbsoluteValue.ext fun u => by
    change w (σ.symm (algebraMap K F u)) = v u
    rw [AlgEquiv.commutes, apply_algebraMap_of_liesOver (v := v) w u]⟩

end AbsoluteValue

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

theorem exists_smul_eq_of_liesOver_infinitePlace [IsGalois K F] (v : InfinitePlace K)
    (w w' : AbsoluteValue F ℝ) [w.LiesOver v.1] [w'.LiesOver v.1] :
    ∃ σ : F ≃ₐ[K] F, σ • w = w' := by
  obtain ⟨w₁, hw₁⟩ := exists_infinitePlace_eq_of_liesOver v w
  obtain ⟨w₁', hw₁'⟩ := exists_infinitePlace_eq_of_liesOver v w'
  have h₁ : w₁.LiesOver v := ⟨by rw [hw₁]; exact AbsoluteValue.LiesOver.under_eq w v.1⟩
  have h₁' : w₁'.LiesOver v := ⟨by rw [hw₁']; exact AbsoluteValue.LiesOver.under_eq w' v.1⟩
  obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq
    ((InfinitePlace.LiesOver.comap_eq w₁ v).trans (InfinitePlace.LiesOver.comap_eq w₁' v).symm)
  refine ⟨σ, AbsoluteValue.ext fun x => ?_⟩
  have hx : w₁ (σ.symm x) = w₁' x := by rw [← hσ]; rfl
  rw [AbsoluteValue.smul_apply, ← hw₁, ← hw₁']
  exact hx

theorem exists_smul_eq_of_liesOver_finitePlace [IsGalois K F] (v : FinitePlace K)
    (w w' : AbsoluteValue F ℝ) [w.LiesOver v.1] [w'.LiesOver v.1] :
    ∃ σ : F ≃ₐ[K] F, σ • w = w' := by
  obtain ⟨P, hP, hPw⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver v w
  obtain ⟨Q, hQ, hQw⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver v w'
  obtain ⟨τ, hτ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K F (𝓞 F)
    (p := v.maximalIdeal.asIdeal) (P₁ := P.asIdeal) (P₂ := Q.asIdeal)
    ⟨P.isPrime, hP⟩ ⟨Q.isPrime, hQ⟩
  have hpos : ∀ R : HeightOneSpectrum (𝓞 F),
      (0 : ℝ) < (((R.asIdeal.ramificationIdx (𝓞 K) * R.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ))⁻¹ :=
    fun R => inv_pos.mpr (by
      exact_mod_cast Nat.mul_pos (R.asIdeal.ramificationIdx_pos (𝓞 K))
        (R.asIdeal.inertiaDeg_pos (𝓞 K)))
  have hlo : (τ.symm • w).LiesOver v.1 := AbsoluteValue.liesOver_smul w τ.symm
  obtain ⟨R, -, hRw⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver v (τ.symm • w)
  have hgal : ∀ y : 𝓞 F,
      τ.symm.symm ((y : F)) = ((galRestrict (𝓞 K) K F (𝓞 F) τ y : 𝓞 F) : F) := by
    intro y
    rw [AlgEquiv.symm_symm, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap]
    exact (algebraMap_galRestrict_apply (𝓞 K) τ y).symm
  have hRQ : R = Q := by
    refine HeightOneSpectrum.ext (SetLike.ext fun y => ?_)
    rw [AbsoluteValue.mem_iff_apply_lt_one_of_rpow_eq (hpos R) hRw y, ← hτ, Ideal.mem_comap,
      AbsoluteValue.mem_iff_apply_lt_one_of_rpow_eq (hpos P) hPw]
    rw [AbsoluteValue.smul_apply, hgal y]
  refine ⟨τ.symm, AbsoluteValue.ext fun x => ?_⟩
  rw [hQw x, ← hRQ, ← hRw x]

theorem exists_smul_eq_of_liesOver [IsGalois K F] (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w w' : AbsoluteValue F ℝ)
    [w.LiesOver v] [w'.LiesOver v] : ∃ σ : F ≃ₐ[K] F, σ • w = w' := by
  rcases hv with h | h
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
    exact exists_smul_eq_of_liesOver_infinitePlace v' w w'
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    exact exists_smul_eq_of_liesOver_finitePlace v' w w'

theorem setOf_liesOver_eq_range_smul [IsGalois K F] (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ) [w.LiesOver v] :
    {w' : AbsoluteValue F ℝ | w'.LiesOver v} = Set.range fun σ : F ≃ₐ[K] F => σ • w := by
  ext w'
  constructor
  · intro hw'
    have : w'.LiesOver v := hw'
    exact exists_smul_eq_of_liesOver v hv w w'
  · rintro ⟨σ, rfl⟩
    exact AbsoluteValue.liesOver_smul w σ

end NumberField

section Examples

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

example (w : AbsoluteValue K ℝ) (σ : K ≃ₐ[K] K) : σ • w = w :=
  AbsoluteValue.ext fun x => by simpa using congrArg w (σ.symm.commutes x)

example (w : AbsoluteValue F ℝ) (σ : F ≃ₐ[K] F) (hna : IsNonarchimedean (w : F → ℝ)) :
    IsNonarchimedean (((σ • w : AbsoluteValue F ℝ)) : F → ℝ) := fun x y => by
  rw [AbsoluteValue.smul_apply, AbsoluteValue.smul_apply, AbsoluteValue.smul_apply, map_add]
  exact hna (σ.symm x) (σ.symm y)

example (w : AbsoluteValue F ℝ) (σ τ : F ≃ₐ[K] F) (x : F) :
    ((σ * τ) • w) x = w (τ.symm (σ.symm x)) := rfl

example [IsGalois K F] (v : FinitePlace K) (w w' : AbsoluteValue F ℝ)
    [w.LiesOver v.1] [w'.LiesOver v.1] : ∃ σ : F ≃ₐ[K] F, σ • w = w' :=
  NumberField.exists_smul_eq_of_liesOver_finitePlace v w w'

end Examples
