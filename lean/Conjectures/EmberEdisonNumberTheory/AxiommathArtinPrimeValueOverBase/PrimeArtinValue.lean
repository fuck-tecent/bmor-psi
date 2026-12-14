import Conjectures.EmberEdisonNumberTheory.AxiommathLocalArtinEulerPolynomial.LocalEulerPolynomial

/-
SPDX-License-Identifier: Apache-2.0
Adapted from AxiomMath. Prime Artin values over the base field: independence of the chosen prime
above `p` and the norm bound.
https://github.com/AxiomMath/DedekindZetaZeroFree/tree/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
-/

namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField Pointwise

local instance (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] : CommGroup (L ≃ₐ[K] L) :=
  { (inferInstance : Group (L ≃ₐ[K] L)) with
    mul_comm := fun σ τ => mul_comm' σ τ }

theorem primeArtinValue_eq_of_liesOver
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (ρ : ComplexDual (L ≃ₐ[K] L))
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (W W' : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (hW : W.asIdeal.LiesOver p.asIdeal) (hW' : W'.asIdeal.LiesOver p.asIdeal) :
    primeArtinValue ρ W = primeArtinValue ρ W' := by
  classical
  letI : W.asIdeal.LiesOver p.asIdeal := hW
  letI : W'.asIdeal.LiesOver p.asIdeal := hW'
  obtain ⟨σ, hσ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal W'.asIdeal W.asIdeal (L ≃ₐ[K] L)
  have hab (τ : L ≃ₐ[K] L) : σ * τ * σ⁻¹ = τ := by
    rw [mul_comm σ τ, mul_inv_cancel_right]
  have hid : (MulAut.conj σ : (L ≃ₐ[K] L) →* (L ≃ₐ[K] L)) =
      MonoidHom.id (L ≃ₐ[K] L) :=
    MonoidHom.ext fun τ => hab τ
  have hin : W.asIdeal.inertia (L ≃ₐ[K] L) = W'.asIdeal.inertia (L ≃ₐ[K] L) := by
    rw [← hσ, Ideal.inertia_smul, hid, Subgroup.map_id]
  have hF : IsArithFrobAt (𝓞 K) (arithFrobAt (𝓞 K) (L ≃ₐ[K] L) W'.asIdeal) W.asIdeal := by
    have h := (IsArithFrobAt.arithFrobAt (𝓞 K) (L ≃ₐ[K] L) W'.asIdeal).conj σ
    rw [hσ] at h
    rw [mul_comm σ (arithFrobAt (𝓞 K) (L ≃ₐ[K] L) W'.asIdeal), mul_inv_cancel_right] at h
    exact h
  have hmem : arithFrobAt (𝓞 K) (L ≃ₐ[K] L) W'.asIdeal *
      (arithFrobAt (𝓞 K) (L ≃ₐ[K] L) W.asIdeal)⁻¹ ∈
      W.asIdeal.inertia (L ≃ₐ[K] L) :=
    IsArithFrobAt.mul_inv_mem_inertia hF
      (IsArithFrobAt.arithFrobAt (𝓞 K) (L ≃ₐ[K] L) W.asIdeal)
  by_cases h₁ : W.asIdeal.inertia (L ≃ₐ[K] L) ≤ ρ.ker
  · have h₂ : W'.asIdeal.inertia (L ≃ₐ[K] L) ≤ ρ.ker := by
      simpa only [hin] using h₁
    have hρ : ρ (arithFrobAt (𝓞 K) (L ≃ₐ[K] L) W'.asIdeal) =
        ρ (arithFrobAt (𝓞 K) (L ≃ₐ[K] L) W.asIdeal) := by
      have hker : ρ (arithFrobAt (𝓞 K) (L ≃ₐ[K] L) W'.asIdeal *
          (arithFrobAt (𝓞 K) (L ≃ₐ[K] L) W.asIdeal)⁻¹) = 1 := h₁ hmem
      rw [map_mul, map_inv, mul_inv_eq_one] at hker
      exact hker
    simp only [primeArtinValue, if_pos h₁, if_pos h₂, hρ]
  · have h₂ : ¬ W'.asIdeal.inertia (L ≃ₐ[K] L) ≤ ρ.ker := by
      simpa only [hin] using h₁
    simp only [primeArtinValue, if_neg h₁, if_neg h₂]

theorem primeArtinValue_norm_le_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (ρ : ComplexDual (L ≃ₐ[K] L))
    (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    ‖primeArtinValue ρ W‖ ≤ 1 := by
  classical
  simp only [primeArtinValue]
  split_ifs
  · set σ := arithFrobAt (𝓞 K) (L ≃ₐ[K] L) W.asIdeal
    have hn : 0 < orderOf σ := orderOf_pos σ
    have hσn : σ ^ orderOf σ = 1 := pow_orderOf_eq_one σ
    have hpow : ((ρ σ : ℂˣ) : ℂ) ^ orderOf σ = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hσn, map_one, Units.val_one]
    rw [Complex.norm_eq_one_of_pow_eq_one hpow hn.ne']
  · simp

end DedekindZetaZeroFree.AbelianQuotient
