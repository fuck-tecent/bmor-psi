import Conjectures.EmberEdisonNumberTheory.AxiommathLocalArtinEulerPolynomial.LocalEulerPolynomial
import Conjectures.EmberEdisonNumberTheory.AxiommathDedekindPrimeEulerRegroup.EulerProductRegrouping
import Conjectures.EmberEdisonNumberTheory.AxiommathDedekindPrimeEulerRegroup.WeightedIdealEulerProducts

/-
SPDX-License-Identifier: Apache-2.0
Adapted from AxiomMath. The prime Artin realization is an explicit hypothesis.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Dedekind/GaloisCharacterFactorization.lean
-/

namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField BigOperators
open IsDedekindDomain

local instance allCharacterFactorizationCommGroup (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] : CommGroup (L ≃ₐ[K] L) :=
  { (inferInstance : Group (L ≃ₐ[K] L)) with
    mul_comm := fun σ τ => mul_comm' σ τ }

theorem allCharacterFactorizationOfWeights
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (w : ComplexDual (L ≃ₐ[K] L) → Ideal (𝓞 K) → ℂ)
    (hmul : ∀ ρ I J, w ρ (I * J) = w ρ I * w ρ J)
    (htop : ∀ ρ, w ρ ⊤ = 1)
    (hbot : ∀ ρ, w ρ ⊥ = 0)
    (hnorm : ∀ ρ I, ‖w ρ I‖ ≤ 1)
    (hprime : ∀ (ρ : ComplexDual (L ≃ₐ[K] L))
      (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
      W.asIdeal.LiesOver p.asIdeal → w ρ p.asIdeal = primeArtinValue ρ W)
    (s : ℂ) (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏ ρ : ComplexDual (L ≃ₐ[K] L), ∑' I : Ideal (𝓞 K),
        w ρ I * (Ideal.absNorm I : ℂ) ^ (-s) := by
  classical

  have hρ : ∀ ρ : ComplexDual (L ≃ₐ[K] L),
      HasProd
        (fun P : HeightOneSpectrum (𝓞 K) =>
          (1 - w ρ P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
        (∑' I : Ideal (𝓞 K), w ρ I * (Ideal.absNorm I : ℂ) ^ (-s)) := by
    intro ρ
    exact weightedIdealEulerProduct_hasProd K (w ρ) (hmul ρ) (htop ρ) (hbot ρ) (hnorm ρ) s hs

  have hA := hasProd_prod
    (f := fun (ρ : ComplexDual (L ≃ₐ[K] L)) (P : HeightOneSpectrum (𝓞 K)) =>
      (1 - w ρ P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
    (a := fun ρ : ComplexDual (L ≃ₐ[K] L) =>
      ∑' I : Ideal (𝓞 K), w ρ I * (Ideal.absNorm I : ℂ) ^ (-s))
    (s := Finset.univ) (fun ρ _ => hρ ρ)

  have hpoint : ∀ p : HeightOneSpectrum (𝓞 K),
      (∏ ρ : ComplexDual (L ≃ₐ[K] L),
        (1 - w ρ p.asIdeal * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) =
      ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
        (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹ := by
    intro p
    obtain ⟨Q₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 K) (S := 𝓞 L) p.asIdeal
    have hne : Q₀.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver p.ne_bot Q₀.2
    let W : HeightOneSpectrum (𝓞 L) := ⟨Q₀.1, Q₀.2.1, hne⟩
    have hW : W.asIdeal.LiesOver p.asIdeal := Q₀.2.2
    set x : ℂ := (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) with hx

    have hinv : (∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
          (1 - x ^ Q.inertiaDeg (𝓞 K))⁻¹) =
        ∏ ρ : ComplexDual (L ≃ₐ[K] L), (1 - primeArtinValue ρ W * x)⁻¹ := by
      rw [Finset.prod_inv_distrib, localEulerPolynomial K L p W hW x,
        ← Finset.prod_inv_distrib]

    have hfac : ∀ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
        x ^ Q.inertiaDeg (𝓞 K) = (Ideal.absNorm Q : ℂ) ^ (-s) := by
      intro Q hQ
      obtain ⟨hQp, hQL⟩ :=
        (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 L)).mp hQ
      letI : Q.IsPrime := hQp
      letI : Q.LiesOver p.asIdeal := hQL
      have hN : ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (Q.inertiaDeg (𝓞 K)) =
          (Ideal.absNorm Q : ℂ) := by
        rw [← Nat.cast_pow, Ideal.absNorm_pow_inertiaDeg (p := p.asIdeal) (q := Q)
          (R := 𝓞 K) (S := 𝓞 L)]
      rw [hx]
      calc ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ Q.inertiaDeg (𝓞 K)
          = (Ideal.absNorm p.asIdeal : ℂ) ^ ((Q.inertiaDeg (𝓞 K)) * (-s)) := by
            rw [Complex.cpow_nat_mul]
        _ = (((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (Q.inertiaDeg (𝓞 K))) ^ (-s) := by
            rw [Complex.natCast_cpow_natCast_mul]
        _ = (Ideal.absNorm Q : ℂ) ^ (-s) := by rw [hN]
    have hprod_fac : (∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
          (1 - x ^ Q.inertiaDeg (𝓞 K))⁻¹) =
        ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
          (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹ :=
      Finset.prod_congr rfl fun Q hQ => by rw [hfac Q hQ]
    have hpav : (∏ ρ : ComplexDual (L ≃ₐ[K] L), (1 - primeArtinValue ρ W * x)⁻¹) =
        ∏ ρ : ComplexDual (L ≃ₐ[K] L), (1 - w ρ p.asIdeal * x)⁻¹ :=
      Finset.prod_congr rfl fun ρ _ => by rw [← hprime ρ p W hW]
    rw [hx] at hpav
    calc (∏ ρ : ComplexDual (L ≃ₐ[K] L),
          (1 - w ρ p.asIdeal * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)
        = ∏ ρ : ComplexDual (L ≃ₐ[K] L),
            (1 - primeArtinValue ρ W * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ := by
          rw [hpav]
      _ = ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
            (1 - x ^ Q.inertiaDeg (𝓞 K))⁻¹ := by rw [hx]; exact hinv.symm
      _ = ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
            (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹ := hprod_fac

  have hA' : HasProd
      (fun P : HeightOneSpectrum (𝓞 K) =>
        ∏ Q ∈ IsDedekindDomain.primesOverFinset P.asIdeal (𝓞 L),
          (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹)
      (∏ ρ : ComplexDual (L ≃ₐ[K] L),
        ∑' I : Ideal (𝓞 K), w ρ I * (Ideal.absNorm I : ℂ) ^ (-s)) :=
    hA.congr_fun fun P => (hpoint P).symm
  exact (hA'.unique (primeEulerRegroup K L s hs)).symm

end DedekindZetaZeroFree.AbelianQuotient
