import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaIdealSeries
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct
import Conjectures.EmberEdisonNumberTheory.OaiLocalMellinNormFiberPair

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original modules DirichletL/Hecke/Euler and DirichletL/IdealEuler.
SPDX-License-Identifier: Apache-2.0. -/

namespace OAI.SevenEighths.HeckeFamily

noncomputable section

open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Artin
open scoped Classical BigOperators

local instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

theorem idealCoeff_norm_le_one (χ : Character) (I : Ideal O) : ‖idealCoeff χ I‖ ≤ 1 := by
  letI : Finite (O ⧸ χ.modulus) := Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  exact IdealCharacter.norm_ofResidue_le_one χ.modulus χ.residue χ.unit_trivial I

private theorem weightedSum_fiber (χ : Character) (s : ℂ) (n : ℕ) :
    (∑' I : {I : Ideal O // I.absNorm = n}, PortedIdealEuler.weight (idealCoeff χ) s I.val) =
      LSeries.term (OAI.MellinNormFibers.normFiberCoeff (idealCoeff χ)) s n := by
  by_cases hn : n = 0
  · subst n
    have hzero (I : {I : Ideal O // I.absNorm = 0}) :
        PortedIdealEuler.weight (idealCoeff χ) s I.val = 0 := by
      have hI : I.val = 0 := Ideal.absNorm_eq_zero_iff.mp I.property
      rw [hI, PortedIdealEuler.weight, map_zero, zero_mul]
    simp only [hzero, tsum_zero, LSeries.term_zero]
  · let finiteFiber := Ideal.finite_setOfPred_absNorm_eq (S := O) n
    letI : Fintype {I : Ideal O // I.absNorm = n} := finiteFiber.fintype
    have hterm (I : {I : Ideal O // I.absNorm = n}) :
        PortedIdealEuler.weight (idealCoeff χ) s I.val = idealCoeff χ I.val * (n : ℂ) ^ (-s) := by
      change idealCoeff χ I.val * (I.val.absNorm : ℂ) ^ (-s) = _
      rw [I.property]
    simp only [hterm, tsum_fintype, ← Finset.sum_mul, LSeries.term_of_ne_zero hn,
      Complex.cpow_neg, div_eq_mul_inv]
    congr 1
    exact (Finset.sum_subtype
      (Ring.HasFiniteQuotients.finite_absNorm_eq (S := O) n).toFinset
      (fun _ => Set.Finite.mem_toFinset _) (idealCoeff χ)).symm

theorem LFunction_eq_normFiber_LSeries (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s = LSeries (OAI.MellinNormFibers.normFiberCoeff (idealCoeff χ)) s := by
  rw [LFunction_eq_weighted_ideal_tsum χ (idealCoeff χ) (fun _ => idealCoeff_span χ) hs]
  have hsum : Summable (PortedIdealEuler.weight (idealCoeff χ) s) := by
    apply (Dedekind.weight_sum K hs).summable.norm.of_norm_bounded
    intro I
    change ‖idealCoeff χ I * Dedekind.weight K s I‖ ≤ ‖Dedekind.weight K s I‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (idealCoeff_norm_le_one χ I)
  have hfiber := hsum.hasSum.tsum_fiberwise (fun I : Ideal O => I.absNorm)
  change HasSum (fun n : ℕ => ∑' I : {I : Ideal O // I.absNorm = n},
    PortedIdealEuler.weight (idealCoeff χ) s I.val) _ at hfiber
  simp_rw [weightedSum_fiber χ s] at hfiber
  exact hfiber.tsum_eq.symm

theorem LFunction_hasEulerProduct (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace K =>
      (1 - idealCoeff χ v.asIdeal * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (LFunction χ s) := by
  rw [LFunction_eq_weighted_ideal_tsum χ (idealCoeff χ) (fun _ => idealCoeff_span χ) hs]
  exact (PortedIdealEuler.euler_result K (idealCoeff χ) (idealCoeff_norm_le_one χ) hs).2.1

theorem LFunction_excise (χ : Character) {s : ℂ} (hs : 1 < s.re)
    (S : Finset (FinPlace K)) :
    (∑' I : Ideal O, if ∀ v ∈ S, ¬ v.asIdeal ∣ I then
      idealCoeff χ I * (I.absNorm : ℂ) ^ (-s) else 0) =
      (∏ v ∈ S, (1 - idealCoeff χ v.asIdeal * (v.asIdeal.absNorm : ℂ) ^ (-s))) *
        LFunction χ s := by
  rw [LFunction_eq_weighted_ideal_tsum χ (idealCoeff χ) (fun _ => idealCoeff_span χ) hs]
  exact PortedIdealEuler.excise (idealCoeff χ) (idealCoeff_norm_le_one χ) S hs

end

end OAI.SevenEighths.HeckeFamily

open OAI.SevenEighths

theorem Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeCanonicalEuler :
    (by
      classical
      exact ∀ (χ : OAI.SevenEighths.HeckeFamily.Character) (s : ℂ), 1 < s.re →
        let K := OAI.SevenEighths.HeckeFamily.K
        let O := OAI.SevenEighths.HeckeFamily.O
        let L := OAI.SevenEighths.HeckeFamily.LFunction χ s
        let a := OAI.SevenEighths.HeckeFamily.idealCoeff χ
        let c := OAI.MellinNormFibers.normFiberCoeff a
        let w := fun I : Ideal O => a I * (I.absNorm : ℂ) ^ (-s)
        L = LSeries c s ∧
        HasProd (fun v : IsDedekindDomain.HeightOneSpectrum O => (1 - w v.asIdeal)⁻¹) L ∧
        ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum O),
          (∑' I : Ideal O, if ∀ v ∈ S, ¬ v.asIdeal ∣ I then w I else 0) =
            (∏ v ∈ S, (1 - w v.asIdeal)) * L) := by
  classical
  intro χ s hs _ _ _ _ _ _
  exact ⟨HeckeFamily.LFunction_eq_normFiber_LSeries χ hs,
    HeckeFamily.LFunction_hasEulerProduct χ hs, HeckeFamily.LFunction_excise χ hs⟩
