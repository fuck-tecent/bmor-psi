import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part008
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.NumberTheory.Chebyshev

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part019.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
section


namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField

open Ideal IsDedekindDomain

open DedekindZetaZeroFree.Odlyzko

theorem multiplicativeIdealEncoding
    (K : Type*) [Field K] [NumberField K]
    (g : Ideal (𝓞 K) →*₀ ℂ) :
    ∃ f : ℕ →*₀ ℂ,
      (∀ n : ℕ, f n =
        Odlyzko.extendByZero (Odlyzko.idealPrimeCode K)
          (fun I : Odlyzko.NonzeroIdeal K => g (I : Ideal (𝓞 K))) n) ∧
      (∀ p : Nat.Primes, f p =
        (Odlyzko.primeIdealAtCode K (p : ℕ)).elim 0 (fun P => g P.asIdeal)) := by
  classical
  let a : ℕ → ℂ := fun n =>
    (Odlyzko.primeIdealAtCode K n).elim 0 (fun P => g P.asIdeal)
  have ha_code : ∀ P : HeightOneSpectrum (𝓞 K),
      a (Odlyzko.primeIdealCode K P) = g P.asIdeal := by
    intro P
    simp [a, Odlyzko.primeIdealAtCode_primeIdealCode]
  have ha_ne : ∀ p, a p ≠ 0 → Odlyzko.primeIdealAtCode K p ≠ none := by
    intro p hp h
    exact hp (by simp [a, h])

  have h_exists_code : ∀ {b : ℕ → ℂ},
      (∀ p, b p ≠ 0 → Odlyzko.primeIdealAtCode K p ≠ none) →
      ∀ {n : ℕ}, Odlyzko.primeValueHom b n ≠ 0 →
      ∃ I : Odlyzko.NonzeroIdeal K, Odlyzko.idealPrimeCode K I = n := by
    intro b hb n hn
    have hn0 : n ≠ 0 := by
      intro h; exact hn (by rw [h, map_zero])
    refine Odlyzko.exists_idealPrimeCode_eq_of_primeFactors K hn0 ?_
    intro p hp
    have hpsupp : p ∈ n.factorization.support := by
      simp_all [Multiset.mem_coe, Nat.mem_primeFactorsList', Nat.mem_primeFactors]
    have hprod : n.factorization.prod (fun q e => b q ^ e) ≠ 0 := by
      simpa [Odlyzko.primeValueHom, hn0] using hn
    have hne := (Finsupp.prod_ne_zero_iff.mp hprod) p hpsupp
    have hbp : b p ≠ 0 :=
      (pow_ne_zero_iff (Finsupp.mem_support_iff.mp hpsupp)).mp hne
    cases h : Odlyzko.primeIdealAtCode K p with
    | none => exact absurd (hb p hbp) (by simp [h])
    | some P => exact ⟨P, (Odlyzko.primeIdealAtCode_eq_some_iff K).1 h⟩

  have h_in_range : ∀ I : Odlyzko.NonzeroIdeal K,
      Odlyzko.primeValueHom a (Odlyzko.idealPrimeCode K I) = g (I : Ideal (𝓞 K)) := by
    intro I
    have hcoe : ((Odlyzko.idealPrimeFactors K I).map
        (fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal)).prod = (I : Ideal (𝓞 K)) := by
      rw [← Odlyzko.idealOfPrimeFactors_coe]
      exact congrArg (fun J : Odlyzko.NonzeroIdeal K => (J : Ideal (𝓞 K)))
        (Odlyzko.idealOfPrimeFactors_idealPrimeFactors K I)
    have hmap : ((Odlyzko.idealPrimeFactors K I).map (Odlyzko.primeIdealCode K)).map a
        = (Odlyzko.idealPrimeFactors K I).map (fun P => g P.asIdeal) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro P _
      exact ha_code P
    rw [Odlyzko.idealPrimeCode,
      Odlyzko.primeValueHom_multiset_prod_of_prime a
        (Odlyzko.prime_mem_idealPrimeCode_factors K I),
      hmap, ← hcoe, map_multiset_prod g, Multiset.map_map]
    rfl
  refine ⟨Odlyzko.primeValueHom a, ?_, ?_⟩
  · intro n
    by_cases hmem : n ∈ Set.range (Odlyzko.idealPrimeCode K)
    · obtain ⟨I, hI⟩ := hmem
      rw [← hI, Odlyzko.extendByZero_apply (Odlyzko.idealPrimeCode K)
        (Odlyzko.idealPrimeCode_injective K)
        (fun I : Odlyzko.NonzeroIdeal K => g (I : Ideal (𝓞 K))) I]
      exact h_in_range I
    · rw [Odlyzko.extendByZero_eq_zero_of_not_mem_range _ _ hmem]
      by_contra hne
      obtain ⟨I, hI⟩ := h_exists_code ha_ne hne
      exact hmem ⟨I, hI⟩
  · intro p
    exact Odlyzko.primeValueHom_apply_prime_subtype a p

end DedekindZetaZeroFree.AbelianQuotient

end

section
section

namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField BigOperators

private lemma norm_extendByZero {α β E : Type*} [SeminormedAddCommGroup E] (e : α → β)
    (he : Function.Injective e) (f : α → E) (b : β) :
    ‖Odlyzko.extendByZero e f b‖ = Odlyzko.extendByZero e (fun a => ‖f a‖) b := by
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    rw [Odlyzko.extendByZero_apply e he f a,
      Odlyzko.extendByZero_apply e he (fun a => ‖f a‖) a]
  · rw [Odlyzko.extendByZero_eq_zero_of_not_mem_range e f hb,
      Odlyzko.extendByZero_eq_zero_of_not_mem_range e (fun a => ‖f a‖) hb, norm_zero]

theorem genericIdealEulerProduct
    (K : Type*) [Field K] [NumberField K]
    (g : Ideal (𝓞 K) →*₀ ℂ)
    (hg : Summable (fun I : Ideal (𝓞 K) => ‖g I‖)) :
    HasProd
      (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (1 - g P.asIdeal)⁻¹)
      (∑' I : Ideal (𝓞 K), g I) := by
  obtain ⟨F, hF1, hF2⟩ := multiplicativeIdealEncoding K g
  have hsumm_nz : Summable (fun I : Odlyzko.NonzeroIdeal K => ‖g (I : Ideal (𝓞 K))‖) :=
    hg.comp_injective Subtype.val_injective
  have hnorm : ∀ n, ‖F n‖ = Odlyzko.extendByZero (Odlyzko.idealPrimeCode K)
      (fun I : Odlyzko.NonzeroIdeal K => ‖g (I : Ideal (𝓞 K))‖) n := by
    intro n
    rw [hF1 n]
    exact norm_extendByZero _ (Odlyzko.idealPrimeCode_injective K) _ n
  have hsumm_F : Summable (fun n => ‖F n‖) := by
    rw [show (fun n => ‖F n‖) = Odlyzko.extendByZero (Odlyzko.idealPrimeCode K)
        (fun I : Odlyzko.NonzeroIdeal K => ‖g (I : Ideal (𝓞 K))‖) from funext hnorm]
    exact Odlyzko.summable_extendByZero _ (Odlyzko.idealPrimeCode_injective K) hsumm_nz
  have hsub : Function.support g ⊆ {I : Ideal (𝓞 K) | I ≠ 0} := by
    intro I hI h0
    exact hI (by rw [h0, map_zero])
  have hsumm_nz_g : Summable (fun I : Odlyzko.NonzeroIdeal K => g (I : Ideal (𝓞 K))) :=
    (hg.of_norm).comp_injective Subtype.val_injective
  have hts : (∑' I : Odlyzko.NonzeroIdeal K, g (I : Ideal (𝓞 K))) =
      ∑' I : Ideal (𝓞 K), g I := tsum_subtype_eq_of_support_subset hsub
  have hhasSum_nz : HasSum (fun I : Odlyzko.NonzeroIdeal K => g (I : Ideal (𝓞 K)))
      (∑' I : Ideal (𝓞 K), g I) := by
    have h := hsumm_nz_g.hasSum
    rw [hts] at h
    exact h
  have hhasSum_F : HasSum (fun n => F n) (∑' I : Ideal (𝓞 K), g I) := by
    rw [show (fun n => F n) = Odlyzko.extendByZero (Odlyzko.idealPrimeCode K)
        (fun I : Odlyzko.NonzeroIdeal K => g (I : Ideal (𝓞 K))) from funext hF1]
    exact Odlyzko.hasSum_extendByZero _ (Odlyzko.idealPrimeCode_injective K) hhasSum_nz
  have htsum : (∑' n, F n) = ∑' I : Ideal (𝓞 K), g I := hhasSum_F.tsum_eq
  have hEuler : HasProd (fun p : Nat.Primes => (1 - F p)⁻¹) (∑' n, F n) :=
    EulerProduct.eulerProduct_completely_multiplicative_hasProd hsumm_F
  have hout : ∀ p : Nat.Primes, p ∉ Set.range (Odlyzko.primeIdealCodeEmbedding K) →
      (1 - F p)⁻¹ = 1 := by
    intro p hp
    have hnone : Odlyzko.primeIdealAtCode K (p : ℕ) = none := by
      cases h : Odlyzko.primeIdealAtCode K (p : ℕ) with
      | none => rfl
      | some P =>
          exact absurd ⟨P, Subtype.ext ((Odlyzko.primeIdealAtCode_eq_some_iff K).1 h)⟩ hp
    rw [hF2 p, hnone]
    simp
  have hcodes : HasProd ((fun p : Nat.Primes => (1 - F p)⁻¹) ∘ Odlyzko.primeIdealCodeEmbedding K)
      (∑' n, F n) :=
    ((Odlyzko.primeIdealCodeEmbedding K).injective.hasProd_iff hout).2 hEuler
  refine (htsum ▸ hcodes).congr_fun (fun P => ?_)
  simp only [Function.comp_apply]
  have hval : (Odlyzko.primeIdealCodeEmbedding K P : ℕ) = Odlyzko.primeIdealCode K P := rfl
  rw [hF2 (Odlyzko.primeIdealCodeEmbedding K P), hval,
    Odlyzko.primeIdealAtCode_primeIdealCode]
  simp

end DedekindZetaZeroFree.AbelianQuotient

end

section
section

namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField BigOperators

theorem weightedIdealEulerProduct_hasProd
    (K : Type*) [Field K] [NumberField K]
    (w : Ideal (𝓞 K) → ℂ)
    (hmul : ∀ I J, w (I * J) = w I * w J)
    (htop : w ⊤ = 1) (hbot : w ⊥ = 0)
    (hnorm : ∀ I, ‖w I‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) :
    HasProd
      (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
        (1 - w P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
      (∑' I : Ideal (𝓞 K), w I * (Ideal.absNorm I : ℂ) ^ (-s)) := by
  obtain ⟨g, hg⟩ := weightedIdealSummandHom_exists K w hmul htop hbot hnorm s hs
  have hsum : Summable (fun I : Ideal (𝓞 K) => ‖g I‖) := by
    simpa only [hg] using weightedIdealSummability K w hmul htop hbot hnorm s hs
  simpa only [hg] using genericIdealEulerProduct K g hsum

theorem dedekindZeta_hasSum_nonzeroIdeals
    (K : Type*) [Field K] [NumberField K] (s : ℂ) (hs : 1 < s.re) :
    HasSum
      (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))
      (NumberField.dedekindZeta K s) := by
  exact DedekindZetaZeroFree.Odlyzko.hasSum_nonzeroIdeal_inverseNormPower K hs

theorem dedekindZeta_idealEulerProduct_hasProd
    (K : Type*) [Field K] [NumberField K] (s : ℂ) (hs : 1 < s.re) :
    HasProd
      (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
        (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
      (NumberField.dedekindZeta K s) := by
  exact DedekindZetaZeroFree.Odlyzko.dedekindZeta_primeIdeal_eulerProduct_hasProd K hs

end DedekindZetaZeroFree.AbelianQuotient

end

section
namespace Zsqrt3Chen.HinzGoldenEuler
open HinzVaughan HinzMitsuiModes HinzMitsuiNormGrouping
open scoped Classical NumberField
noncomputable section

set_option maxHeartbeats 800000 in
abbrev K := QuadraticAlgebra ℚ 2 6
set_option maxHeartbeats 800000 in
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (2 : ℚ) 6)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩

set_option maxHeartbeats 800000 in
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

set_option maxHeartbeats 800000 in
noncomputable def ringTransport : GI ≃+* 𝓞 K :=
  HinzBridge.golden_order_equiv_ringOfIntegers.toRingEquiv

set_option maxHeartbeats 800000 in
noncomputable def toGoldenIdeals : Ideal (𝓞 K) ≃ Ideal GI where
  toFun := fun J => J.map ringTransport.symm.toRingHom
  invFun := fun J => J.map ringTransport.toRingHom
  left_inv := by
    intro J
    change (J.map ringTransport.symm.toRingHom).map ringTransport.toRingHom = J
    rw [Ideal.map_map, show ringTransport.toRingHom.comp ringTransport.symm.toRingHom = RingHom.id _ by
      apply RingHom.ext; intro x; exact ringTransport.apply_symm_apply x, Ideal.map_id]
  right_inv := by
    intro J
    change (J.map ringTransport.toRingHom).map ringTransport.symm.toRingHom = J
    rw [Ideal.map_map, show ringTransport.symm.toRingHom.comp ringTransport.toRingHom = RingHom.id _ by
      apply RingHom.ext; intro x; exact ringTransport.symm_apply_apply x, Ideal.map_id]

set_option maxHeartbeats 800000 in
theorem transport_absNorm (J : Ideal (𝓞 K)) :
    Ideal.absNorm (toGoldenIdeals J) = Ideal.absNorm J := by
  rw [Ideal.absNorm_eq_natCard,Ideal.absNorm_eq_natCard]
  exact (Nat.card_congr (Ideal.quotientEquiv J (toGoldenIdeals J) ringTransport.symm rfl).toEquiv).symm


set_option maxHeartbeats 800000 in
theorem principalIdealEuler_hasProd {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (z : ℂ) (hz : 1<z.re) :
    HasProd (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
        (1 - principalWeight (toGoldenIdeals P.asIdeal) *
          (Ideal.absNorm P.asIdeal : ℂ)^(-z))⁻¹)
      (∑' J : Ideal GI, principalWeight J * (Ideal.absNorm J : ℂ)^(-z)) := by
  let w := fun J : Ideal (𝓞 K) => principalWeight (toGoldenIdeals J)
  have hw : ∀ I J, w (I*J) = w I * w J := by
    intro I J
    change principalWeight ((I*J).map ringTransport.symm.toRingHom) = _
    rw [Ideal.map_mul, principalWeight_mul]
    rfl
  have ht' : w ⊤ = 1 := by
    change principalWeight ((⊤ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom) = 1
    rw [Ideal.map_top,principalWeight_one]
  have hb : w ⊥ = 0 := by
    change principalWeight ((⊥ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom) = 0
    rw [Ideal.map_bot]
    simp [principalWeight]
  have hnorm : ∀ I, ‖w I‖ ≤ 1 := by
    intro I
    by_cases hi : toGoldenIdeals I = ⊥
    · simp [w,hi,principalWeight]
    · exact (principalWeight_norm _ hi).le
  have hp := DedekindZetaZeroFree.AbelianQuotient.weightedIdealEulerProduct_hasProd K w hw ht' hb hnorm z hz
  have he : (∑' I : Ideal (𝓞 K), w I * (Ideal.absNorm I : ℂ)^(-z)) =
      ∑' J : Ideal GI, principalWeight J * (Ideal.absNorm J : ℂ)^(-z) := by
    rw [← toGoldenIdeals.tsum_eq]
    simp [w,transport_absNorm]
  exact he ▸ hp

set_option maxHeartbeats 800000 in
theorem principalIdeal_summable {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (z : ℂ) (hz : 1<z.re) :
    Summable fun J : Ideal GI => ‖principalWeight J * (Ideal.absNorm J : ℂ)^(-z)‖ := by
  let w := fun J : Ideal (𝓞 K) => principalWeight (toGoldenIdeals J)
  have hw : ∀ I J, w (I*J) = w I * w J := by
    intro I J
    change principalWeight ((I*J).map ringTransport.symm.toRingHom) = _
    rw [Ideal.map_mul, principalWeight_mul]
    rfl
  have ht' : w ⊤ = 1 := by
    change principalWeight ((⊤ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom) = 1
    rw [Ideal.map_top,principalWeight_one]
  have hb : w ⊥ = 0 := by
    change principalWeight ((⊥ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom) = 0
    rw [Ideal.map_bot]
    simp [principalWeight]
  have hnorm : ∀ I, ‖w I‖ ≤ 1 := by
    intro I
    by_cases hi : toGoldenIdeals I = ⊥
    · simp [w,hi,principalWeight]
    · exact (principalWeight_norm _ hi).le
  apply toGoldenIdeals.summable_iff.mp
  change Summable (fun J : Ideal (𝓞 K) => ‖w J * (Ideal.absNorm (toGoldenIdeals J) : ℂ)^(-z)‖)
  simpa only [transport_absNorm] using
    (DedekindZetaZeroFree.AbelianQuotient.weightedIdealSummability K w hw ht' hb hnorm z hz)

set_option maxHeartbeats 800000 in
theorem principalCoeff_tsum_eq {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (z : ℂ) (hz : 1<z.re) :
    (∑' J : Ideal GI, principalWeight J * (Ideal.absNorm J : ℂ)^(-z)) =
      LSeries (principalCoeff ht hn hr) z := by
  let N := Ideal.absNorm (S := GI)
  let e := Equiv.sigmaFiberEquiv N
  let q (J : Ideal GI) := principalWeight J * (Ideal.absNorm J : ℂ)^(-z)
  have hsum : Summable q := (principalIdeal_summable ht hn hr z hz).of_norm
  have hσ : Summable (fun x : Σ n, {J : Ideal GI // N J = n} => q x.2.1) :=
    hsum.comp_injective e.injective
  rw [← e.tsum_eq]
  change (∑' x : Σ n, {J : Ideal GI // N J = n}, q x.2.1) = _
  rw [hσ.tsum_sigma' (fun n => hsum.comp_injective Subtype.val_injective)]
  apply tsum_congr
  intro n
  by_cases hn0 : n = 0
  · subst n
    rw [LSeries.term_zero]
    have hzero : ∀ J : {J : Ideal GI // N J = 0}, q J.1 = 0 := by
      intro J
      have hj : (J:Ideal GI) = ⊥ := Ideal.absNorm_eq_zero_iff.mp J.2
      simp [q,hj,principalWeight]
    simp [hzero]
  · rw [LSeries.term_of_ne_zero hn0]
    have hN : (↑n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hh (J : {J : Ideal GI // N J = n}) :
        q J.1 = principalWeight J.1 * (n:ℂ)^(-z) := by
      dsimp [q]
      rw [show Ideal.absNorm J.1 = n from J.2]
    simp_rw [hh]
    rw [tsum_mul_right, principalCoeff]
    have he : (∑' J : {J : Ideal GI // N J = n}, principalWeight J.1) =
        ∑ J ∈ normFiber n, principalWeight J := by
      have hf : ∀ J : Ideal GI, N J = n ↔ J ∈ normFiber n := by
        intro J
        rw [mem_normFiber]
        refine ⟨fun h => ⟨?_, h⟩, And.right⟩
        intro hj
        exact hn0 (h.symm.trans (by simp [N,hj]))
      let E : {J : Ideal GI // N J = n} ≃ {J // J ∈ normFiber n} :=
        Equiv.subtypeEquivRight hf
      calc
        _ = ∑' J : {J // J ∈ normFiber n}, principalWeight J.1 :=
            E.tsum_eq (fun J : {J // J ∈ normFiber n} => principalWeight J.1)
        _ = _ := by
          rw [tsum_fintype]
          change (∑ J ∈ (normFiber n).attach, principalWeight J.1) = _
          exact Finset.sum_attach _ _
    rw [he, div_eq_mul_inv, Complex.cpow_neg]

end
end Zsqrt3Chen.HinzGoldenEuler
end

section
namespace Zsqrt3Chen.HinzGoldenEulerBoundary
open HinzGoldenEuler HinzEulerPositivity HinzMitsuiModes
open scoped Classical NumberField
open Complex
noncomputable section
set_option maxHeartbeats 1400000 in
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (2 : ℚ) 6)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
set_option maxHeartbeats 1400000 in
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

set_option maxHeartbeats 1400000 in
noncomputable def principalL {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (z : ℂ) : ℂ :=
  ∑' J : Ideal HinzVaughan.GI, principalWeight J * (Ideal.absNorm J : ℂ)^(-z)

set_option maxHeartbeats 1400000 in
theorem mode_zero {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    {J : Ideal HinzVaughan.GI} (hJ : J≠⊥) : principalWeight J = 1 := by
  simp [principalWeight,hJ]

end
end Zsqrt3Chen.HinzGoldenEulerBoundary
end


section
namespace Zsqrt3Chen.HinzMitsuiPrincipalDeletion
open HinzGoldenEuler HinzVaughan
open scoped Classical NumberField BigOperators

local instance : Fact (¬IsSquare (QuadraticAlgebra.discr (2:ℚ) 6)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

abbrev PS := IsDedekindDomain.HeightOneSpectrum (𝓞 K)

noncomputable def fromHeight : PS ↪ Ideal GI :=
  ⟨fun P=>toGoldenIdeals P.asIdeal,fun P P' h=>IsDedekindDomain.HeightOneSpectrum.ext (toGoldenIdeals.injective h)⟩

theorem fromHeight_prime (p : PS) : Prime (fromHeight p) := by
  have hne : fromHeight p≠⊥ := by
    intro h
    have hh : toGoldenIdeals (⊥ : Ideal (𝓞 K))=⊥ := Ideal.map_bot
    exact p.ne_bot (toGoldenIdeals.injective (h.trans hh.symm))
  apply (Ideal.prime_iff_isPrime hne).mpr
  letI : p.asIdeal.IsPrime := p.isPrime
  exact Ideal.map_isPrime_of_equiv ringTransport.symm


end Zsqrt3Chen.HinzMitsuiPrincipalDeletion
end


section
namespace Zsqrt3Chen.HinzMitsuiZeroAnglePrincipal
open HinzVaughan HinzAbelContinuation HinzMitsuiNormGrouping HinzMitsuiAngularSeries
open HinzMitsuiAngularContinuation HinzGoldenEuler HinzGoldenEulerBoundary
open HinzMitsuiUnweightedSector
open scoped Classical NumberField BigOperators
open Complex Set

local instance : Fact (¬IsSquare (QuadraticAlgebra.discr (2:ℚ) 6)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance


noncomputable def principalUnit {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (z : ℂ) : ℂ :=
    continued (centeredCoeff ht hn hr) z + (idealDensity r s:ℂ)*riemannZeta z

theorem principalUnit_agrees {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (z : ℂ) (hz : 1<z.re) :
    principalUnit ht hn hr z = LSeries (principalCoeff ht hn hr) z := by
  rw [principalUnit,centered_agrees ht hn hr hz,←LSeries_one_eq_riemannZeta hz]
  let ρ : ℂ := idealDensity r s
  have h₀ := (centered_summable ht hn hr hz).hasSum
  have h₁ := (LSeriesSummable_one_iff.mpr hz).hasSum.mul_left ρ
  have h := (h₀.add h₁)
  have he (n : ℕ) : LSeries.term (principalCoeff ht hn hr) z n =
      LSeries.term (centeredCoeff ht hn hr) z n + ρ*LSeries.term 1 z n := by
    by_cases hn₀ : n=0
    · subst n; simp only [LSeries.term_zero,mul_zero,add_zero]
    · rw [LSeries.term_of_ne_zero hn₀,LSeries.term_of_ne_zero hn₀,LSeries.term_of_ne_zero hn₀]
      simp [centeredCoeff,ρ]
      ring
  have hh : HasSum (LSeries.term (principalCoeff ht hn hr) z)
      (LSeries (centeredCoeff ht hn hr) z + ρ * LSeries 1 z) := by
    rw [show LSeries.term (principalCoeff ht hn hr) z = _ from funext he]
    exact h
  exact hh.tsum_eq.symm


end Zsqrt3Chen.HinzMitsuiZeroAnglePrincipal
end

section
namespace Zsqrt3Chen.HinzPrincipalPole
open Complex HinzMitsuiUnweightedSector HinzMitsuiNormGrouping
open HinzAbelContinuation HinzMitsuiAngularContinuation HinzMitsuiZeroAnglePrincipal
open HinzGoldenEulerBoundary HinzGoldenEuler Filter Asymptotics
open scoped Topology

noncomputable def regularZeta (z : ℂ) : ℂ :=
  ((z-1)*(completedRiemannZeta₀ z - 1/z)+1)*(Gammaℝ z)⁻¹

theorem regularZeta_one : regularZeta 1=1 := by simp [regularZeta,Gammaℝ_one]

theorem regularZeta_deriv {z : ℂ} (hz : z≠0) : DifferentiableAt ℂ regularZeta z := by
  unfold regularZeta
  have hc : DifferentiableAt ℂ completedRiemannZeta₀ z := differentiable_completedZeta₀ z
  have hquot : DifferentiableAt ℂ (fun w : ℂ => 1/w) z :=
    (differentiableAt_const (c:=(1:ℂ))).div differentiableAt_id hz
  exact (((differentiableAt_id.sub_const 1).mul (hc.sub hquot)).add_const 1).mul
    (differentiable_Gammaℝ_inv z)

theorem regularZeta_eq {z : ℂ} (h0 : z≠0) (h1 : z≠1) :
    regularZeta z = (z-1)*riemannZeta z := by
  rw [regularZeta,riemannZeta_def_of_ne_zero h0,completedRiemannZeta_eq]
  have hz' : 1-z ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [hz']
  ring

noncomputable def regularPrincipal {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (z : ℂ) : ℂ :=
  (z-1)*continued (centeredCoeff ht hn hr) z+(idealDensity r s:ℂ)*regularZeta z

theorem regularPrincipal_holomorphic {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    DifferentiableOn ℂ (regularPrincipal ht hn hr) {z : ℂ | 1/2<z.re} := by
  intro z hz
  have hz' : (1:ℝ)/2<z.re := hz
  have z0 : z≠0 := fun h => by subst z; norm_num at hz'
  have H := (angular_centered_holomorphic ht hn hr z hz)
  unfold regularPrincipal
  exact (((differentiableWithinAt_id.sub_const 1).mul H).add
    ((regularZeta_deriv z0).differentiableWithinAt.const_mul (idealDensity r s:ℂ)))

theorem regularPrincipal_one {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    regularPrincipal ht hn hr 1≠0 := by
  have hρ : 0 < idealDensity r s := by
    unfold idealDensity
    exact div_pos (Real.log_pos (by nlinarith)) (by linarith)
  simpa [regularPrincipal, regularZeta_one] using hρ.ne'

theorem regularPrincipal_agrees {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    {z : ℂ} (hz : 1<z.re) :
    regularPrincipal ht hn hr z = (z-1)*principalL ht hn hr z := by
  have h0 : z≠0 := fun h => by subst z; norm_num at hz
  have h1 : z≠1 := fun h => by subst z; norm_num at hz
  rw [regularPrincipal,regularZeta_eq h0 h1, principalL, principalCoeff_tsum_eq ht hn hr z hz,
    ← principalUnit_agrees ht hn hr z hz, principalUnit]
  ring


end Zsqrt3Chen.HinzPrincipalPole
end

section
namespace Zsqrt3Chen.HinzEulerDerivative
open Complex Set Filter

noncomputable def localPower (n : ℝ) (w z : ℂ) : ℂ :=
  w * exp (-z*(Real.log n:ℂ))

theorem norm_localPower {n : ℝ} (hn : 0<n) (w z : ℂ) :
    ‖localPower n w z‖ = ‖w‖*n^(-z.re) := by
  rw [localPower,norm_mul,norm_exp,Real.rpow_def_of_pos hn]
  simp only [neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  rw [show -z.re * Real.log n = Real.log n * -z.re by ring]

theorem localPower_small {n : ℝ} (hn : 2≤n) {w z : ℂ} (hw : ‖w‖≤1) (hz : 1≤z.re) :
    ‖localPower n w z‖ ≤ 1/2 := by
  have hn0 : 0<n := by linarith
  rw [norm_localPower hn0]
  calc
    _ ≤ n^(-z.re) := mul_le_of_le_one_left (by positivity) hw
    _ ≤ n^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ 1/2 := by rw [Real.rpow_neg_one]; exact (inv_le_inv₀ hn0 (by norm_num)).mpr hn |>.trans_eq (by norm_num)

noncomputable def localLog (n : ℝ) (w z : ℂ) : ℂ := -log (1-localPower n w z)


end Zsqrt3Chen.HinzEulerDerivative
end

section
namespace Zsqrt3Chen.HinzGoldenSlope
open Complex HinzGoldenEuler HinzGoldenEulerBoundary HinzMitsuiModes
open HinzEulerDerivative HinzEulerPositivity
open scoped Classical NumberField Topology
open Filter Set
noncomputable section
set_option maxHeartbeats 900000 in
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (2 : ℚ) 6)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
set_option maxHeartbeats 900000 in
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

set_option maxHeartbeats 900000 in
abbrev PS := IsDedekindDomain.HeightOneSpectrum (𝓞 K)
set_option maxHeartbeats 900000 in
noncomputable def N (p : PS) : ℝ := Ideal.absNorm p.asIdeal

set_option maxHeartbeats 900000 in
theorem N_ge_two (p : PS) : 2≤N p := by
  have h0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h => p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h : 2 ≤ Ideal.absNorm p.asIdeal := by omega
  change (2:ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ)
  exact_mod_cast h

set_option maxHeartbeats 900000 in
noncomputable def W {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (p : PS) : ℂ :=
  principalWeight (toGoldenIdeals p.asIdeal)

set_option maxHeartbeats 900000 in
theorem hj (p : PS) : toGoldenIdeals p.asIdeal≠⊥ := by
  intro h
  have sole : toGoldenIdeals (⊥ : Ideal (𝓞 K)) = ⊥ := Ideal.map_bot
  exact p.ne_bot (toGoldenIdeals.injective (h.trans sole.symm))

set_option maxHeartbeats 900000 in
theorem Wnorm {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (p : PS) :
    ‖W ht hn hr p‖=1 := principalWeight_norm _ (hj p)

set_option maxHeartbeats 900000 in
theorem N_summable {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (σ : ℝ) (hσ : 1<σ) :
    Summable fun p : PS => (N p)^(-σ) := by
  have hsum0 := principalIdeal_summable ht hn hr (σ:ℂ) (by simpa using hσ)
  let E : PS ↪ Ideal HinzVaughan.GI := ⟨fun p => toGoldenIdeals p.asIdeal,
    fun p q h => IsDedekindDomain.HeightOneSpectrum.ext (toGoldenIdeals.injective h)⟩
  have h := hsum0.comp_injective E.injective
  change Summable (fun p : PS => ‖principalWeight (toGoldenIdeals p.asIdeal) *
      (Ideal.absNorm (toGoldenIdeals p.asIdeal):ℂ)^(-(σ:ℂ))‖) at h
  have he (p : PS) : ‖principalWeight (toGoldenIdeals p.asIdeal) *
      (Ideal.absNorm (toGoldenIdeals p.asIdeal):ℂ)^(-(σ:ℂ))‖ = (N p)^(-σ) := by
    rw [mode_zero ht hn hr (hj p),one_mul,transport_absNorm]
    change ‖(N p:ℂ)^(-(σ:ℂ))‖ = (N p)^(-σ)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [N_ge_two p])]
    simp
  simpa only [he] using h

set_option maxHeartbeats 900000 in
theorem principalL_logEuler_eq {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    {z : ℂ} (hz : 1<z.re) :
    principalL ht hn hr z = exp (∑' p : PS, localLog (N p) (W ht hn hr p) z) := by
  have hp := principalIdealEuler_hasProd ht hn hr z hz
  have hu (p : PS) : localPower (N p) (W ht hn hr p) z =
      W ht hn hr p * (Ideal.absNorm p.asIdeal:ℂ)^(-z) := by
    have hp0 : 0<N p := by linarith [N_ge_two p]
    have hc : (N p:ℂ)≠0 := by exact_mod_cast hp0.ne'
    change W ht hn hr p * exp (-z*(Real.log (N p):ℂ)) =
      W ht hn hr p * (N p:ℂ)^(-z)
    rw [Complex.cpow_def_of_ne_zero hc,← Complex.ofReal_log hp0.le,mul_comm (-z)]
  have hp' : HasProd (fun p : PS => (1-localPower (N p) (W ht hn hr p) z)⁻¹)
      (principalL ht hn hr z) :=
    hp.congr_fun (fun p => congrArg (fun x : ℂ => (1-x)⁻¹) (hu p))
  have hpow : Summable (fun p : PS => ‖localPower (N p) (W ht hn hr p) z‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (N_summable ht hn hr z.re hz)
    intro p
    rw [norm_localPower (by linarith [N_ge_two p]),Wnorm,one_mul]
  exact (factorL_eq_of_hasProd _ hpow.of_norm (fun p =>
    (localPower_small (N_ge_two p) (Wnorm ht hn hr p).le hz.le).trans_lt (by norm_num)) hp').symm


end
end Zsqrt3Chen.HinzGoldenSlope
end

section
namespace Zsqrt3Chen.HinzPrincipalMangoldt
open Complex Set Filter
open HinzGoldenEuler HinzGoldenSlope HinzGoldenEulerBoundary HinzEulerDerivative
open scoped Classical NumberField Topology
noncomputable section
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (2 : ℚ) 6)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

abbrev PP := Σ _ : PS, ℕ

noncomputable def ppNorm (j : PP) : ℕ := (Ideal.absNorm j.1.asIdeal)^(j.2+1)

noncomputable def ppLog (j : PP) : ℝ := Real.log (N j.1)

noncomputable def mangoldtCoeff (n : ℕ) : ℝ := ∑' j : {j : PP // ppNorm j=n}, ppLog j.1

theorem ppNorm_ne_zero (j : PP) : ppNorm j≠0 :=
  pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.mpr j.1.ne_bot)

theorem ppLog_nonneg (j : PP) : 0≤ppLog j := Real.log_nonneg (by linarith [N_ge_two j.1])

theorem mangoldtCoeff_nonneg (n : ℕ) : 0 ≤ mangoldtCoeff n := tsum_nonneg fun j => ppLog_nonneg j.1

end
end Zsqrt3Chen.HinzPrincipalMangoldt
end

section
namespace Zsqrt3Chen.HinzPrimeNormArithmetic
open Complex Set
open HinzGoldenSlope HinzGoldenEuler
open scoped Classical NumberField BigOperators
noncomputable section
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (2 : ℚ) 6)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem under_nat_prime (P : PS) :
    ∃ p : ℕ, p.Prime ∧ P.asIdeal.under ℤ = Ideal.span {(p:ℤ)} := by
  letI : P.asIdeal.IsMaximal := P.isPrime.isMaximal P.ne_bot
  have hmax : (P.asIdeal.under ℤ).IsMaximal := inferInstance
  have hnb : P.asIdeal.under ℤ ≠ ⊥ := by
    have hnon : ¬IsField ℤ := Int.not_isField
    exact Ring.ne_bot_of_isMaximal_of_not_isField hmax hnon
  exact (Ideal.isPrime_int_iff.mp hmax.isPrime).resolve_left hnb

theorem norm_above_rational_prime (P : PS) {p : ℕ} (he : P.asIdeal.under ℤ = Ideal.span {(p:ℤ)}) :
    Ideal.absNorm P.asIdeal = p ^ P.asIdeal.inertiaDeg ℤ := by
  letI : P.asIdeal.IsPrime := P.isPrime
  letI : P.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) := ⟨he.symm⟩
  simpa using (Ideal.natAbs_pow_inertiaDeg (p:ℤ) P.asIdeal).symm

theorem sum_inertiaDeg_le_two (p : ℕ) (hp : p.Prime) :
    ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K),
      P.inertiaDeg ℤ ≤ 2 := by
  let q : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hn : q≠⊥ := by simp [q,hp.ne_zero]
  have hpr : q.IsPrime := (Ideal.span_singleton_prime (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  letI : q.IsMaximal := hpr.isMaximal hn
  have hsum := Ideal.sum_ramification_inertia (𝓞 K) ℚ K hn
  have hK : Module.finrank ℚ K=2 := QuadraticAlgebra.finrank_eq_two (2:ℚ) 6
  rw [hK] at hsum
  change ∑ P ∈ IsDedekindDomain.primesOverFinset q (𝓞 K), P.inertiaDeg ℤ ≤ 2
  rw [← hsum]
  apply Finset.sum_le_sum
  intro P hP
  have hdata := (IsDedekindDomain.mem_primesOverFinset_iff hn _).mp hP
  letI : P.IsPrime := hdata.1
  letI : P.LiesOver q := hdata.2
  letI : P.IsMaximal := hdata.1.isMaximal (Ideal.ne_bot_of_mem_primesOver hn hdata)
  have he : 0<q.ramificationIdx' P := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx q P hn]
    exact Ideal.ramificationIdx_pos ℤ P
  rw [← Ideal.inertiaDeg_eq_inertiaDeg' q P]
  exact Nat.le_mul_of_pos_left _ he


open HinzPrincipalMangoldt
open scoped ArithmeticFunction

theorem ppNorm_primePower (j : PP) :
    ∃ p k : ℕ, p.Prime ∧ k≠0 ∧ ppNorm j=p^k ∧ j.1.asIdeal.under ℤ = Ideal.span {(p:ℤ)} := by
  obtain ⟨p,hp,he⟩ := under_nat_prime j.1
  letI : j.1.asIdeal.IsPrime := j.1.isPrime
  have hpos : 0<j.1.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ _
  refine ⟨p,j.1.asIdeal.inertiaDeg ℤ*(j.2+1),hp,
    mul_ne_zero hpos.ne' (Nat.succ_ne_zero _),?_,he⟩
  rw [ppNorm,norm_above_rational_prime j.1 he,pow_mul]

theorem mangoldtCoeff_le_two_vonMangoldt (n : ℕ) :
    mangoldtCoeff n≤2*ArithmeticFunction.vonMangoldt n := by
  let T := {j : PP // ppNorm j=n}
  rcases isEmpty_or_nonempty T with hEmpty | ⟨j0⟩
  · letI : IsEmpty T := hEmpty
    change (∑' j : T, ppLog j.1) ≤ _
    rw [tsum_empty]
    exact mul_nonneg (by norm_num) (ArithmeticFunction.vonMangoldt_nonneg)
  obtain ⟨jj⟩ := j0
  obtain ⟨p,k,hp,hk,hpow,hup⟩ := ppNorm_primePower jj.1
  have hn : n = p^k := jj.2.symm.trans hpow
  let q : Ideal ℤ := Ideal.span {(p:ℤ)}
  let U := IsDedekindDomain.primesOverFinset q (𝓞 K)
  have hq0 : q≠⊥ := by simp [q,hp.ne_zero]
  have hqprime : q.IsPrime := (Ideal.span_singleton_prime (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  letI : q.IsMaximal := hqprime.isMaximal hq0
  have hunder (j : T) : j.1.1.asIdeal.under ℤ = q := by
    obtain ⟨p',k',hp',hk',hpow',hu'⟩ := ppNorm_primePower j.1
    have hpn : p'∣n := j.2 ▸ (hpow' ▸ dvd_pow_self p' hk')
    have he : p'=p := (Nat.prime_dvd_prime_iff_eq hp' hp).mp
      (hp'.dvd_of_dvd_pow (hn ▸ hpn))
    simpa [he,q] using hu'
  let φ (j : T) : Ideal (𝓞 K) := j.1.1.asIdeal
  have hφ (j : T) : φ j∈U := (IsDedekindDomain.mem_primesOverFinset_iff hq0 _).mpr
    ⟨j.1.1.isPrime,⟨(hunder j).symm⟩⟩
  have hInj : Function.Injective φ := by
    intro i j he
    have hP : i.1.1=j.1.1 := IsDedekindDomain.HeightOneSpectrum.ext he
    have hN : 2 ≤ Ideal.absNorm j.1.1.asIdeal := by
      have h := N_ge_two j.1.1
      change (2:ℝ) ≤ (Ideal.absNorm j.1.1.asIdeal:ℝ) at h
      exact_mod_cast h
    have hpp : (Ideal.absNorm j.1.1.asIdeal)^(i.1.2+1) =
        (Ideal.absNorm j.1.1.asIdeal)^(j.1.2+1) := by
      have hh := i.2.trans j.2.symm
      change (Ideal.absNorm i.1.1.asIdeal)^(i.1.2+1) =
        (Ideal.absNorm j.1.1.asIdeal)^(j.1.2+1) at hh
      rwa [hP] at hh
    have hK := Nat.pow_right_injective hN hpp
    apply Subtype.ext
    exact Sigma.ext hP (heq_of_eq (Nat.add_right_cancel hK))
  let E : T ↪ {P // P∈U} := ⟨fun j => ⟨φ j,hφ j⟩,fun _ _ h => hInj (congrArg Subtype.val h)⟩
  letI : Finite T := Finite.of_injective E E.injective
  letI : Fintype T := Fintype.ofFinite _
  let W (P : Ideal (𝓞 K)) : ℝ := (P.inertiaDeg ℤ:ℝ)*Real.log p
  have hweight (j : T) : ppLog j.1 = W (φ j) := by
    change Real.log (Ideal.absNorm j.1.1.asIdeal : ℝ) = _
    rw [norm_above_rational_prime j.1.1 (hunder j),Nat.cast_pow,Real.log_pow]
  have hW (P : Ideal (𝓞 K)) : 0≤W P := by
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  have hsum : mangoldtCoeff n ≤ ∑ P ∈ U,W P := by
    change (∑' j : T, ppLog j.1) ≤ _
    rw [tsum_fintype]
    simp_rw [hweight]
    rw [← Finset.sum_image hInj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by
      intro P hP
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hP
      exact hφ j) (fun P _ _ => hW P)
  refine hsum.trans ?_
  unfold W
  rw [← Finset.sum_mul,hn,ArithmeticFunction.vonMangoldt_apply_pow hk,
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  have htwo : (∑ P ∈ U,(P.inertiaDeg ℤ:ℝ)) ≤ 2 := by
    exact_mod_cast sum_inertiaDeg_le_two p hp
  exact mul_le_mul_of_nonneg_right htwo (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

theorem mangoldtCoeff_sum_range_le (n : ℕ) :
    ∑ i ∈ Finset.range n,mangoldtCoeff i ≤ (2*(Real.log 4+4))*n := by
  have h := Finset.sum_le_sum (s:=Finset.range n) (fun i _ => mangoldtCoeff_le_two_vonMangoldt i)
  apply h.trans
  rw [← Finset.mul_sum]
  have hsub : Finset.range n ⊆ Finset.Icc 0 n := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_range.mp hi).le⟩
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg (n:=i))
  have hc : ∑ i ∈ Finset.Icc 0 n,ArithmeticFunction.vonMangoldt i ≤ (Real.log 4+4)*n := by
    rw [← Finset.insert_left_Ioc (Nat.zero_le n),Finset.sum_insert (by simp)]
    simp only [ArithmeticFunction.map_zero,zero_add]
    simpa [Chebyshev.psi] using Chebyshev.psi_le_const_mul_self (x:=(n:ℝ)) (Nat.cast_nonneg n)
  exact (mul_le_mul_of_nonneg_left (hh.trans hc) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end
end Zsqrt3Chen.HinzPrimeNormArithmetic

end
