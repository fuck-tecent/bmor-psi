import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part010
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part008
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part007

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
namespace GoldbachDot.HinzGoldenEuler
open HinzVaughan HinzMitsuiModes HinzMitsuiNormGrouping
open scoped Classical NumberField
noncomputable section

set_option maxHeartbeats 800000 in
abbrev K := QuadraticAlgebra ℚ 1 1
set_option maxHeartbeats 800000 in
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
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
theorem goldenAngularEuler_hasProd {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (z : ℂ) (hz : 1<z.re) :
    HasProd (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
        (1 - idealMode ht hn hr k (toGoldenIdeals P.asIdeal) *
          (Ideal.absNorm P.asIdeal : ℂ)^(-z))⁻¹)
      (∑' J : Ideal GI, idealMode ht hn hr k J * (Ideal.absNorm J : ℂ)^(-z)) := by
  let w := fun J : Ideal (𝓞 K) => idealMode ht hn hr k (toGoldenIdeals J)
  have hw : ∀ I J, w (I*J) = w I * w J := by
    intro I J
    change idealMode ht hn hr k ((I*J).map ringTransport.symm.toRingHom) = _
    rw [Ideal.map_mul, idealMode_mul]
    rfl
  have ht' : w ⊤ = 1 := by
    change idealMode ht hn hr k ((⊤ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom) = 1
    rw [Ideal.map_top,idealMode_one]
  have hb : w ⊥ = 0 := by
    change idealMode ht hn hr k ((⊥ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom) = 0
    rw [Ideal.map_bot]
    simp [idealMode]
  have hnorm : ∀ I, ‖w I‖ ≤ 1 := by
    intro I
    by_cases hi : toGoldenIdeals I = ⊥
    · simp [w,hi,idealMode]
    · exact (idealMode_norm ht hn hr k _ hi).le
  have hp := DedekindZetaZeroFree.AbelianQuotient.weightedIdealEulerProduct_hasProd K w hw ht' hb hnorm z hz
  have he : (∑' I : Ideal (𝓞 K), w I * (Ideal.absNorm I : ℂ)^(-z)) =
      ∑' J : Ideal GI, idealMode ht hn hr k J * (Ideal.absNorm J : ℂ)^(-z) := by
    rw [← toGoldenIdeals.tsum_eq]
    simp [w,transport_absNorm]
  exact he ▸ hp

set_option maxHeartbeats 800000 in
theorem goldenAngular_summable {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (z : ℂ) (hz : 1<z.re) :
    Summable fun J : Ideal GI => ‖idealMode ht hn hr k J * (Ideal.absNorm J : ℂ)^(-z)‖ := by
  let w := fun J : Ideal (𝓞 K) => idealMode ht hn hr k (toGoldenIdeals J)
  have hw : ∀ I J, w (I*J) = w I * w J := by
    intro I J
    change idealMode ht hn hr k ((I*J).map ringTransport.symm.toRingHom) = _
    rw [Ideal.map_mul, idealMode_mul]
    rfl
  have ht' : w ⊤ = 1 := by
    change idealMode ht hn hr k ((⊤ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom) = 1
    rw [Ideal.map_top,idealMode_one]
  have hb : w ⊥ = 0 := by
    change idealMode ht hn hr k ((⊥ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom) = 0
    rw [Ideal.map_bot]
    simp [idealMode]
  have hnorm : ∀ I, ‖w I‖ ≤ 1 := by
    intro I
    by_cases hi : toGoldenIdeals I = ⊥
    · simp [w,hi,idealMode]
    · exact (idealMode_norm ht hn hr k _ hi).le
  apply toGoldenIdeals.summable_iff.mp
  change Summable (fun J : Ideal (𝓞 K) => ‖w J * (Ideal.absNorm (toGoldenIdeals J) : ℂ)^(-z)‖)
  simpa only [transport_absNorm] using
    (DedekindZetaZeroFree.AbelianQuotient.weightedIdealSummability K w hw ht' hb hnorm z hz)

set_option maxHeartbeats 800000 in
theorem angularCoeff_tsum_eq {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (z : ℂ) (hz : 1<z.re) :
    (∑' J : Ideal GI, idealMode ht hn hr k J * (Ideal.absNorm J : ℂ)^(-z)) =
      LSeries (angularCoeff ht hn hr k) z := by
  let N := Ideal.absNorm (S := GI)
  let e := Equiv.sigmaFiberEquiv N
  let q (J : Ideal GI) := idealMode ht hn hr k J * (Ideal.absNorm J : ℂ)^(-z)
  have hsum : Summable q := (goldenAngular_summable ht hn hr k z hz).of_norm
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
      simp [q,hj,idealMode]
    simp [hzero]
  · rw [LSeries.term_of_ne_zero hn0]
    have hN : (↑n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hh (J : {J : Ideal GI // N J = n}) :
        q J.1 = idealMode ht hn hr k J.1 * (n:ℂ)^(-z) := by
      dsimp [q]
      rw [show Ideal.absNorm J.1 = n from J.2]
    simp_rw [hh]
    rw [tsum_mul_right, angularCoeff]
    have he : (∑' J : {J : Ideal GI // N J = n}, idealMode ht hn hr k J.1) =
        ∑ J ∈ normFiber n, idealMode ht hn hr k J := by
      have hf : ∀ J : Ideal GI, N J = n ↔ J ∈ normFiber n := by
        intro J
        rw [mem_normFiber]
        refine ⟨fun h => ⟨?_, h⟩, And.right⟩
        intro hj
        exact hn0 (h.symm.trans (by simp [N,hj]))
      let E : {J : Ideal GI // N J = n} ≃ {J // J ∈ normFiber n} :=
        Equiv.subtypeEquivRight hf
      calc
        _ = ∑' J : {J // J ∈ normFiber n}, idealMode ht hn hr k J.1 :=
            E.tsum_eq (fun J : {J // J ∈ normFiber n} => idealMode ht hn hr k J.1)
        _ = _ := by
          rw [tsum_fintype]
          change (∑ J ∈ (normFiber n).attach, idealMode ht hn hr k J.1) = _
          exact Finset.sum_attach _ _
    rw [he, div_eq_mul_inv, Complex.cpow_neg]

set_option maxHeartbeats 800000 in
theorem angularContinuation_hasProd {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (hk : k≠0) (z : ℂ) (hz : 1<z.re) :
    HasProd (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
        (1 - idealMode ht hn hr k (toGoldenIdeals P.asIdeal) *
          (Ideal.absNorm P.asIdeal : ℂ)^(-z))⁻¹)
      (HinzAbelContinuation.continued (HinzMitsuiNormGrouping.centeredCoeff ht hn hr k) z) := by
  rw [HinzMitsuiAngularSeries.nonzero_mode_agrees ht hn hr k hk hz, ← angularCoeff_tsum_eq ht hn hr k z hz]
  exact goldenAngularEuler_hasProd ht hn hr k z hz

end
end GoldbachDot.HinzGoldenEuler

end

section
namespace GoldbachDot.HinzMitsuiGridArea
open HinzMitsuiSectorDiscrepancy HinzMitsuiSectorFibers HinzMitsuiSectorArea
open Set MeasureTheory
open scoped Classical BigOperators Interval

theorem antitone_offset_integral_sum (f : ℝ→ℝ) (hf : Continuous f)
    (hm : AntitoneOn f (Ici 0)) {u : ℝ} (hu : u∈Icc 0 1) (N : ℕ) :
    |(∑ i∈Finset.range N,f ((i:ℝ)+u))-(∫ t in 0..(N:ℝ), f t)|≤2*(f 0-f N) := by
  have h₁ (i : ℕ) : f ((i:ℝ)+u)≤f i :=
    hm (mem_Ici.mpr (Nat.cast_nonneg _)) (mem_Ici.mpr (add_nonneg (Nat.cast_nonneg _) hu.1))
      (by linarith [hu.1])
  have h₂ (i : ℕ) : f ((i+1:ℕ):ℝ)≤f ((i:ℝ)+u) :=
    hm (mem_Ici.mpr (add_nonneg (Nat.cast_nonneg _) hu.1)) (mem_Ici.mpr (Nat.cast_nonneg _))
      (by push_cast; linarith [hu.2])
  have ht : (∑ i∈Finset.range N,f ((i:ℝ))) - (∑ i∈Finset.range N,f ((i+1:ℕ):ℝ))=f 0-f N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      linarith
  have hdist : |(∑ i∈Finset.range N,f ((i:ℝ)+u))-(∑ i∈Finset.range N,f i)|≤f 0-f N := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Finset.sum_le_sum fun i _=>h₁ i))]
    linarith [Finset.sum_le_sum (s:=Finset.range N) (fun i _=>h₂ i)]
  have hOld := antitone_integral_sum f hf hm N
  rw [show (∑ i∈Finset.range N,f ((i:ℝ)+u))-(∫ t in 0..(N:ℝ), f t)=
    ((∑ i∈Finset.range N,f ((i:ℝ)+u))-(∑ i∈Finset.range N,f i))+
    ((∑ i∈Finset.range N,f i)-(∫ t in 0..(N:ℝ), f t)) by ring]
  exact (abs_add_le _ _).trans (by linarith)

noncomputable def gridRow (Y C d m s a₀ b₀ : ℝ) (j : ℕ) : Finset ℤ :=
  let b := b₀+m*(j:ℝ)
  countFiber (d*b/(C*m)) (sliceTop Y (d*b)/m) ((a₀+s*b)/m)

theorem gridRow_mem {Y C d m s a₀ b₀ : ℝ} (hm : 0<m) {j : ℕ} {l : ℤ} :
    l∈gridRow Y C d m s a₀ b₀ j ↔
    let b := b₀+m*(j:ℝ)
    d*b/C<a₀+m*(l:ℝ)+s*b ∧ a₀+m*(l:ℝ)+s*b≤sliceTop Y (d*b) := by
  let b := b₀+m*(j:ℝ)
  change _ ↔ d*b/C<a₀+m*(l:ℝ)+s*b ∧ a₀+m*(l:ℝ)+s*b≤sliceTop Y (d*b)
  rw [gridRow,mem_countFiber]
  change d*b/(C*m)<(l:ℝ)+(a₀+s*b)/m ∧ (l:ℝ)+(a₀+s*b)/m≤sliceTop Y (d*b)/m ↔ _
  have hh : (l:ℝ)+(a₀+s*b)/m=(a₀+m*(l:ℝ)+s*b)/m := by field_simp; ring
  rw [hh,← div_div,div_lt_div_iff_of_pos_right hm,div_le_div_iff_of_pos_right hm]

 

theorem grid_area_discrepancy {Y d T m s a₀ b₀ : ℝ} (hY : 0<Y) (hd : 0<d) (hT : 0<T)
    (hm : 0<m) (hb₀ : b₀∈Icc 0 m) (N : ℕ)
    (hN : (Real.exp (2*T)-1)*Real.sqrt Y≤d*(m*N)) :
    |(∑ j∈Finset.range N, ((gridRow Y (Real.exp (2*T)-1) d m s a₀ b₀ j).card : ℝ)) -
      Y*T/(d*m^2)|≤(N:ℝ)+2*Real.sqrt Y/m := by
  let C := Real.exp (2*T)-1
  let f (b : ℝ) := max 0 (rawLength Y C (d*b))
  let g (t : ℝ) := f (m*t)/m
  have hC : 0<C := by
    have h := Real.exp_lt_exp.mpr (by linarith : 0<2*T)
    simpa [C,sub_pos,Real.exp_zero] using h
  have hf : Continuous f := by unfold f rawLength sliceTop; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hmg : AntitoneOn g (Ici 0) := by
    intro x hx y hy hxy
    apply div_le_div_of_nonneg_right _ hm.le
    exact sliceLength_antitone hY.le hC
      (mem_Ici.mpr (mul_nonneg hd.le (mul_nonneg hm.le hx)))
      (mem_Ici.mpr (mul_nonneg hd.le (mul_nonneg hm.le hy)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy hm.le) hd.le)
  have hg0 : g 0=Real.sqrt Y/m := by simp [g,f,rawLength,sliceTop,Real.sqrt_nonneg]
  have hp : 0≤g N := div_nonneg (le_max_left _ _) hm.le
  have hoff : b₀/m∈Icc 0 1 :=
    ⟨div_nonneg hb₀.1 hm.le,(div_le_one hm).mpr hb₀.2⟩
  have hErr := antitone_offset_integral_sum g hg hmg hoff N
  have hG : (∫ t in 0..(N:ℝ),g t)=Y*T/(d*m^2) := by
    have hbase : (∫ x in 0..m*(N:ℝ),f x)=Y*T/d := integral_slice_area hY hd hT hN
    simp only [g,div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_mul_left f hm.ne',mul_zero,hbase]
    simp only [smul_eq_mul]
    field_simp
  rw [hG,hg0] at hErr
  let F (j : ℕ) := ((gridRow Y C d m s a₀ b₀ j).card:ℝ)
  let G (j : ℕ) := g ((j:ℝ)+b₀/m)
  have hRow (j : ℕ) : |F j-G j|≤1 := by
    let b := b₀+m*(j:ℝ)
    have he : m*((j:ℝ)+b₀/m)=b := by dsimp [b]; field_simp; ring
    have hDiv (x : ℝ) : max 0 (x/m)=(max 0 x)/m := by
      by_cases hx : 0≤x
      · rw [max_eq_right (div_nonneg hx hm.le),max_eq_right hx]
      · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hm.le),
          max_eq_left (le_of_not_ge hx),zero_div]
    change |F j - f (m*((j:ℝ)+b₀/m))/m|≤1
    rw [he,show f b/m=max 0 (sliceTop Y (d*b)/m-d*b/(C*m)) by
      rw [←div_div,←sub_div,hDiv]; rfl]
    exact countFiber_err _ _ _
  change |(∑ j∈Finset.range N,F j)-_|≤_
  have hRows : |(∑ j∈Finset.range N,F j)-(∑ j∈Finset.range N,G j)|≤(N:ℝ) := by
    rw [←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j∈Finset.range N,|F j-G j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j∈Finset.range N,(1:ℝ) := Finset.sum_le_sum (fun j _=>hRow j)
      _ = _ := by simp
  rw [show (∑ j∈Finset.range N,F j)-Y*T/(d*m^2) =
    ((∑ j∈Finset.range N,F j)-(∑ j∈Finset.range N,G j))+
    ((∑ j∈Finset.range N,G j)-Y*T/(d*m^2)) by ring]
  have hh := (hRows : |(∑ j∈Finset.range N,F j)-(∑ j∈Finset.range N,G j)|≤(N:ℝ))
  change |(∑ i∈Finset.range N,G i)-Y*T/(d*m^2)|≤2*(Real.sqrt Y/m-g N) at hErr
  have hhE := hErr.trans (show 2*(Real.sqrt Y/m-g N)≤2*Real.sqrt Y/m from by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hp) (by norm_num))
  exact (abs_add_le _ _).trans (add_le_add hRows hhE)

end GoldbachDot.HinzMitsuiGridArea

end
