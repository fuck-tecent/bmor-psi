import Conjectures.Goldbach.Anon16Fermat5p11.Part029
import Conjectures.Goldbach.Anon16Fermat5p11.Part063
import Conjectures.Goldbach.Anon16Fermat5p11.Part010

namespace F511Good
open NumberField Polynomial IsDedekindDomain Fermat511.NormCert
open scoped NumberField
noncomputable section

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem c11_parity_except_five (hf : F = X^11-C (-(5^11/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (5:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  by_cases h : (110:𝓞 K) ∈ v.asIdeal
  · have hm : F.Monic := by rw [hf]; monicity!
    have hd : Module.finrank ℚ K = 11 := by
      have hdeg : F.natDegree = 11 := by rw [hf,natDegree_X_pow_sub_C]
      exact (AdjoinRoot.powerBasis hm.ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim hm.ne_zero).trans hdeg)
    have hn := F511Norm.signed_norm_square hm ha hp
    have hβ := twist_to_pure (twist_equality hf)
    let b : 𝓞 K := ⟨_,integral_generator hβ⟩
    have hb : b^11 = 2 := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
      exact hβ
    rw [show (110:𝓞 K) = 2*(5*11) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · have h2a : Associated (b^11) (↑(2:ℕ):𝓞 K) := by rw [hb,Nat.cast_ofNat]
      exact (witness_uniformizer hd (by decide : Nat.Prime 2) h2a).parity v h2 _ hn
    rcases v.isPrime.mem_or_mem hrest with h5|h11
    · exact (hv h5).elim
    · exact (witness_uniformizer hd (by decide : Nat.Prime 11)
        (uniformizer_eleven hb)).parity v h11 _ hn
  · exact c11_good hf ha hp v h
end
end F511Good
