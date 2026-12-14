import Conjectures.Goldbach.Anon16Fermat5p7.Part053
import Conjectures.Goldbach.Anon16Fermat5p7.Part019

namespace Fermat57.DSeptic
open NumberField Polynomial Fermat57.Descent IsDedekindDomain
open scoped NumberField
local instance dprimeParity : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

theorem mumford_good {A B : ℚ[X]} (hm : A.Monic) (hdiv : A ∣ septic (5^9) - B^2)
    (v : HeightOneSpectrum (𝓞 D7Field)) (hv : (70 : 𝓞 D7Field) ∉ v.asIdeal) :
    ∃ z : D7Field, v.valuation D7Field ((-1:D7Field)^A.natDegree *
      AdjoinRoot.mk (septic (5^9)) A) = v.valuation D7Field z ^ 2 := by
  have hu (a : 𝓞 D7Field) (ha : a ∣ 70) :
      v.valuation D7Field (algebraMap (𝓞 D7Field) D7Field a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun hh => hv (v.asIdeal.mem_of_dvd ha hh))
  have h2 : v.valuation D7Field 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨35,by ring⟩
  have h5 : v.valuation D7Field 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨14,by ring⟩
  have h7 : v.valuation D7Field 7 = 1 := by simpa only [map_ofNat] using hu 7 ⟨10,by ring⟩
  have ht : v.valuation D7Field u = 1 := by
    have he : (v.valuation D7Field u)^7 = 1 := by
      rw [←map_pow,u_eq,(v.valuation D7Field).map_neg,(v.valuation D7Field).map_div,
        show (4:D7Field) = 2^2 by ring,map_pow,map_pow,h2,h5,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation D7Field u) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 7 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 7 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ D7Field
  have h : A.map ι ∣ C (1:D7Field) * (X^7-C (u^7)) - (B.map ι)^2 := by
    change A ∣ X^7-C (-(5^9/4)) - B^2 at hdiv
    have h' := Polynomial.map_dvd ι hdiv
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,
      map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [u_eq,map_one,one_mul]
    exact h'
  have h' := Good.parity v h7 ht (map_one (v.valuation D7Field)) (hm.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap,u] at h'
  rw [←AdjoinRoot.aeval_eq]
  exact h'

end Fermat57.DSeptic
