import Conjectures.Goldbach.Anon16Fermat5p7.Part053
import Conjectures.Goldbach.Anon16Fermat5p7.Part098

namespace F57Residue
open NumberField Polynomial Fermat57.Septic Fermat57.Descent IsDedekindDomain
open scoped NumberField
local instance irrParity : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩

theorem c7_good {A Y : ℚ[X]} (hA : A.Monic) (hm : A ∣ Y^2 - (C 20*X^7+5))
    (v : HeightOneSpectrum O) (hv : (70:O) ∉ v.asIdeal) :
    ∃ z : K, v.valuation K (signed A) = v.valuation K z ^ 2 := by
  have hu (a : O) (ha : a ∣ 70) :
      v.valuation K (algebraMap O K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun hh => hv (v.asIdeal.mem_of_dvd ha hh))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨35,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨14,by ring⟩
  have h7 : v.valuation K 7 = 1 := by simpa only [map_ofNat] using hu 7 ⟨10,by ring⟩
  have h20 : v.valuation K 20 = 1 := by
    rw [show (20:K) = 2^2*5 by ring,map_mul,map_pow,h2,h5,one_pow,one_mul]
  have heq : theta^7 = -(1/4:K) := by linear_combination theta_eq/4
  have ht : v.valuation K theta = 1 := by
    have he : (v.valuation K theta)^7 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,h2,map_one,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K theta) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 7 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 7 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (20:K) * (X^7-C (theta^7)) - (Y.map ι)^2 := by
    have h0 : C (20:ℚ)*(X^7-C (-(1/4:ℚ))) = C 20*X^7+5 := by
      rw [mul_sub,← map_mul,show (20:ℚ)* -(1/4) = -5 by norm_num,map_neg,map_ofNat,sub_neg_eq_add,map_ofNat]
    rw [← h0] at hm
    have h' := Polynomial.map_dvd ι (dvd_sub_comm.mp hm)
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_C,map_neg,map_div₀,map_one,map_ofNat,map_ofNat] at h'
    rw [heq]
    exact h'
  obtain ⟨z,hz⟩ := Fermat57.Good.parity v h7 ht h20 (hA.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap,theta] at hz
  refine ⟨z,?_⟩
  rw [signed,mk,←AdjoinRoot.aeval_eq,show (-5:K)=5*(-1) by ring,mul_pow,mul_assoc,
    map_mul,map_pow,h5,one_pow,one_mul]
  exact hz

end F57Residue
