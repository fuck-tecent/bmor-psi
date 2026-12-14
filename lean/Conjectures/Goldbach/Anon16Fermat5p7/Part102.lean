import Conjectures.Goldbach.Anon16Fermat5p7.Part100
import Conjectures.Goldbach.Anon16Fermat5p7.Part101

noncomputable section
namespace F57Residue
open NumberField Polynomial Fermat57.Septic Fermat57.Descent IsDedekindDomain
open scoped NumberField
local instance irrParityBad : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩

def cWitness2 : Fermat57.SinglePrime.Witness K 2 where
  prime := by decide
  t := beta
  norm := by
    have h : Algebra.norm ℤ beta = 2 := by simpa using linearNorm beta_eq Fermat57.Septic.degree 0
    rw [h];rfl
  support := by
    intro P hP h
    apply hP.isPrime.mem_of_pow_mem 7
    rw [beta_eq]
    exact h

def pi7 : O := beta^2 + beta + 1

theorem pi7_support (P : Ideal O) (hP : P.IsMaximal) (h : (7:O) ∈ P) : pi7 ∈ P := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ := Ideal.Quotient.field P
  have h7 : (7 : O ⧸ P) = 0 := by simpa only [map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr h
  let _ : CharP (O ⧸ P) 7 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr h7
  apply hP.isPrime.mem_of_pow_mem 7
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_pow,pi7,map_add,map_add,map_one,map_pow,add_pow_char,add_pow_char,one_pow,
    ← pow_mul,Nat.mul_comm 2 7,pow_mul,←map_pow,beta_eq,map_ofNat]
  linear_combination h7

theorem pi7_norm (v : HeightOneSpectrum O) (h7 : (7:O) ∈ v.asIdeal) :
    (Algebra.norm ℤ pi7).natAbs = 7 := by
  have hd : pi7 ∣ (↑(7:ℕ):O) := by
    refine ⟨beta^6+2*beta^5-3*beta^4+beta^3+2*beta^2-3*beta+1,?_⟩
    rw [Nat.cast_ofNat,pi7]
    linear_combination -(beta+3)*beta_eq
  have hr : pi7 ∣ beta - (↑(2:ℕ):O) := by
    refine ⟨-beta^5 + beta^4 - beta^2 + beta,?_⟩
    rw [Nat.cast_ofNat,pi7]
    linear_combination beta_eq
  have hx := map_dvd (Algebra.norm ℤ) hd
  have hy := map_dvd (Algebra.norm ℤ) hr
  rw [Algebra.norm_natCast, RingOfIntegers.rank, Fermat57.Septic.degree] at hx
  rw [linearNorm beta_eq Fermat57.Septic.degree] at hy
  have ha := Int.natAbs_dvd_natAbs.mpr hx
  rw [Int.natAbs_pow,Int.natAbs_natCast] at ha
  have hdiv : (Algebra.norm ℤ pi7).natAbs ∣ 7 :=
    Nat.dvd_gcd ha (Int.natAbs_dvd_natAbs.mpr hy)
  rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hdiv with ho|he
  · have hl := (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr
      (pi7_support _ (v.isPrime.isMaximal v.ne_bot) h7)
    rw [←Ideal.absNorm_span_singleton,Ideal.absNorm_eq_one_iff] at ho
    rw [ho] at hl
    exact (v.isPrime.ne_top (top_unique hl)).elim
  · exact he

def cWitness7 (v : HeightOneSpectrum O) (h : (7:O) ∈ v.asIdeal) :
    Fermat57.SinglePrime.Witness K 7 where
  prime := by decide
  t := pi7
  norm := pi7_norm v h
  support := pi7_support

theorem c7_parity_except_five {A Y : ℚ[X]} (hA : A.Monic) (_hd : A.natDegree ≤ 3)
    (hm : A ∣ Y^2 - (C 20*X^7+5)) (v : HeightOneSpectrum O) (hv : (5:O) ∉ v.asIdeal) :
    ∃ z : K, v.valuation K (signed A) = v.valuation K z ^ 2 := by
  have hn : IsSquare (Algebra.norm ℚ (signed A)) :=
    (isSquare_iff_exists_sq _).mpr ⟨_,signed_norm hA hm⟩
  by_cases h : (70:O) ∈ v.asIdeal
  · rw [show (70:O)=2*(5*7) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|h57
    · exact cWitness2.parity v h2 _ hn
    rcases v.isPrime.mem_or_mem h57 with h5|h7
    · exact False.elim (hv h5)
    · exact (cWitness7 v h7).parity v h7 _ hn
  · exact c7_good hA hm v h

end F57Residue
