import Mathlib
import Conjectures.Goldbach.AgfPolyPalindromicEvenDegreeBinaryTheorem.Eisenstein
open Polynomial
noncomputable section
namespace SesameMirror

lemma parameters (b : ℤ) : ∃ a c p q u v : ℤ,
    a+c = b ∧ a ≠ 0 ∧ c ≠ 0 ∧ Prime p ∧ Prime q ∧ IsCoprime p a ∧ IsCoprime q c ∧
    a ∣ u ∧ c ∣ v ∧ p^2*u + q^2*v = 1 := by
  obtain ⟨a,c,he,h1,hc⟩ : ∃ a c : ℤ, a+c = b ∧ IsUnit a ∧ c ≠ 0 := by
    by_cases hb : b = 1
    · exact ⟨-1,2, by omega, by simp, by norm_num⟩
    · exact ⟨1,b-1,by omega,isUnit_one,by omega⟩
  obtain ⟨q,hq,hQ⟩ := Nat.exists_infinite_primes (c.natAbs+1)
  obtain ⟨p,hp,hP⟩ := Nat.exists_infinite_primes (q+1)
  have hpc : IsCoprime (p:ℤ) c := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact hP.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hc) (by omega))
  have hqc : IsCoprime (q:ℤ) c := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact hQ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hc) (by omega))
  have hpq : IsCoprime (p:ℤ) (q:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.coprime_primes hP hQ).mpr (by omega)
  have hpa : IsCoprime (p:ℤ) a := by
    rw [Int.isCoprime_iff_nat_coprime,Int.isUnit_iff_natAbs_eq.mp h1];simp
  obtain ⟨u,v,huv⟩ : IsCoprime ((p:ℤ)^2) ((q:ℤ)^2*c) := hpq.pow.mul_right hpc.pow_left
  refine ⟨a,c,p,q,u,c*v, he,h1.ne_zero,hc,Int.prime_iff_natAbs_prime.mpr (by simpa using hP),
    Int.prime_iff_natAbs_prime.mpr (by simpa using hQ),hpa,hqc,h1.dvd, dvd_mul_right _ _,?_⟩
  linear_combination huv

lemma decompose (k : ℕ) (hk : 1 ≤ k) (f : ℤ[X])
    (hf : f.natDegree ≤ 2 * k) (hs : mirror k f) :
    ∃ g h : ℤ[X], g.natDegree = 2*k ∧ h.natDegree = 2*k ∧ mirror k g ∧ mirror k h ∧
      Irreducible g ∧ Irreducible h ∧ g + h = f := by
  obtain ⟨a,c,p,q,u,v,e,ha,hc,hp,hq,hpa,hqc,hu,hv,huv⟩ := parameters (f.coeff (2*k))
  let R := f - (F k a p + F k c q)
  have d : R.natDegree ≤ 2*k :=
    (natDegree_sub_le _ _).trans (max_le hf
      (natDegree_add_le_of_degree_le (nF _ _ _) (nF _ _ _)))
  have t : R.coeff (2*k) = 0 := by
    unfold R
    rw [coeff_sub,coeff_add,lF hk,lF hk,e,sub_self]
  have s : mirror k R := hs.sub ((symmF _ _ _).add (symmF _ _ _))
  obtain ⟨ng,ig⟩ := mirror_irr hk ha hp hpa hu d t
  obtain ⟨nh,ih⟩ := mirror_irr hk hc hq hqc hv d t
  refine ⟨_,_,ng,nh,(symmF _ _ _).add (s.scale _),(symmF _ _ _).add (s.scale _),ig,ih,?_⟩
  unfold lift
  rw [add_add_add_comm, ← add_mul, ← map_add,huv,map_one,one_mul]
  unfold R
  abel
end SesameMirror
