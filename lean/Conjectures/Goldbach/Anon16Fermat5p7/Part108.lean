import Conjectures.Goldbach.Anon16Fermat5p7.Part107

namespace F57Profile
open Polynomial F57BoundedPole
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
variable {φ : R →+* S} {k n m i : ℕ} {f g : R[X]}

def depth (k m : ℕ) : ℕ := if m=0 then k else min k (1+multiplicity 2 m)

theorem depth_pos (hk : 0<k) (m : ℕ) : 0 < depth k m := by
  unfold depth;split <;> omega

theorem depth_le (k m : ℕ) : depth k m ≤ k := by
  unfold depth;split <;> omega

def seedA (t : R[X]) := t+t^2+t^5
def seedB (t : R[X]) := 1+t+t^2

def baseNorm (R : Type*) [CommRing R] : R[X] :=
  normPoly (X^7+5^6) 125 (seedA (X-5)) (seedB (X-5))

def seedHigh (t : R[X]) : R[X] := -23438 - 74250*t^1 - 141469*t^2 - 167250*t^3 - 139406*t^4 - 78913*t^5 - 30927*t^6 - 8099*t^7 - 1383*t^8 - 150*t^9 - 9*t^10

def seedOdd (t : R[X]) : R[X] := 1+t^2+t^3+t^5+t^7+t^9

theorem base_expansion :
    baseNorm R = -((X-5)^11) + 2*(seedOdd (X-5)+2*seedHigh (X-5)) := by
  unfold baseNorm normPoly seedA seedB seedOdd seedHigh
  ring

section
variable [IsDomain S]

theorem odd_degree (t : S[X]) (ht : t.natDegree = 1) : (seedOdd t).natDegree = 9 := by
  have h7 : (1+t^2+t^3+t^5+t^7).natDegree ≤ 7 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · apply natDegree_add_le_of_degree_le
          · simp
          · rw [natDegree_pow,ht];decide
        · rw [natDegree_pow,ht];decide
      · rw [natDegree_pow,ht];decide
    · rw [natDegree_pow,ht]
  unfold seedOdd
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_pow,ht];omega),
    natDegree_pow,ht]

theorem base_perturb (φ : R →+* S) (ht : (2:S)=0) :
    Perturb φ 1 11 2 (baseNorm R) (-((X-5)^11)) := by
  refine ⟨seedOdd (X-5)+2*seedHigh (X-5), by rw [pow_one];exact base_expansion,?_⟩
  have hd : (X-(5:S[X])).natDegree = 1 := by
    rw [← map_ofNat (C:S →+* S[X]) 5,natDegree_X_sub_C]
  have he : (seedOdd (X-5:R[X])+2*seedHigh (X-5)).map φ = seedOdd (X-5:S[X]) := by
    simp only [seedOdd,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_ofNat,
      two_poly ht,zero_mul,add_zero]
  rw [he]
  have h9 := odd_degree _ hd
  exact ⟨ne_zero_of_natDegree_gt (show 0 < (seedOdd (X-5:S[X])).natDegree by omega),by omega⟩

theorem fullT (φ : R →+* S) : Full φ 1 (X-5) := by
  unfold Full
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_ofNat,
    ← map_ofNat (C:S →+* S[X]) 5,natDegree_X_sub_C]
  exact ⟨X_sub_C_ne_zero _,rfl⟩

theorem Full.neg (h : Full φ n g) : Full φ n (-g) := by
  unfold Full
  rw [Polynomial.map_neg,natDegree_neg]
  exact ⟨neg_ne_zero.mpr h.1,h.2⟩

theorem Perturb.neg (h : Perturb φ k n i f g) : Perturb φ k n i (-f) (-g) := by
  obtain ⟨e,he,hne,hd⟩ := h
  exact ⟨-e,by rw [he];ring,by rw [Polynomial.map_neg];exact neg_ne_zero.mpr hne,
    by rw [Polynomial.map_neg,natDegree_neg];exact hd⟩

theorem base_full (φ : R →+* S) : Full φ 11 (-((X-5)^11)) :=
  ((fullT φ).pow 11).neg

theorem base_power (φ : R →+* S) (ht : (2:S)=0) (hm : m ≠ 0) :
    Perturb φ (1 + multiplicity 2 m) (11*m) 2
      (baseNorm R ^ m) ((-((X-5)^11))^m) := by
  obtain ⟨r,hr,hodd⟩ := (FiniteMultiplicity.of_prime_left
    (Nat.prime_iff.mp Nat.prime_two) hm).exists_eq_pow_mul_and_not_dvd
  have ho : Odd r := Nat.not_even_iff_odd.mp (fun he => hodd (even_iff_two_dvd.mp he))
  have hp := (base_perturb φ ht).pow_two (base_full φ) (by decide) (by decide)
    (multiplicity 2 m)
  have hh := hp.odd_pow ((base_full φ).pow _) (by omega) ht ho
  rw [mul_assoc,← pow_mul,← pow_mul,← hr] at hh
  exact hh

theorem finite_perturb {x u : R} (hx : x=5+2^k*u) (hu : φ u ≠ 0) :
    Perturb φ k 1 1 (X-C x) (X-5) := by
  refine ⟨-C u,?_,?_,?_⟩
  · rw [hx,map_add,map_mul,map_pow,map_ofNat,map_ofNat];ring
  · rw [Polynomial.map_neg,Polynomial.map_C];exact neg_ne_zero.mpr (C_ne_zero.mpr hu)
  · rw [Polynomial.map_neg,Polynomial.map_C,natDegree_neg,natDegree_C]

end
end
end F57Profile
