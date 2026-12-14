import Conjectures.Goldbach.Anon16Fermat5p7.Part108

namespace F57Profile
open Polynomial F57BoundedPole
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [CharZero R] [IsDomain S]
variable {φ : R →+* S} {k n m i : ℕ} {p q : R[X]}

theorem profile_sign (p : R[X]) (m : ℕ) {n : ℕ} (hn : Odd n) :
    C ((-1:R)^(n+11*m)) * (p^11*(X-5)^(11*m)) =
      (-(p^11)) * (-((X-5)^11))^m := by
  rw [map_pow,map_neg,map_one,pow_add,hn.neg_one_pow,pow_mul,pow_mul,
    (by decide : Odd 11).neg_one_pow,neg_eq_neg_one_mul ((X-5)^11),mul_pow]
  ring

theorem no_finite_top {x u : R} (φ : R →+* S) (ht : (2:S)=0) (hk : 0 < k)
    (hx : x=5+2^k*u) (hu : φ u ≠ 0) (m : ℕ) :
    ¬TopAgree (depth k (m+1)) (11+11*m) ((baseNorm R)^(m+1))
      (C ((-1:R)^(11+11*m)) * ((X-C x)^11*(X-5)^(11*m))) := by
  have hQ := ((finite_perturb hx hu).odd_pow (fullT φ) hk ht
    (show Odd 11 by decide)).neg.mul_right ((base_full φ).pow m)
  have hF := base_power φ ht (Nat.succ_ne_zero m)
  rw [Nat.mul_succ,add_comm (11*m),pow_succ' (-((X-5:R[X])^11))] at hF
  rw [profile_sign _ _ (by decide),depth,if_neg (Nat.succ_ne_zero m)]
  exact fun h => hQ.separate_min hF (by decide) (by decide) (by decide) ht h.symm

omit [IsDomain R] [CharZero R] in
theorem full_infinity (φ : R →+* S) : Full φ 7 (X^7+5^6) := by
  have h : ((X:S[X])^7+5^6).natDegree = 7 := by
    rw [← map_ofNat (C : S →+* S[X]) 5,← map_pow,
      natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow,natDegree_C];decide),
      natDegree_X_pow]
  unfold Full
  rw [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_pow,
    Polynomial.map_ofNat,Polynomial.map_X]
  exact ⟨ne_zero_of_natDegree_gt (show 0 < ((X:S[X])^7+5^6).natDegree by omega),h⟩

theorem no_infinite_top (φ : R →+* S) (ht : (2:S)=0) (hk : 0 < k)
    (hp : Perturb φ k 7 3 p (X^7+5^6)) (m : ℕ) :
    ¬TopAgree (depth k m) (77+11*m) ((-(X^7+5^6))^11 * baseNorm R^m)
      (C ((-1:R)^(77+11*m)) * (p^11*(X-5)^(11*m))) := by
  have hQ := (hp.odd_pow (full_infinity φ) hk ht
    (show Odd 11 by decide)).neg.mul_right ((base_full φ).pow m)
  rw [profile_sign _ _ (by decide),depth,(by decide : Odd 11).neg_pow]
  by_cases hm : m=0
  · rw [if_pos hm,hm,pow_zero]
    rw [hm,pow_zero] at hQ
    exact fun he => hQ.no_top (by decide) ht he.symm
  rw [if_neg hm]
  have hF := (base_power φ ht hm).mul_left (((full_infinity φ).pow 11).neg)
  exact fun h => hQ.separate_min hF (by decide) (by decide) (by decide) ht h.symm

end
end F57Profile
