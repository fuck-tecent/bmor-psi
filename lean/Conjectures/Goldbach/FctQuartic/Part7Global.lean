import Conjectures.Goldbach.FctQuartic.Part7Field
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof.DyadicFive.Halving
open NumberField DyadicFive.Field
noncomputable section

theorem an : a ≠ 0 := by
  intro h
  have := a_relation
  simp [h] at this

theorem primeNorm {x : 𝓞 K} (h : (Algebra.norm ℤ x).natAbs.Prime) : Prime x := by
  have hx : x ≠ 0 := by rintro rfl; norm_num at h
  apply (Ideal.span_singleton_prime hx).mp
  apply Ideal.isPrime_of_irreducible_absNorm
  rw [Ideal.absNorm_span_singleton]
  exact h.prime.irreducible

theorem primeA : Prime A := primeNorm (by rw [norm_two]; decide)

theorem reduced (x : K) : ∃ m n : 𝓞 K, (algebraMap (𝓞 K) K n) ≠ 0 ∧ IsCoprime m n ∧ x*algebraMap (𝓞 K) K n=algebraMap (𝓞 K) K m := by
  let := quintic_pid
  refine ⟨IsFractionRing.num (𝓞 K) x,IsFractionRing.den (𝓞 K) x,?_,
    (IsFractionRing.num_den_reduced (𝓞 K) x).isCoprime,?_⟩
  · exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (IsFractionRing.den (𝓞 K) x).property
  · exact IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl

private theorem integralSq {x : 𝓞 K} {y : K} (h : (algebraMap (𝓞 K) K x)=y^2) : ∃ z : 𝓞 K, x=z^2 := by
  have hi : IsIntegral (𝓞 K) y := IsIntegral.of_pow (n:=2) (by decide)
    (by rw [← h]; exact isIntegral_algebraMap)
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨z, RingOfIntegers.coe_injective (by rw [map_pow]; exact h)⟩

-- The only bad prime of the two square class maps is the one over five.
private theorem bad {k : 𝓞 K} (hk : k ∣ 5) :
    ∃ (u : 𝓞 K) (z : K), IsUnit u ∧ ((algebraMap (𝓞 K) K k)=(algebraMap (𝓞 K) K u)*z^2 ∨ (algebraMap (𝓞 K) K k)=5*(algebraMap (𝓞 K) K u)*z^2) := by
  let p := A^2+1
  let v := 2*A^4+2*A^3+A^2+4*A+1
  have hv : IsUnit v := IsUnit.of_mul_eq_one (3*A^4+4*A^3-A^2-6*A-3) (by
    unfold v
    linear_combination (6*A^3+14*A^2+9*A+2)*A_relation)
  have he : p^5=5*v := by
    unfold p v
    linear_combination (A^5+5*A^3+10*A+2)*A_relation
  have hp : Prime p := primeNorm (by unfold p; rw [norm_five]; decide)
  obtain ⟨i,_,h⟩ := (dvd_prime_pow hp 5).mp (show k ∣ p^5 by rw [he]; exact dvd_mul_of_dvd_left hk _)
  obtain ⟨w,hw⟩ := h.symm
  rcases Nat.even_or_odd i with ⟨j,hj⟩|⟨j,hj⟩
  · refine ⟨w,(algebraMap (𝓞 K) K p)^j,w.isUnit,.inl ?_⟩
    rw [← hw,hj,map_mul,map_pow,pow_add]; ring
  · have hp0 : (algebraMap (𝓞 K) K p) ≠ 0 := fun h => hp.ne_zero (RingOfIntegers.coe_injective (by rw [map_zero]; exact h))
    refine ⟨v*w,(algebraMap (𝓞 K) K p)^j/(algebraMap (𝓞 K) K p)^2,hv.mul w.isUnit,.inr ?_⟩
    have he' := congrArg (algebraMap (𝓞 K) K) he
    rw [map_pow,map_mul,map_ofNat] at he'
    rw [←hw,hj,map_mul,map_pow,map_mul,←mul_assoc 5,←he']
    field_simp
    rw [pow_succ _ (2*j),pow_mul _ 2 j]
    ring

def Class (g : K) : Prop :=
  ∃ (u : 𝓞 K) (z : K), IsUnit u ∧ (g=(algebraMap (𝓞 K) K u)*z^2 ∨ g=5*(algebraMap (𝓞 K) K u)*z^2)

theorem globalClass {u g : K} {b d : 𝓞 K} (hd : IsUnit d)
    (hg : g = 1+(algebraMap (𝓞 K) K b)*u+5*(algebraMap (𝓞 K) K d)^2*u^2) (hu : u ≠ 0) (_hn : g ≠ 0)
    (hs : ∃ y : K, y^2=u*g) : Class g := by
  let := quintic_pid
  obtain ⟨y,hy⟩ := hs
  obtain ⟨m,n,hn0,hc,hm⟩ := reduced u
  let G := n^2+b*m*n+5*d^2*m^2
  have hG : (algebraMap (𝓞 K) K G)=g*(algebraMap (𝓞 K) K n)^2 := by
    unfold G
    simp only [map_add,map_pow,map_mul,map_ofNat]
    rw [hg,←hm]; ring
  have hprod : (algebraMap (𝓞 K) K (G*(m*n)))=(y*(algebraMap (𝓞 K) K n)^2)^2 := by
    rw [map_mul,map_mul,hG,← hm,mul_pow,hy]; ring
  have hmn : m*n ≠ 0 := by
    have hh : (algebraMap (𝓞 K) K (m*n)) ≠ 0 := by rw [map_mul,←hm]; exact mul_ne_zero (mul_ne_zero hu hn0) hn0
    intro hz; simp [hz] at hh
  obtain ⟨r,s,k,hrs,hkr,hks⟩ := UniqueFactorizationMonoid.exists_reduced_factors' G (m*n) hmn
  have hk0 : k ≠ 0 := by intro h; apply hmn; rw [←hks,h,zero_mul]
  have hgn : IsCoprime G m := by
    unfold G
    rw [show n^2+b*m*n+5*d^2*m^2=n^2+(b*n+5*d^2*m)*m by ring]
    exact (hc.pow_right.add_mul_right_right _).symm
  have hkm := hgn.of_isCoprime_of_dvd_left (show k ∣ G from ⟨_,hkr.symm⟩)
  have hkn := hkm.dvd_of_dvd_mul_left (show k ∣ m*n from ⟨_,hks.symm⟩)
  have hk5 : k ∣ 5 := by
    apply (hkm.pow_right (n:=2)).dvd_of_dvd_mul_right
    apply (show IsCoprime k (d^2) from (by obtain ⟨l,hl⟩ := (hd.pow 2).exists_left_inv; exact ⟨0,l,by simp [hl]⟩)).dvd_of_dvd_mul_left
    rw [show d^2*(5*m^2)=G-(n+b*m)*n by unfold G; ring]
    exact dvd_sub ⟨_,hkr.symm⟩ (dvd_mul_of_dvd_right hkn _)
  have he : (algebraMap (𝓞 K) K (r*s))=(y*(algebraMap (𝓞 K) K n)^2/(algebraMap (𝓞 K) K k))^2 := by
    have hk : (algebraMap (𝓞 K) K k) ≠ 0 := fun h => hk0 (RingOfIntegers.coe_injective (by rw [map_zero]; exact h))
    rw [div_pow,eq_div_iff (pow_ne_zero _ hk),← hprod,← hkr,← hks]
    simp only [map_mul]; ring
  obtain ⟨z,hz⟩ := integralSq he
  obtain ⟨t,w,hw⟩ := exists_associated_pow_of_mul_eq_pow' hrs.isCoprime hz
  obtain ⟨v,l,hv,hk⟩ := bad hk5
  refine ⟨v*w,l*algebraMap (𝓞 K) K t/algebraMap (𝓞 K) K n,hv.mul w.isUnit,?_⟩
  rw [show g=(algebraMap (𝓞 K) K G)/(algebraMap (𝓞 K) K n)^2 from (eq_div_iff (pow_ne_zero _ hn0)).mpr hG.symm,← hkr,← hw]
  simp only [map_mul,map_pow]
  rcases hk with hk|hk
  · left; rw [hk]; ring
  · right; rw [hk]; ring

end
end FctQuarticProof.DyadicFive.Halving
