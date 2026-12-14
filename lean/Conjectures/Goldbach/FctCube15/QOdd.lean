import Conjectures.Goldbach.FctCube15.QPID

open NumberField

namespace FctCube15.Quintic

private theorem lift_dvd {r : ℤ} {b y : 𝓞 K} (hr : Prime r)
    (hb : Prime b) (h : (r:𝓞 K) ∣ b^5)
    (hd : r ∣ Algebra.norm ℤ y) : b ∣ y := by
  obtain ⟨J,hJ,hu,hj⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm hr
    (Ideal.span {y}) (by rw [Ideal.absNorm_span_singleton,Int.dvd_natAbs]; exact hd)
  have hrJ : (r:𝓞 K) ∈ J := by
    have : r ∈ J.under ℤ := by rw [hu]; exact Ideal.subset_span (Set.mem_singleton _)
    exact this
  have hbJ : b ∈ J := hJ.isPrime.mem_of_pow_mem 5 (J.mem_of_dvd h hrJ)
  have hmax := ((Ideal.span_singleton_prime hb.ne_zero).mpr hb).isMaximal
    (Ideal.span_singleton_eq_bot.not.mpr hb.ne_zero)
  have hJb := hmax.eq_of_le hJ.ne_top ((J.span_singleton_le_iff_mem).mpr hbJ)
  apply Ideal.mem_span_singleton.mp
  rw [hJb]
  exact (Ideal.dvd_iff_le.mp hj) (Ideal.subset_span (Set.mem_singleton _))

private theorem norm_ramified {r : ℤ} {b p y : 𝓞 K} (hr : Prime r) (hn : Algebra.norm ℤ b=r)
    (hrb : (r:𝓞 K) ∣ b^5) (hp : Prime p) (hpr : p ∣ (r:𝓞 K)) (hy : y ≠ 0) :
    multiplicity r (Algebra.norm ℤ y) = multiplicity p y := by
  have hb : Prime b := by
    apply Ideal.prime_of_irreducible_absNorm_span
    rw [Ideal.absNorm_span_singleton,hn]
    exact (Int.prime_iff_natAbs_prime.mp hr).prime.irreducible
  have hpb := hp.dvd_of_dvd_pow (hpr.trans hrb)
  have hassoc := hp.irreducible.associated_of_dvd hb.irreducible hpb
  rw [multiplicity_eq_of_associated_left hassoc.symm]
  obtain ⟨z,hz,hnd⟩ := (FiniteMultiplicity.of_prime_left hb hy).exists_eq_pow_mul_and_not_dvd
  have hne : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  have he : Algebra.norm ℤ y = r ^ multiplicity b y * Algebra.norm ℤ z := by
    conv => lhs; rw [hz,map_mul,map_pow,hn]
  have hm : ¬ r ∣ Algebra.norm ℤ z := mt (lift_dvd hr hb hrb) hnd
  rw [he] at hne ⊢
  rw [multiplicity_mul hr (.of_prime_left hr hne),multiplicity_pow_self_of_prime hr,
    multiplicity_eq_zero_of_not_dvd hm,add_zero]

theorem even_bad {y p : 𝓞 K} (hy : y ≠ 0) (hn : IsSquare (Algebra.norm ℤ y)) (hp : Prime p)
    (hd : p ∣ 2 ∨ p ∣ 5) : Even (multiplicity p y) := by
  have h (r : ℤ) (hr : Prime r) : Even (multiplicity r (Algebra.norm ℤ y)) := by
    obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp hn
    rw [ha,multiplicity_pow hr,two_mul]
    exact ⟨_,rfl⟩
  rcases hd with h2|h5
  · have ht : ((2:ℤ):𝓞 K) ∣ A^5 := by rw [A_relation]; norm_num
    rw [← norm_ramified Int.prime_two norm_two ht hp (by simpa using h2) hy]
    exact h _ Int.prime_two
  · have hf : ((5:ℤ):𝓞 K) ∣ (A^2+1)^5 := by
      rw [Int.cast_ofNat]
      refine ⟨A^8+2*A^6+2*A^4+A^2+1,?_⟩
      linear_combination (A^5+2)*A_relation
    have hp5 := Nat.prime_iff_prime_int.mp Nat.prime_five
    rw [← norm_ramified (show Prime (5:ℤ) by exact hp5) norm_five hf hp (by simpa using h5) hy]
    exact h _ hp5

private theorem extract {T : Type} [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T]
    {y : T} (hy : y ≠ 0) (h : ∀ p : T, Prime p → Even (multiplicity p y)) :
    ∃ u z : T, IsUnit u ∧ y=u*z^2 := by
  have part {a b : T} (hc : IsRelPrime a b) (hab : a*b ≠ 0)
      (hh : ∀ p : T, Prime p → Even (multiplicity p (a*b))) :
      ∀ p : T, Prime p → Even (multiplicity p a) := by
    intro p hp
    by_cases ha : p ∣ a
    · have hb : ¬ p ∣ b := fun t => hp.not_isUnit (hc ha t)
      have he := hh p hp
      rwa [multiplicity_mul hp (.of_prime_left hp hab),
        multiplicity_eq_zero_of_not_dvd hb,add_zero] at he
    rw [multiplicity_eq_zero_of_not_dvd ha]
    exact ⟨0,rfl⟩
  induction y using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => contradiction
  | h1 hu => exact ⟨_,1,hu,by ring⟩
  | @hpr p i hp =>
    have hi := h p hp
    rw [multiplicity_pow_self_of_prime hp] at hi
    obtain ⟨j,rfl⟩ := hi
    exact ⟨1,p^j,isUnit_one,by rw [pow_add,one_mul,sq]⟩
  | @hcp a b hc ia ib =>
    obtain ⟨u,z,hu,hz⟩ := ia (left_ne_zero_of_mul hy) (part hc hy h)
    rw [mul_comm] at h hy
    obtain ⟨v,w,hv,hw⟩ := ib (left_ne_zero_of_mul hy) (part hc.symm hy h)
    exact ⟨u*v,z*w,hu.mul hv,by rw [hz,hw]; ring⟩

theorem associated_square {y : 𝓞 K} (hy : y ≠ 0)
    (h : ∀ p : 𝓞 K, Prime p → Even (multiplicity p y)) :
    ∃ u z : 𝓞 K, IsUnit u ∧ y=u*z^2 := by
  let _ := quintic_pid
  exact extract hy h

end FctCube15.Quintic
