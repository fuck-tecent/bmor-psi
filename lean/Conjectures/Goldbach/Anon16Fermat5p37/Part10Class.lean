import Conjectures.Goldbach.Anon16Fermat5p37.Part10Proof
import Conjectures.Goldbach.Anon16Fermat5p37.Part8Support
import Conjectures.Goldbach.Anon16Fermat5p11.Part033

/- The discriminant estimates are adapted from
   bangbangcow's Anon16Fermat5p11 Part033 via Anon16Fermat5p29.Part7Class. -/
namespace Fermat537.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem pb_minpoly (pb : PowerBasis ℚ K) (hd : pb.dim = 37)
    (hx : pb.gen^37 = 2) : minpoly ℚ pb.gen = X^37 - C 2 := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,hx,aeval_C,map_ofNat,sub_self]
  · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]

theorem pb_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 37)
    (hx : pb.gen^37 = 2) : Algebra.discr ℚ pb.basis = (37^37*2^36) := by
  have hm := pb_minpoly pb hd hx
  have hg : Algebra.norm ℚ pb.gen = 2 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hg,pb.finrank,hd]
  norm_num

theorem field_discr_bound (pb : PowerBasis ℚ K) (hd : pb.dim = 37)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^37=2) :
    |discr K| ≤ 37^37 * 2^36 := by
  have hx : pb.gen^37 = 2 := by
    rw [hgen,RingOfIntegers.coe_eq_algebraMap, ←map_pow,hb,map_ofNat]
  let w : Fin pb.dim → 𝓞 K := fun i => b^i.val
  have hw : (fun i => (w i:K)) = pb.basis := by
    funext i
    rw [pb.basis_eq_pow,hgen]
    simp only [w, RingOfIntegers.coe_eq_algebraMap,map_pow]
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = (37^37*2^36) := by
    apply Int.cast_injective (α := ℚ)
    rw [Fermat511.NormCert.discr_of_int,hw,pb_discr pb hd hx]
    norm_num
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd,h]
  exact dvd_mul_left _ _

open Ideal
open Fermat529.Certificate (Obstruction)
open scoped nonZeroDivisors

/- Adapted from Anon16Fermat5p29.Part1Parity. -/
/-- In a finite group a nontrivial kernel of squaring gives a class outside
    its image. Minimize among all integral representatives of all such classes. -/
theorem minimal {c : ClassGroup (𝓞 K)} (hc : c^2 = 1) (hne : c ≠ 1) :
    ∃ P : (Ideal (𝓞 K))⁰, Obstruction P := by
  classical
  have nall : ¬ ∀ g : ClassGroup (𝓞 K), IsSquare g := by
    intro hall
    have hs : Function.Surjective (fun a : ClassGroup (𝓞 K) => a^2) := by
      intro g
      obtain ⟨a,ha⟩ := (hall g).exists_sq
      exact ⟨a,ha.symm⟩
    exact hne (Finite.injective_iff_surjective.mpr hs (hc.trans (one_pow 2).symm))
  obtain ⟨g,hg⟩ := not_forall.mp nall
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective g
  let S := fun k : ℕ => ∃ J : (Ideal (𝓞 K))⁰,
    absNorm (J : Ideal (𝓞 K)) = k ∧ ¬ IsSquare (ClassGroup.mk0 J)
  have he : ∃ k, S k := ⟨_,I,rfl,hg⟩
  obtain ⟨P,hp,hbad⟩ := Nat.find_spec he
  refine ⟨P,hbad,?_⟩
  intro J hj
  by_contra hn
  exact Nat.find_min he (hj.trans_eq hp) ⟨J,rfl,hn⟩

end Fermat537.Cert

namespace F537Curve
open NumberField IsDedekindDomain Ideal Fermat537.Certificate Fermat537.CPack
open Fermat529.Certificate (Obstruction)
open scoped nonZeroDivisors
local instance : Fact (Irreducible f) := ⟨irr⟩

theorem small_obstruction {P : (Ideal (𝓞 T))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 T)) ≤ 500000 := by
  obtain ⟨pb,hd,hg⟩ := pureBasis dim (x := betaInt) (v := 0)
    (by simpa [radicand] using betaInt_pow)
  exact Fermat529.HalfPlane.least_bound
    ((Fermat537.Cert.field_discr_bound pb hd betaInt hg betaInt_pow).trans (by norm_num)) h

theorem no_obstruction (rows : Good 3 500001) {P : (Ideal (𝓞 T))⁰}
    (h : Obstruction P) : False := by
  let w : HeightOneSpectrum (𝓞 T) :=
    ⟨P,Ideal.isPrime_of_prime h.prime,nonZeroDivisors.coe_ne_zero P⟩
  have h37 : (37:𝓞 T) ∉ (P:Ideal (𝓞 T)) := by
    intro hm
    have ht : span {(37 : 𝓞 T)} = (P : Ideal (𝓞 T))^37 := (ram37 w hm).2
    have he : ClassGroup.mk0 P ^ 37 = 1 := by
      rw [← map_pow, SubmonoidClass.mk_pow]
      exact (ClassGroup.mk0_eq_one_iff (pow_mem P.prop 37)).mpr ⟨_,ht.symm⟩
    apply h.bad
    refine (isSquare_iff_exists_sq _).mpr ⟨ClassGroup.mk0 P ^ 19,?_⟩
    rw [← pow_mul,show 19*2=37+1 by decide,pow_succ,he,one_mul]
  have h2 : (2:𝓞 T) ∉ (P:Ideal (𝓞 T)) := by
    intro hm
    have eq : dyadic.asIdeal = w.asIdeal := by
      apply dyadic.isMaximal.eq_of_le w.isPrime.ne_top
      change Ideal.span {betaInt} ≤ w.asIdeal
      rw [Ideal.span_singleton_le_iff_mem]
      exact w.isPrime.mem_of_pow_mem 37 (by rw [betaInt_pow]; exact hm)
    have he : ClassGroup.mk0 P = 1 :=
      (ClassGroup.mk0_eq_one_iff P.prop).mpr ⟨betaInt,eq.symm⟩
    exact h.bad (by rw [he]; exact ⟨1,by simp⟩)
  obtain ⟨p,k,hp,hm,hl,hu,hn⟩ := norm_power h dim
  have hb := small_obstruction h
  rw [hn] at hb
  have hp2 : p ≠ 2 := by rintro rfl; exact h2 (by simpa using hm)
  have hp37 : p ≠ 37 := by rintro rfl; exact h37 (by simpa using hm)
  obtain ⟨hd,hc,hpos⟩ := Fermat537.Certificate.degree h dim (b := betaInt) (v := 0)
    (by simpa [radicand] using betaInt_pow) hm hp h37 (by simpa [radicand] using h2) hn
  apply h.excludes
  by_cases hk : k = 1
  · subst k
    rw [pow_one] at hn hb hpos
    exact linearPrincipal rows dim betaInt_pow hp hp2 hp37 hb h.prime hm hn hpos
  have hnd : ¬ 37 ∣ p-1 := by
    intro hdv
    have hv := hd 1 (by simpa using hdv)
    rw [one_mul] at hv
    rcases (Nat.dvd_prime (by decide : Nat.Prime 37)).mp hv with rfl | rfl <;> omega
  have hdv : 37 ∣ p^k-1 := by
    by_contra he
    exact hk (Nat.eq_one_of_dvd_one (hc
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 37)).mpr he).symm))
  obtain ⟨ha,hf,ok⟩ := possibilities p k hp hb ⟨by omega,hu⟩ hnd hdv
  exact highPrincipal dim betaInt_pow hp hp2 hp37 ha hf h.prime hm hn ok

theorem odd_from_rows (rows : Good 3 500001) : Odd (classNumber T) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := ClassGroup (𝓞 T)) 2 (even_iff_two_dvd.mp he)
  have hs : x^2 = 1 := hx ▸ pow_orderOf_eq_one x
  have hne : x ≠ 1 := fun he => by rw [he,orderOf_one] at hx; contradiction
  obtain ⟨P,h⟩ := Fermat537.Cert.minimal hs hne
  exact no_obstruction rows h

end F537Curve
