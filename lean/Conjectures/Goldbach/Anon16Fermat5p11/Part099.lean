import Conjectures.Goldbach.Anon16Fermat5p11.Part090
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

section
namespace Fermat511.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Fermat511.C11

theorem small_square {x : ℤᵐ⁰} (hx : IsSquare x) (hl : x < 1) :
    x ≤ exp (-(2:ℤ)) := by
  obtain ⟨a,rfl⟩ := hx
  induction a using expRecOn with
  | zero => simp
  | exp a =>
    rw [←exp_add,←exp_zero,exp_lt_exp] at hl
    rw [←exp_add,exp_le_exp]
    omega

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

def EvenOutside (z : K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z)

theorem EvenOutside.mul_square {z : K} (h : EvenOutside z) (x : K) :
    EvenOutside (z * x^2) := by
  intro v hv
  rw [map_mul,map_pow]
  exact (h v hv).mul (IsSquare.sq _)

theorem EvenOutside.div_square {z : K} (h : EvenOutside z) (x : K) :
    EvenOutside (z / x^2) := by
  intro v hv
  rw [map_div₀,map_pow]
  exact (h v hv).div (IsSquare.sq _)

theorem EvenOutside.sq_dvd {z p : 𝓞 K} (h : EvenOutside (z:K)) (hp : Prime p)
    (hd : p ∣ z) (h5 : ¬ p ∣ 5) : p^2 ∣ z := by
  let v : HeightOneSpectrum (𝓞 K) := ⟨Ideal.span {p},(Ideal.span_singleton_prime hp.ne_zero).mpr hp,
    by simpa using hp.ne_zero⟩
  have hv : IsSquare (v.intValuation z) := by
    have hh := h v (fun hm => h5 (Ideal.mem_span_singleton.mp hm))
    rw [RingOfIntegers.coe_eq_algebraMap,v.valuation_of_algebraMap] at hh
    exact hh
  have hh : v.intValuation z < 1 :=
    (v.intValuation_lt_one_iff_mem z).mpr (Ideal.mem_span_singleton.mpr hd)
  have h2 := (v.intValuation_le_pow_iff_mem z 2).mp (small_square hv hh)
  change z ∈ Ideal.span {p} ^ 2 at h2
  rw [Ideal.span_singleton_pow] at h2
  exact Ideal.mem_span_singleton.mp h2

theorem EvenOutside.remove_five {z p : 𝓞 K} (h : EvenOutside ((z*p:𝓞 K):K)) (h5 : p ∣ 5) :
    EvenOutside (z:K) := by
  intro v hv
  have he := h v hv
  have hi : p ∉ v.asIdeal := fun hm => hv (Ideal.mem_of_dvd v.asIdeal h5 hm)
  rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,
    (v.valuation_eq_one_iff_notMem (K:=K)).mpr hi,mul_one] at he
  exact he

theorem EvenOutside.remove_sq {z p : 𝓞 K} (h : EvenOutside ((z*p^2:𝓞 K):K)) (hp : p ≠ 0) :
    EvenOutside (z:K) := by
  have hh := h.div_square (p:K)
  have hne : (p:K) ≠ 0 := by simpa using hp
  rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,
    RingOfIntegers.coe_eq_algebraMap (x:=p),mul_div_cancel_right₀ _ (pow_ne_zero _ hne)] at hh
  exact hh

end Fermat511.UnitCert

end

section
namespace Fermat511.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum Fermat511.C11

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

def Supported (b t : 𝓞 K) : Prop :=
  ∃ (u : (𝓞 K)ˣ) (i j k : ℕ), t = (u:𝓞 K) * piA b ^ i * piFive b ^ j * piC b ^ k

theorem Supported.mul_prime {t p : 𝓞 K} (h : Supported b t)
    (hd : Module.finrank ℚ K = 11) (he : b^11=2) (hp : Prime p) (h5 : p ∣ 5) :
    Supported b (t*p) := by
  obtain ⟨u,i,j,k,ht⟩ := h
  obtain ⟨ha,hb,hc⟩ := prime_five hd he
  rw [←five_split he] at h5
  rcases hp.dvd_or_dvd h5 with hab|hc'
  · rcases hp.dvd_or_dvd hab with ha'|hb'
    · obtain ⟨d,hp'⟩ := (hp.associated_of_dvd ha ha').symm
      refine ⟨u*d,i+1,j,k,?_⟩
      rw [ht,←hp',pow_succ,Units.val_mul];ring
    · obtain ⟨d,hp'⟩ := (hp.associated_of_dvd hb hb').symm
      refine ⟨u*d,i,j+1,k,?_⟩
      rw [ht,←hp',pow_succ,Units.val_mul];ring
  · obtain ⟨d,hp'⟩ := (hp.associated_of_dvd hc hc').symm
    refine ⟨u*d,i,j,k+1,?_⟩
    rw [ht,←hp',pow_succ,Units.val_mul];ring

theorem integral_support (hd : Module.finrank ℚ K = 11) (he : b^11=2)
    (z : 𝓞 K) (hz : z ≠ 0) (hv : EvenOutside (z:K)) :
    ∃ t x : 𝓞 K, Supported b t ∧ z=t*x^2 := by
  let _ : IsPrincipalIdealRing (𝓞 K) := NumberField.classNumber_eq_one_iff.mp
    (Fermat511.NormCert.class_one_of_eleventh_root hd
      (show (b:K)^11=2 by rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]))
  induction z using (wellFounded_dvdNotUnit (α := 𝓞 K)).induction with
  | h z ih =>
    by_cases hu : IsUnit z
    · exact ⟨z,1,⟨hu.unit,0,0,0,by simp⟩,by simp⟩
    obtain ⟨p,hi,hp⟩ := WfDvdMonoid.exists_irreducible_factor hu hz
    have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
    by_cases h5 : p ∣ 5
    · obtain ⟨y,hy⟩ := hp
      rw [mul_comm] at hy
      have hy0 : y ≠ 0 := left_ne_zero_of_mul (hy ▸ hz : y*p ≠ 0)
      rw [hy] at hv
      obtain ⟨t,x,h1,h2⟩ := ih y ⟨hy0,p,hi.not_isUnit,hy⟩ hy0 (hv.remove_five h5)
      exact ⟨t*p,x,h1.mul_prime hd he hprime h5,by rw [hy,h2];ring⟩
    obtain ⟨y,hy⟩ := hv.sq_dvd hprime hp h5
    rw [mul_comm] at hy
    have hy0 : y ≠ 0 := left_ne_zero_of_mul (hy ▸ hz : y*p^2 ≠ 0)
    have hn : ¬ IsUnit (p^2) := fun e => hi.not_isUnit
      (isUnit_of_dvd_unit (dvd_pow_self _ (by decide : 2 ≠ 0)) e)
    rw [hy] at hv
    obtain ⟨t,x,h1,h2⟩ := ih y ⟨hy0,p^2,hn,hy⟩ hy0 (hv.remove_sq hprime.ne_zero)
    exact ⟨t,x*p,h1,by rw [hy,h2];ring⟩

theorem field_support (hd : Module.finrank ℚ K = 11) (he : b^11=2)
    (z : K) (hz : z ≠ 0) (hv : EvenOutside z) :
    ∃ (t : 𝓞 K) (x : K), Supported b t ∧ z=(t:K)*x^2 := by
  obtain ⟨a,d,hn,had⟩ := IsFractionRing.div_surjective (𝓞 K) z
  have hd' : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hn
  have hdk : (d:K) ≠ 0 := by simpa using hd'
  have ha : ((a*d:𝓞 K):K) = z*(d:K)^2 := by
    rw [←had,RingOfIntegers.coe_eq_algebraMap,map_mul]
    change (a:K)*(d:K)=(a:K)/(d:K)*(d:K)^2
    field_simp
  have hne : a*d ≠ 0 := fun e => (mul_ne_zero hz (pow_ne_zero _ hdk)) (by rw [←ha,e];simp)
  obtain ⟨t,x,hs,hx⟩ := integral_support hd he (a*d) hne (by rw [ha]; exact hv.mul_square _)
  refine ⟨t,(x:K)/(d:K),hs,?_⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ hdk),←ha,hx]
  simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow]

end Fermat511.UnitCert

end

section
namespace Fermat511.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum Fermat511.C11

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem norm_parity (hd : Module.finrank ℚ K = 11) (he : b^11=2)
    (u : (𝓞 K)ˣ) (i j k : ℕ)
    (hn : IsSquare (Algebra.norm ℤ ((u:𝓞 K) * piA b^i * piFive b^j * piC b^k))) :
    Even (i+j+k) := by
  obtain ⟨ha,hb,hc⟩ := norm_five hd he
  have hu := Int.isUnit_iff_natAbs_eq.mp (u.isUnit.map (Algebra.norm ℤ))
  have hs : IsSquare ((Algebra.norm ℤ ((u:𝓞 K) * piA b^i * piFive b^j * piC b^k)).natAbs) := by
    obtain ⟨n,hm⟩ := hn
    exact ⟨n.natAbs,by rw [hm,Int.natAbs_mul]⟩
  simp only [map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,ha,hb,hc,hu,one_mul] at hs
  rw [show (3125:ℕ)=5^5 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add] at hs
  have hf := Nat.isSquare_iff_even_factorization.mp hs 5 (by decide)
  rw [(show Nat.Prime 5 by decide).factorization_pow,Finsupp.single_eq_same] at hf
  rw [even_iff_two_dvd] at hf ⊢
  omega

theorem powers_parity {R : Type*} [CommRing R] (b : R) (i j : ℕ) :
    ∃ c y : R, (c=1 ∨ c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) ∧
      delta b^j * epsilon b^i = c*y^2 := by
  have h (n : ℕ) : ∃ m, n=m*2 ∨ n=m*2+1 := ⟨n/2,by omega⟩
  obtain ⟨d,hd⟩ := h j
  obtain ⟨e,he⟩ := h i
  rcases hd with rfl|rfl <;> rcases he with rfl|rfl
  · exact ⟨1,delta b^d * epsilon b^e,Or.inl rfl,by rw [one_mul,pow_mul,pow_mul,mul_pow]⟩
  · exact ⟨epsilon b,delta b^d * epsilon b^e,Or.inr (Or.inr (Or.inl rfl)),
      by rw [pow_succ,pow_mul,pow_mul,mul_pow];ring⟩
  · exact ⟨delta b,delta b^d * epsilon b^e,Or.inr (Or.inl rfl),
      by rw [pow_succ,pow_mul,pow_mul,mul_pow];ring⟩
  · exact ⟨delta b*epsilon b,delta b^d * epsilon b^e,Or.inr (Or.inr (Or.inr rfl)),
      by rw [pow_succ,pow_succ,pow_mul,pow_mul,mul_pow];ring⟩

theorem clear_five {R : Type*} [CommRing R] {b : R} (he : b^11=2) (i j k l : ℕ) (hl : i+j+k=l+l) :
    piA b ^ i * piFive b ^ j * piC b ^ k * (5^(i+j))^2 =
      (delta b ^ j * epsilon b ^ i) * (piA b ^ i * piFive b ^ j * piC b ^ l)^2 := by
  change piA b ^ i * piFive b ^ j * piC b ^ k * (5^(i+j))^2 =
    ((5*piA b)^j * (5*piFive b)^i) * (piA b ^ i * piFive b ^ j * piC b ^ l)^2
  rw [←five_split he,mul_pow (piA b ^ i * piFive b ^ j) (piC b ^ l),
    ←pow_mul (piC b) l 2,show l*2=i+j+k by omega]
  simp only [pow_add,mul_pow,sq]
  ring

theorem integral_norm_square (t : 𝓞 K) (x : K) (hx : x ≠ 0)
    (hn : IsSquare (Algebra.norm ℚ ((t:K)*x^2))) :
    IsSquare (Algebra.norm ℤ t) := by
  rw [map_mul,map_pow] at hn
  apply Rat.isSquare_intCast_iff.mp
  rw [Algebra.coe_norm_int]
  have hh := hn.div (IsSquare.sq (Algebra.norm ℚ x))
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr hx))] at hh

theorem square_classes (hd : Module.finrank ℚ K = 11) (he : b^11=2)
    (z : K) (hz : z ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z))
    (hn : IsSquare (Algebra.norm ℚ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      (c=1 ∨ c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) ∧
      z=(u.val:K)*(c:K)*x^2 := by
  obtain ⟨t,x,⟨u,i,j,k,ht⟩,hx⟩ := field_support hd he z hz hv
  have hnx : x ≠ 0 := by intro h;apply hz;rw [hx,h];ring
  rw [hx] at hn
  have hn' := integral_norm_square t x hnx hn
  rw [ht] at hn'
  obtain ⟨l,hl⟩ := norm_parity hd he u i j k hn'
  obtain ⟨c,y,hc,hy⟩ := powers_parity b i j
  let w := piA b^i * piFive b^j * piC b^l
  have hw : t * (5^(i+j))^2 = (u:𝓞 K) * c * (y*w)^2 := by
    rw [ht,mul_assoc (↑u : 𝓞 K),mul_assoc (↑u : 𝓞 K),mul_assoc (↑u : 𝓞 K),
      clear_five he i j k l hl,hy]
    unfold w
    ring
  have hm := congrArg (algebraMap (𝓞 K) K) hw
  simp only [map_mul,map_pow,map_ofNat] at hm
  refine ⟨u,((y:K)*(w:K))*x / 5^(i+j),c,hc,?_⟩
  rw [hx,div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ (pow_ne_zero _ (by norm_num : (5:K) ≠ 0))),mul_right_comm,mul_pow ((y:K)*(w:K))]
  simp only [RingOfIntegers.coe_eq_algebraMap]
  rw [hm]
  ring

end Fermat511.UnitCert

end
