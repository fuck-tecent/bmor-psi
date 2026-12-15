import Conjectures.Goldbach.Anon16Fermat5p19.Cluster025
import Mathlib.RingTheory.ClassGroup.Basic
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster024

section
namespace Fermat519.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum WithZero FractionalIdeal Fermat519.C19
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem prime_five (hd : Module.finrank ℚ K = 19) (he : b^19=2) :
    Prime (piA b) ∧ Prime (piFive b) ∧ Prime (piC b) :=
  (norm_and_prime_five hd he).2

private theorem odd_square (hodd : Odd (Nat.card (ClassGroup (𝓞 K)))) {x : K}
    (hx : x ≠ 0) (h : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K x)) :
    ∃ u : (𝓞 K)ˣ, ∃ y : K, x = algebraMap (𝓞 K) K (u : 𝓞 K) * y ^ 2 := by
  classical
  have even (v : HeightOneSpectrum (𝓞 K)) :
      (2:ℤ) ∣ count K v (spanSingleton (𝓞 K)⁰ x) := by
    obtain ⟨a,ha⟩ := h v
    rw [Fermat519.RealNine.principal_value v hx] at ha
    induction a using expRecOn with
    | zero => simp at ha
    | exp a =>
      rw [←exp_add,exp_inj] at ha
      exact ⟨-a,by omega⟩
  obtain ⟨J, hJ⟩ := Fermat519.RealNine.ideal_square (spanSingleton_ne_zero_iff.mpr hx) even
  letI : Finite (ClassGroup (𝓞 K)) := Nat.finite_of_card_ne_zero
    (by rw [Nat.odd_iff] at hodd; omega)
  letI : Fintype (ClassGroup (𝓞 K)) := Fintype.ofFinite _
  have hc : Nat.Coprime 2 (Fintype.card (ClassGroup (𝓞 K))) := by
    rw [←Nat.card_eq_fintype_card, Nat.coprime_two_left]
    exact hodd
  have hp := FractionalIdeal.isPrincipal.of_isPrincipal_pow_of_coprime hc J
    ((FractionalIdeal.isPrincipal_iff _).mpr ⟨x,hJ⟩)
  obtain ⟨y, hy⟩ := (FractionalIdeal.isPrincipal_iff J).mp hp
  rw [hy, ← map_pow, spanSingleton_eq_spanSingleton] at hJ
  obtain ⟨u, hu⟩ := hJ
  exact ⟨u, y, by rw [← hu, Units.smul_def, Algebra.smul_def]⟩

def EvenOutside (z : K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z)

theorem EvenOutside.mul_square {z : K} (h : EvenOutside z) (x : K) :
    EvenOutside (z * x^2) := by
  intro v hv
  rw [map_mul,map_pow]
  exact (h v hv).mul (IsSquare.sq _)

theorem EvenOutside.remove_five {z p : 𝓞 K} (h : EvenOutside ((z*p:𝓞 K):K)) (h5 : p ∣ 5) :
    EvenOutside (z:K) := by
  intro v hv
  have he := h v hv
  have hi : p ∉ v.asIdeal := fun hm => hv (Ideal.mem_of_dvd v.asIdeal h5 hm)
  rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,
    (v.valuation_eq_one_iff_notMem (K:=K)).mpr hi,mul_one] at he
  exact he

def Supported (b t : 𝓞 K) : Prop :=
  ∃ (u : (𝓞 K)ˣ) (i j k : ℕ), t = (u:𝓞 K) * piA b ^ i * piFive b ^ j * piC b ^ k

theorem Supported.mul_prime {t p : 𝓞 K} (h : Supported b t)
    (hd : Module.finrank ℚ K = 19) (he : b^19=2) (hp : Prime p) (h5 : p ∣ 5) :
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


theorem integral_support (hd : Module.finrank ℚ K = 19) (he : b^19=2)
    (hodd : Odd (Nat.card (ClassGroup (𝓞 K))))
    (z : 𝓞 K) (hz : z ≠ 0) (hv : EvenOutside (z:K)) :
    ∃ (t : 𝓞 K) (x : K), Supported b t ∧ (z:K)=(t:K)*x^2 := by
  induction z using (wellFounded_dvdNotUnit (α := 𝓞 K)).induction with
  | h z ih =>
    by_cases hh : ∃ p : 𝓞 K, Prime p ∧ p ∣ 5 ∧ p ∣ z
    · obtain ⟨p,hp,h5,y,hy⟩ := hh
      rw [mul_comm] at hy
      have hy0 : y ≠ 0 := left_ne_zero_of_mul (hy ▸ hz : y*p ≠ 0)
      rw [hy] at hv
      obtain ⟨t,x,h1,h2⟩ := ih y ⟨hy0,p,hp.not_isUnit,hy⟩ hy0 (hv.remove_five h5)
      refine ⟨t*p,x,h1.mul_prime hd he hp h5,?_⟩
      rw [hy,RingOfIntegers.coe_eq_algebraMap,map_mul,
        RingOfIntegers.coe_eq_algebraMap (x:=t*p),map_mul]
      rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap] at h2
      rw [h2];ring
    have ht (v : HeightOneSpectrum (𝓞 K)) : IsSquare (v.valuation K (z:K)) := by
      by_cases h5 : (5:𝓞 K) ∈ v.asIdeal
      · have hP (p : 𝓞 K) (hp : Prime p) (h5' : p ∣ 5) (hd' : p ∈ v.asIdeal) :
            z ∉ v.asIdeal := by
          have hm := ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
            (mt Ideal.span_singleton_eq_bot.mp hp.ne_zero)
          have eq := hm.eq_of_le v.isMaximal.ne_top
            ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hd')
          exact fun hz' => hh ⟨p,hp,h5',Ideal.mem_span_singleton.mp (eq.symm ▸ hz')⟩
        rw [RingOfIntegers.coe_eq_algebraMap]
        suffices z ∉ v.asIdeal by rw [v.valuation_eq_one_iff_notMem.mpr this];exact IsSquare.one
        obtain ⟨ha,hb,hc⟩ := prime_five hd he
        rw [←five_split he] at h5
        rcases v.isPrime.mem_or_mem h5 with hab|hc'
        · rcases v.isPrime.mem_or_mem hab with ha'|hb'
          · exact hP _ ha (by rw [←five_split he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ha'
          · exact hP _ hb (by rw [←five_split he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hb'
        · exact hP _ hc (by rw [←five_split he]; exact dvd_mul_left _ _) hc'
      exact hv v h5
    obtain ⟨u,y,hy⟩ := odd_square hodd (show (z:K) ≠ 0 by simpa using hz) ht
    exact ⟨u,y,⟨u,0,0,0,by simp⟩,hy⟩

theorem field_support (hd : Module.finrank ℚ K = 19) (he : b^19=2)
    (hodd : Odd (Nat.card (ClassGroup (𝓞 K))))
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
  obtain ⟨t,x,hs,hx⟩ := integral_support hd he hodd (a*d) hne (by rw [ha]; exact hv.mul_square _)
  refine ⟨t,(x:K)/(d:K),hs,?_⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ hdk),←ha,hx]


theorem norm_parity (hd : Module.finrank ℚ K = 19) (he : b^19=2)
    (u : (𝓞 K)ˣ) (i j k : ℕ)
    (hn : IsSquare (Algebra.norm ℤ ((u:𝓞 K) * piA b^i * piFive b^j * piC b^k))) :
    Even (i+j+k) := by
  obtain ⟨ha,hb,hc⟩ := (norm_and_prime_five hd he).1
  have hu := Int.isUnit_iff_natAbs_eq.mp (u.isUnit.map (Algebra.norm ℤ))
  have hs : IsSquare ((Algebra.norm ℤ ((u:𝓞 K) * piA b^i * piFive b^j * piC b^k)).natAbs) := by
    obtain ⟨n,hm⟩ := hn
    exact ⟨n.natAbs,by rw [hm,Int.natAbs_mul]⟩
  simp only [map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,ha,hb,hc,hu,one_mul] at hs
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add] at hs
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

theorem clear_five {R : Type*} [CommRing R] {b : R} (he : b^19=2) (i j k l : ℕ) (hl : i+j+k=l+l) :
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

theorem square_classes (hd : Module.finrank ℚ K = 19) (he : b^19=2)
    (hodd : Odd (Nat.card (ClassGroup (𝓞 K))))
    (z : K) (hz : z ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z))
    (hn : IsSquare (Algebra.norm ℚ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      (c=1 ∨ c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) ∧
      z=(u.val:K)*(c:K)*x^2 := by
  obtain ⟨t,x,⟨u,i,j,k,ht⟩,hx⟩ := field_support hd he hodd z hz hv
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

end Fermat519.UnitCert
end

section
namespace Fermat519.C19
open NumberField IsDedekindDomain Fermat519.UnitCert
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

omit [NumberField K] in
private theorem support_gap (hp : Prime b) (hb : b^19=2)
    {c : 𝓞 K} (hc : c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) :
    ¬b ∣ c ∧ ((c=delta b ∧ Gap b 14 c) ∨ Gap b 8 c) := by
  have hu : ¬b ∣ (5 : 𝓞 K) := by
    intro hd
    have htwo : b ∣ (2:𝓞 K) := hb ▸ dvd_pow_self _ (by decide : 19 ≠ 0)
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rw [show (1 : 𝓞 K) = 5-2*2 by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left htwo _)
  have hA : ¬ b ∣ piA b := by
    intro h
    apply hu
    rw [←five_split hb]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  have hB : ¬ b ∣ piFive b := by
    intro h
    apply hu
    rw [←five_split hb]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  have d : ¬b ∣ delta b := fun hd => (hp.dvd_or_dvd hd).elim hu hA
  have e : ¬b ∣ epsilon b := fun hd => (hp.dvd_or_dvd hd).elim hu hB
  rcases hc with rfl|rfl|rfl
  · exact ⟨d,Or.inl ⟨rfl,gap_delta hp hb⟩⟩
  · exact ⟨e,Or.inr (gap_epsilon hp hb)⟩
  · refine ⟨fun hd => (hp.dvd_or_dvd hd).elim d e,Or.inr ?_⟩
    rw [mul_comm]
    exact (gap_epsilon hp hb).mul_of_lt (gap_delta hp hb) hp d (by decide)

theorem global_bad (hd : Module.finrank ℚ K = 19) (hb : b^19=2)
    (hodd : Odd (Nat.card (ClassGroup (𝓞 K)))) (z : K) (hz : z ≠ 0)
    (hns : ¬ IsSquare z)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z))
    (hn : IsSquare (Algebra.norm ℚ z)) :
    ∃ (c : 𝓞 K) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 9 ∨ (r=10 ∧ Patch b c) ∨ r=14) ∧
      ∃ x : K, z=(c:K)*x^2 := by
  have hp := prime_root hd hb
  obtain ⟨u,x,c,hc,he⟩ := square_classes hd hb hodd z hz hv hn
  rcases unit_square_or_gap hd hb u with ⟨v,rfl⟩ | ⟨r,hg,hr,h8,hpatch⟩
  · have hw : z = (c:K)*((v.val:K)*x)^2 := by
      rw [he,Units.val_pow_eq_pow_val]; simp only [RingOfIntegers.coe_eq_algebraMap,map_pow];ring
    rcases hc with rfl|hc
    · exfalso;apply hns
      exact ⟨(v.val:K)*x,by rw [hw];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,one_mul,sq]⟩
    obtain ⟨hu,⟨_,hg⟩|hg⟩ := support_gap hp hb hc
    · exact ⟨c,14,hg,hu,Or.inr (Or.inr rfl),_,hw⟩
    · exact ⟨c,8,hg,hu,Or.inl (by decide),_,hw⟩
  · have hu := unit_not_dvd hp u
    rcases hc with rfl|hc
    · refine ⟨u.val,r,hg,hu,?_,x,by rw [he];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,mul_one]⟩
      by_cases hh : r = 10
      · exact Or.inr (Or.inl ⟨hh,hpatch hh⟩)
      exact Or.inl (by omega)
    have hw : z=((u.val*c:𝓞 K):K)*x^2 := by rw [he];simp only [RingOfIntegers.coe_eq_algebraMap,map_mul]
    obtain ⟨ht,htg⟩ := support_gap hp hb hc
    have hp' : ¬ b ∣ u.val*c := fun h => (hp.dvd_or_dvd h).elim hu ht
    rcases htg with ⟨rfl,hG⟩|hG
    · refine ⟨_,r,hg.mul_of_lt hG hp ht (by omega),hp',?_,x,hw⟩
      by_cases hh : r = 10
      · exact Or.inr (Or.inl ⟨hh,(hpatch hh).mul_delta hp hb⟩)
      exact Or.inl (by omega)
    rcases lt_or_gt_of_ne h8 with hh|hh
    · exact ⟨_,r,hg.mul_of_lt hG hp ht hh,hp',Or.inl (by omega),x,hw⟩
    · refine ⟨_,8,?_,hp',Or.inl (by decide),x,hw⟩
      rw [mul_comm]
      exact hG.mul_of_lt hg hp hu hh

end Fermat519.C19
end

section
namespace F519Half.COverlap
open NumberField Fermat519.C19 CLocalTwo
noncomputable section

local instance : Fact (Irreducible c19f) := ⟨F519C19.irreducible_twisted⟩

def ClassOdd : Prop := Odd (Nat.card (ClassGroup (𝓞 T)))

theorem bad_input (hodd : ClassOdd) : BadInput := by
  intro b hd hb z hz hns hv hn
  exact global_bad hd hb hodd z hz hns hv hn

theorem all_frontier (hodd : ClassOdd) (L : Ideal Rational)
    (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L :=
  all_frontier_of_bad (bad_input hodd) L hL hhalf

theorem c19 (hodd : ClassOdd) {x y : ℚ} (hy : 5*y^2=4*x^19+1) : x=1 :=
  c19_of_bad (bad_input hodd) hy

end
end F519Half.COverlap
end
