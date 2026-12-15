import Conjectures.Goldbach.Anon16Fermat5p43.CUnits
import Conjectures.Goldbach.Anon16Fermat5p43.CClass

/- Adapted from Anon16Fermat5p29 Part8Halving for the two primes above 5. -/
namespace Fermat543.UnitCert
open Fermat543.C43 NumberField
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}
theorem unit_square_or_gap (hd : Module.finrank ℚ K = 43) (he : b^43=2) (u : (𝓞 K)ˣ) :
    (∃ v : (𝓞 K)ˣ, u = v^2) ∨ ∃ r, (r ≤ 21) ∧ Gap b r (u : 𝓞 K) := by
  have hb := prime_root hd he
  have hx : (b:K)^43=2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := family_full hb he
  have hi : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2 := by
    intro i j hij v hv
    obtain ⟨n,_,hn,g⟩ := hs i j hij
    apply g.no_square hb he (by omega) (v:𝓞 K)
    exact congrArg (fun t : (𝓞 K)ˣ => t.val) hv
  obtain ⟨i,v,h⟩ := cover hd (unit_rank hd hx) hc f hi u
  by_cases heq : i = i0
  · exact Or.inl ⟨v,by rw [h,heq,h0,one_mul]⟩
  obtain ⟨n,_,hn,g⟩ := hs i i0 heq
  rw [h0,Units.val_one,mul_one] at g
  refine Or.inr ⟨n,hn,?_⟩
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val]
  exact g.mul_square hb (unit_not_dvd hb v)

end Fermat543.UnitCert
namespace Fermat543.Cert
open NumberField IsDedekindDomain Fermat543.UnitCert Fermat543.C43
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem detect (hd : Module.finrank ℚ K = 43) (hb : b^43=2)
    {P : Ideal (𝓞 K)} (hm : P.IsMaximal) (hp : (5:𝓞 K) ∈ P)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ other b ∣ y) : y ∉ P := by
  have ht {p : 𝓞 K} (hpr : Prime p) (h₁ : p ∈ P) (h₂ : ¬ p ∣ y) : y ∉ P := by
    have h := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
    have hk := (h.isMaximal (by simpa using hpr.ne_zero)).eq_of_le hm.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr h₁)
    rwa [←hk,Ideal.mem_span_singleton]
  rw [←five_split hb] at hp
  obtain ⟨hE,_⟩ := high_prime hd hb
  exact (hm.isPrime.mem_or_mem hp).elim (fun h => ht (prime_linear hd hb) h hy)
    (fun h => ht hE h he)

theorem norm_free (hd : Module.finrank ℚ K = 43) (hb : b^43=2)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ other b ∣ y) :
    ¬5 ∣ (Algebra.norm ℤ y).natAbs := by
  rw [←Ideal.absNorm_span_singleton]
  intro h
  obtain ⟨P,hm,hP,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm'
    (by decide : Nat.Prime 5) _ h
  have h5 : (5:𝓞 K) ∈ P := by
    have hi : (5:ℤ) ∈ P.under ℤ := hP ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using (Ideal.mem_under ℤ P).mp hi
  exact detect hd hb hm h5 hy he ((Ideal.span_singleton_le_iff_mem P).mp
    (Ideal.dvd_iff_le.mp hdiv))

theorem even_linear (hd : Module.finrank ℚ K = 43) (hb : b^43=2)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ other b ∣ y) {i j : ℕ}
    (hn : IsSquare (Algebra.norm ℤ ((1+b^2)^i*(other b)^j*y))) : Even i := by
  obtain ⟨m,hm⟩ := hn
  have hs : IsSquare (Algebra.norm ℤ ((1+b^2)^i*(other b)^j*y)).natAbs :=
    ⟨m.natAbs,by rw [hm,Int.natAbs_mul]⟩
  obtain ⟨_,nE⟩ := high_prime hd hb
  simp only [map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,norm_linear hd hb,nE,
    show (5:ℤ).natAbs=5 by decide,←pow_mul,←pow_add] at hs
  have ht := Nat.isSquare_iff_even_factorization.mp hs 5 (by decide)
  have h5 := norm_free hd hb hy he
  have h0 : (Algebra.norm ℤ y).natAbs ≠ 0 := by intro h;exact h5 (h ▸ dvd_zero _)
  rw [Nat.factorization_mul (by positivity) h0,Finsupp.add_apply,
    Nat.factorization_pow_self (by decide : Nat.Prime 5), Nat.factorization_eq_zero_of_not_dvd h5] at ht
  rw [even_iff_two_dvd] at ht ⊢
  omega


theorem clear_high (hb : b^43=2) (hp : Prime (1+b^2)) (i j : ℕ) :
    ∃ (c : 𝓞 K) (x : K), (c=1 ∨ c=delta b) ∧
      (((1+b^2 : 𝓞 K):K)^(i+i)*((other b : 𝓞 K):K)^j)=(c:K)*x^2 := by
  let d := 1+b^2
  have hd : (d:K) ≠ 0 := by
    have h : d ≠ 0 := hp.ne_zero
    simpa using h
  have he : delta b = d^2*other b := by unfold delta d; rw [←five_split hb];ring
  have hh : ∃ m, j=m*2 ∨ j=m*2+1 := ⟨j/2,by omega⟩
  obtain ⟨m,hm⟩ := hh
  rcases hm with rfl|rfl
  · refine ⟨1,(d:K)^i*(other b:K)^m,Or.inl rfl,?_⟩
    rw [show ((1:𝓞 K):K) = 1 from map_one (algebraMap (𝓞 K) K),one_mul,← two_mul, mul_comm 2 i, pow_mul, mul_pow, pow_mul]
  · refine ⟨delta b,(d:K)^i*(other b:K)^m/(d:K),Or.inr rfl,?_⟩
    rw [he]
    change (d:K)^(i+i)*(other b:K)^(m*2+1) =
      (algebraMap (𝓞 K) K (d^2 * other b))*_
    rw [map_mul,map_pow,← RingOfIntegers.coe_eq_algebraMap,← RingOfIntegers.coe_eq_algebraMap]
    field_simp
    ring

theorem integral_class (hodd : ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1)
    (hd : Module.finrank ℚ K = 43) (hb : b^43=2)
    {z : 𝓞 K} (hz : z ≠ 0)
    (he : ∀ w : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ w.asIdeal → IsSquare (w.valuation K (z:K)))
    (hn : IsSquare (Algebra.norm ℤ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K), (c=1 ∨ c=delta b) ∧ z=(u.val:K)*(c:K)*x^2 := by
  have hp := prime_linear hd hb
  obtain ⟨r,hr,hrd⟩ := (FiniteMultiplicity.of_prime_left hp hz).exists_eq_pow_mul_and_not_dvd
  have hr0 : r ≠ 0 := by rintro rfl; exact hrd (dvd_zero _)
  obtain ⟨hE,_⟩ := high_prime hd hb
  obtain ⟨y,hy,hye⟩ :=
    (FiniteMultiplicity.of_prime_left hE hr0).exists_eq_pow_mul_and_not_dvd
  have hyd : ¬(1+b^2) ∣ y := by
    intro h; apply hrd; rw [hy]; exact dvd_mul_of_dvd_right h _
  have hy0 : (y:K) ≠ 0 := by
    have h : y ≠ 0 := by rintro rfl; exact hye (dvd_zero _)
    simpa using h
  rw [hr,hy,←mul_assoc] at hn
  obtain ⟨m,hm⟩ := even_linear hd hb hyd hye hn
  have hval : ∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K (y:K)) := by
    intro w
    by_cases hw : (5:𝓞 K) ∈ w.asIdeal
    · rw [RingOfIntegers.coe_eq_algebraMap, (w.valuation_eq_one_iff_notMem (K:=K)).mpr
        (detect hd hb w.isMaximal hw hyd hye)]
      exact ⟨1, by simp⟩
    have hnot {a : 𝓞 K} (h : a ∣ 5) : w.valuation K (algebraMap (𝓞 K) K a) = 1 :=
      w.valuation_eq_one_iff_notMem.mpr (fun h' => hw (w.asIdeal.mem_of_dvd h h'))
    have h1 := hnot (show 1+b^2 ∣ 5 from by rw [←five_split hb]; exact dvd_mul_right _ _)
    have h2 := hnot (show other b ∣ 5 from by rw [←five_split hb]; exact dvd_mul_left _ _)
    have h := he w hw
    rw [hr,hy,RingOfIntegers.coe_eq_algebraMap] at h
    simp only [map_mul,map_pow,h1,h2,one_pow,one_mul] at h
    exact h
  obtain ⟨u,x,hx⟩ := unit_square hodd hy0 hval
  obtain ⟨c,t,hc,ht⟩ := clear_high hb hp m (multiplicity (other b) r)
  refine ⟨u,t*x,c,hc,?_⟩
  rw [hr,hy,hm,←mul_assoc,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,map_pow,map_pow]
  simp only [RingOfIntegers.coe_eq_algebraMap] at ht hx
  rw [ht,hx]
  ring

theorem factor_class (hodd : ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1)
    (hd : Module.finrank ℚ K = 43) (hb : b^43=2)
    {z : K} (hz : z ≠ 0)
    (he : ∀ w : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ w.asIdeal → IsSquare (w.valuation K z))
    (hn : IsSquare (Algebra.norm ℚ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K), (c=1 ∨ c=delta b) ∧ z=(u.val:K)*(c:K)*x^2 := by
  obtain ⟨a,d,hdn,had⟩ := IsFractionRing.div_surjective (𝓞 K) z
  have hd' : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdn
  have hdk : (d:K) ≠ 0 := by simpa using hd'
  have ha : ((a*d:𝓞 K):K) = z*(d:K)^2 := by
    rw [←had,RingOfIntegers.coe_eq_algebraMap,map_mul]
    change (a:K)*(d:K)=(a:K)/(d:K)*(d:K)^2
    field_simp
  have hne : a*d ≠ 0 := fun e => (mul_ne_zero hz (pow_ne_zero _ hdk)) (by rw [←ha,e];simp)
  have hm : IsSquare (Algebra.norm ℤ (a*d)) := by
    apply Rat.isSquare_intCast_iff.mp
    rw [Algebra.coe_norm_int,ha,map_mul,map_pow]
    exact hn.mul (IsSquare.sq _)
  obtain ⟨u,x,c,hc,hx⟩ := integral_class hodd hd hb hne (by
    intro w hw
    rw [ha,map_mul,map_pow]
    exact (he w hw).mul (IsSquare.sq _)) hm
  refine ⟨u,x/(d:K),c,hc,?_⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ hdk),←ha,hx]

end Fermat543.Cert
namespace Fermat543.C43
open NumberField Fermat543.UnitCert
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem global_bad (hd : Module.finrank ℚ K = 43) (hb : b^43=2) {z : K}
    (hn : ¬ IsSquare z)
    (hc : ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      (c=1 ∨ c=delta b) ∧ z=(u.val:K)*(c:K)*x^2) :
    ∃ (c : 𝓞 K) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 21 ∨ 22 < r ∧ r < 42) ∧
      ∃ x : K, z=(c:K)*x^2 := by
  have hp := prime_root hd hb
  have h5 : ¬ b ∣ (5:𝓞 K) := by
    intro hdv
    have ht : b ∣ (2:𝓞 K) := hb ▸ dvd_pow_self _ (by decide : 43 ≠ 0)
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rw [show (1 : 𝓞 K) = 5-2*2 by ring]
    exact dvd_sub hdv (dvd_mul_of_dvd_left ht _)
  have hd' : ¬ b ∣ delta b := by
    rw [delta,sq]
    exact fun h => (hp.dvd_or_dvd h).elim h5 (tail_not_dvd hp b)
  obtain ⟨u,x,c,hc,hz⟩ := hc
  rcases unit_square_or_gap hd hb u with ⟨v,rfl⟩ | ⟨r,hr,hg⟩
  · have hw : z = (c:K)*((v.val:K)*x)^2 := by
      rw [hz,Units.val_pow_eq_pow_val]; simp only [RingOfIntegers.coe_eq_algebraMap,map_pow];ring
    rcases hc with rfl|hc
    · exfalso;apply hn
      exact ⟨(v.val:K)*x,by rw [hw];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,one_mul,sq]⟩
    subst c
    exact ⟨_,32,delta_gap hp hb,hd',by omega,_,hw⟩
  · have hu := unit_not_dvd hp u
    rcases hc with rfl|hc
    · exact ⟨u.val,r,hg,hu,by omega,x,by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,mul_one]⟩
    subst c
    have hnd : ¬ b ∣ u.val*delta b := fun h => (hp.dvd_or_dvd h).elim hu hd'
    have he : z=((u.val*delta b:𝓞 K):K)*x^2 := by
      rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_mul]
    exact ⟨_,r,hg.mul_of_lt (delta_gap hp hb) hp hd' (by omega),hnd,by omega,x,he⟩
end Fermat543.C43
namespace Fermat543.Cert
theorem twist_roundtrip {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : x^43 = -(5^43/4)) : -5 / (-2 * x^21 / 5^21)^2 = x := by
  have hx0 : x ≠ 0 := by intro h; rw [h,zero_pow (by decide : 43 ≠ 0)] at hx; norm_num at hx
  field_simp
  linear_combination -4*hx
end Fermat543.Cert
namespace F543Half.COverlap
open Polynomial CLocalTwo Fermat543.C43 Fermat543.Cert Fermat543.UnitCert
open LocalTwo (B up upP down upInj)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c43f) := ⟨Fermat543.C43.irreducible_twisted⟩

abbrev T := AdjoinRoot c43f
abbrev θ : T := AdjoinRoot.root c43f
def signed (p : B[X]) := AdjoinRoot.mk c43f ((-1)^(upP p).natDegree*upP p)

theorem cm : c43f.Monic := monic_X_pow_sub_C _ (by decide)
theorem cd : Module.finrank ℚ T = 43 :=
  (AdjoinRoot.powerBasis cm.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim cm.ne_zero).trans (natDegree_X_pow_sub_C _))

theorem pure_exists : ∃ b : 𝓞 T, b^43=2 ∧ (b:T)^2*θ= -5 := by
  have ht : θ^43 = -(5^43/4) := F543Good.twist_equality (F:=c43f) rfl
  have hβ := F543Good.twist_to_pure ht
  let b : 𝓞 T := ⟨_,integral_generator hβ⟩
  have hb : b^43=2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
    exact hβ
  have hne : (b:T) ≠ 0 := by
    intro h
    have hβ' : (b:T)^43=2 := hβ
    rw [h,zero_pow (by decide : 43 ≠ 0)] at hβ'
    norm_num at hβ'
  have hh : -5 / (b:T)^2=θ := twist_roundtrip ht
  exact ⟨b,hb,by rw [mul_comm];exact ((div_eq_iff (pow_ne_zero _ hne)).mp hh).symm⟩

theorem signed_eval (p : B[X]) :
    signed p=(-1:T)^p.natDegree*p.eval₂ ((algebraMap ℚ T).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:T)^(p.map up).natDegree*eval₂ (algebraMap ℚ T) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ c43f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 T), (5:𝓞 T) ∉ w.asIdeal → IsSquare (w.valuation T (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  rw [signed,signed_pin ha hu hp]
  constructor
  · intro w hw
    rw [map_mul,map_pow]
    obtain ⟨z,hz⟩ := F543Good.c43_parity_except_five (F:=c43f) rfl hu hdiv w hw
    rw [hz]
    exact (IsSquare.sq _).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (F511Norm.signed_norm_square cm hu hdiv).mul (IsSquare.sq _)

theorem mapped_gap {A D : Type*} [CommRing A] [CommRing D] {a c : A} {r : ℕ}
    (h : Gap a r c) (φ : A →+* D) (hn : ∀ x : A, ¬a ∣ x → ¬φ a ∣ φ x) :
    Gap (φ a) r (φ c) := by
  obtain ⟨x,y,e,hy⟩ := h
  exact ⟨φ x,φ y,by rw [e,map_add,map_mul,map_pow,map_pow],hn _ hy⟩

end
end F543Half.COverlap
namespace F543Half.COverlap
open Polynomial CLocalTwo Fermat543.C43 Fermat543.Cert Fermat543.UnitCert
open LocalTwo (B up upP down)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c43f) := ⟨Fermat543.C43.irreducible_twisted⟩

def NoTwo : Prop := ∀ c : ClassGroup (𝓞 T), c^2 = 1 → c = 1


theorem all_frontier (hodd : NoTwo) (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L := by
  obtain ⟨a,u,v,p,ha,hu,hdiv,hI,hp,hpin,heq⟩ := hL.normal
  obtain ⟨b,hb,hθ⟩ := pure_exists
  have hprime := prime_root cd hb
  let _ : (Ideal.span {b}).IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  let D := RingAt b
  let φ := algebraMap (𝓞 T) D
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ := dyadic_at_prime hb hprime
  have hθ' : (algebraMap D T (φ b))^2*θ= -5 := by
    unfold φ
    rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
    exact hθ
  have hz : signed p ≠ 0 := by
    rw [signed_eval,←he]
    exact signed_ne hd hl hθ' hp
  have hns : ¬IsSquare (signed p) := fun hs =>
    hhalf (halve_of_square Fermat543.C43.irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,hnm⟩ := signed_support ha hu hdiv heq
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := global_bad cd hb hns (factor_class hodd cd hb hz hv hnm)
  apply hpin.frontier hp hd hl hθ' hunit
  refine ⟨φ c,r,mapped_gap hg φ hn,hn _ hbc,hr,x,?_⟩
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
  exact hx

theorem c43 (hodd : NoTwo) {x y : ℚ} (hy : 5*y^2=4*x^43+1) : x=1 :=
  c43_of_frontier (all_frontier hodd) hy

end
end F543Half.COverlap
