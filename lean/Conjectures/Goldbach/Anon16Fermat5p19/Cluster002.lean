import Conjectures.Goldbach.Anon16Fermat5p19.Cluster001
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.RingTheory.LocalRing.Quotient

section
namespace F519Half.CLocalTwo
open Polynomial GoodTwo
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
open LocalTwo (translate)
noncomputable section

abbrev Integral := QuadraticAlgebra B[X] (X^19+5^18) (-1953125)
abbrev Rational := QuadraticAlgebra ℚ[X] (X^19 - C (-(5^19/4))) 0
abbrev Fiber := LocalTwo.Fiber
def shift : ℚ[X] := C (1953125/2)

def red : Integral →+* Fiber := by
  refine translate downP 0 ?_ ?_
  · rw [map_add,map_pow,map_pow,map_ofNat]
    have h5 : (5:K[X])=1 := by
      rw [← map_ofNat (C : K →+* K[X]) 5,show (5:K)=1 by decide,map_one]
    rw [h5,show downP X=X from Polynomial.map_X _]
    ring
  · rw [map_neg,map_ofNat,← map_ofNat (C : K →+* K[X]) 1953125,← map_neg,
      show (-(1953125:K))=1 by decide,map_one]
    ring

def inc : Integral →+* Rational := by
  refine translate upP shift ?_ ?_
  · rw [map_add,map_pow,map_pow,map_ofNat,show upP X=X from Polynomial.map_X _]
    unfold shift
    rw [zero_mul,add_zero,← map_pow,sub_sub]
    rw [show (5:ℚ[X])=C 5 by rw [map_ofNat], ← map_pow,← map_add]
    have he : -(5^19/4:ℚ)+(1953125/2)^2 = -(5^18:ℚ) := by norm_num
    rw [he,map_neg];ring
  · rw [map_neg,map_ofNat,zero_sub]
    unfold shift
    rw [← map_ofNat (C : ℚ →+* ℚ[X]) 1953125,← map_ofNat (C : ℚ →+* ℚ[X]) 2,← map_mul]
    norm_num

theorem incInj : Function.Injective inc := by
  intro x y he
  have him : upP x.im = upP y.im := congrArg QuadraticAlgebra.im he
  have hre : upP x.re - shift * upP x.im = upP y.re - shift * upP y.im :=
    congrArg QuadraticAlgebra.re he
  rw [him] at hre
  exact QuadraticAlgebra.ext (upPInj (sub_left_inj.mp hre)) (upPInj him)

theorem redSurj : Function.Surjective red := by
  intro z
  obtain ⟨x,hx⟩ := downPSurj z.re
  obtain ⟨y,hy⟩ := downPSurj z.im
  refine ⟨⟨x,y⟩,QuadraticAlgebra.ext ?_ hy⟩
  change downP x - 0*downP y=z.re
  rw [zero_mul,sub_zero,hx]

theorem redKer : RingHom.ker red = Ideal.span {(2:Integral)} := by
  apply Ideal.ext
  intro z
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro h
    have he : downP z.re - 0*downP z.im=0 := congrArg QuadraticAlgebra.re h
    have hi : downP z.im=0 := congrArg QuadraticAlgebra.im h
    rw [zero_mul,sub_zero] at he
    obtain ⟨x,hx⟩ := downPKer.mp he
    obtain ⟨y,hy⟩ := downPKer.mp hi
    refine ⟨⟨x,y⟩,?_⟩
    apply QuadraticAlgebra.ext <;> simp [hx,hy,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  · rintro ⟨w,rfl⟩
    rw [map_mul,map_ofNat,show (2:Fiber)=0 by
      rw [←map_ofNat (algebraMap K[X] Fiber) 2,←map_ofNat (C : K →+* K[X]) 2,
        show (2:K)=0 by decide,map_zero,map_zero],zero_mul]


theorem denomChart (z : Rational) : ∃ (n : ℕ) (x : Integral), z*2^n=inc x := by
  obtain ⟨m,a,ha⟩ := clearP (z.re+shift*z.im)
  obtain ⟨n,b,hb⟩ := clearP z.im
  refine ⟨m+n,⟨a*2^n,b*2^m⟩,?_⟩
  rw [← map_ofNat (algebraMap ℚ[X] Rational) 2, ← map_pow]
  apply QuadraticAlgebra.ext
  · change z.re*2^(m+n)+(X^19-C (-(5^19/4)))*z.im*0=upP (a*2^n)-shift*upP (b*2^m)
    rw [map_mul,map_mul,map_pow,map_pow,map_ofNat,←ha,←hb,pow_add]
    ring
  · change z.re*0+z.im*2^(m+n)+0*z.im*0=upP (b*2^m)
    rw [map_mul,map_pow,map_ofNat,←hb,pow_add]
    ring

abbrev chartAlgebra : Algebra Integral Rational := inc.toAlgebra
local instance : Algebra Integral Rational := chartAlgebra

theorem awayChart : IsLocalization.Away (2:Integral) Rational := by
  apply IsLocalization.Away.mk
  · rw [map_ofNat,←map_ofNat (algebraMap ℚ[X] Rational) 2,←map_ofNat (C : ℚ →+* ℚ[X]) 2]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ)≠0)).map _).map _
  · intro x
    rw [map_ofNat]
    exact denomChart x
  · intro a b e
    exact ⟨0,by rw [incInj (show inc a=inc b from e)]⟩

theorem rationalNormNe {z : Rational} (hz : z ≠ 0) : QuadraticAlgebra.norm z ≠ 0 := by
  let f : ℚ[X] := X^19-C (-(5^19/4))
  have hd : f.natDegree=19 := natDegree_X_pow_sub_C _
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2=f*z.im^2 := by unfold f; linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by rw [hh,he];ring)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hh' := congrArg natDegree hh
  rw [natDegree_pow,natDegree_mul hf (pow_ne_zero 2 he),hd,natDegree_pow] at hh'
  omega

theorem rationalDomain : IsDomain Rational := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  refine ⟨⟨?_⟩, inferInstance⟩
  intro a b h
  by_contra! hh
  have hn := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hn
  exact mul_ne_zero (rationalNormNe hh.1) (rationalNormNe hh.2) hn

theorem integralDomain : IsDomain Integral := by
  let _ := rationalDomain
  exact Function.Injective.isDomain inc incInj

theorem integralNoetherian : IsNoetherianRing Integral := by
  have _ : IsNoetherianRing B := IsLocalization.isNoetherianRing M B inferInstance
  have _ : IsScalarTower B[X] Integral Integral := by
    refine ⟨?_⟩
    intro r x y
    change (r • x)*y=r • (x*y)
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,smul_eq_mul] <;> ring
  exact IsNoetherianRing.of_finite B[X] Integral

theorem twoNe : (2:Integral) ≠ 0 := by
  intro h
  have hh := congrArg inc h
  rw [map_ofNat,map_zero] at hh
  have h2 : (2:ℚ[X])=0 := congrArg QuadraticAlgebra.re hh
  norm_num at h2

theorem chartNineteen : (X^19+1 : K[X]).natDegree = 19 := by
  rw [← map_one (C : K →+* K[X]),natDegree_X_pow_add_C]

theorem contractMul (I J : Ideal Rational) :
    (I*J).comap inc = I.comap inc * J.comap inc := by
  let _ := awayChart
  let _ := integralDomain
  let _ := integralNoetherian
  exact underMulGoodTwo chartNineteen redSurj twoNe redKer I J

theorem contractPow (I : Ideal Rational) (n : ℕ) :
    (I^n).comap inc = (I.comap inc)^n := by
  let _ := awayChart
  let _ := integralDomain
  let _ := integralNoetherian
  exact underPowGoodTwo chartNineteen redSurj twoNe redKer I n

end
end F519Half.CLocalTwo
end

section
namespace F519Half.Infinity
open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem principalMaxImpliesPIR {v : R} (hm : maximalIdeal R = Ideal.span {v}) :
    IsPrincipalIdealRing R := by
  apply IsPrincipalIdealRing.of_prime_ne_bot
  intro P hp hne
  have hle := IsLocalRing.le_maximalIdeal hp.ne_top
  rw [hm] at hle
  by_cases h : v ∈ P
  · exact ⟨v, le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).mpr h)⟩
  exfalso
  apply hne
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {v}) P (IsNoetherian.noetherian P)
  · intro x hx
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (hle hx)
    change x ∈ Ideal.span {v}*P
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨y,(hp.mem_or_mem (hy ▸ hx)).resolve_left h,hy.symm⟩
  · rw [← hm,← Ideal.jacobson_bot]
    exact maximalIdeal_le_jacobson _

theorem specialPIR {π v : R} (hm : maximalIdeal R = Ideal.span {π,v}) :
    IsPrincipalIdealRing (R ⧸ Ideal.span {π}) := by
  let p := Ideal.span {π}
  have hp : p ≤ maximalIdeal R := by rw [hm];exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  have : p ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hp
  let _ : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr this
  let q := Ideal.Quotient.mk p
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  let _ := IsLocalRing.of_surjective' q hs
  let _ := IsLocalHom.of_surjective q hs
  change IsPrincipalIdealRing (R ⧸ p)
  apply principalMaxImpliesPIR (v:=q v)
  have hq : (maximalIdeal (R ⧸ p)).comap q = maximalIdeal R := by
    ext x
    simp only [Ideal.mem_comap,mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff]
  have h0 : q π=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [← (maximalIdeal (R ⧸ p)).map_comap_of_surjective q hs,hq,hm,Ideal.map_span,
      Set.image_insert_eq,Set.image_singleton,h0,Ideal.span_insert_zero]

theorem localPrincipal {π v : R} (hm : maximalIdeal R = Ideal.span {π,v})
    (L : Ideal R) (hsat : ∀ x : R, π*x ∈ L → x ∈ L) : L.IsPrincipal := by
  let _ := specialPIR hm
  let q := Ideal.Quotient.mk (Ideal.span {π})
  let y := Submodule.IsPrincipal.generator (L.map q)
  obtain ⟨a,ha,h⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
    (show y ∈ L.map q from Submodule.IsPrincipal.generator_mem _)
  refine ⟨a,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson (I:=Ideal.span {π}) (IsNoetherian.noetherian L)
  · rw [← Ideal.jacobson_bot]
    apply le_trans _ (maximalIdeal_le_jacobson _)
    rw [hm]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  intro x hx
  obtain ⟨b,hb⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd (L.map q)).mp
    (Ideal.mem_map_of_mem q hx)
  obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) b
  have h0 : q (x-a*z)=0 := by rw [map_sub,map_mul,h]; exact sub_eq_zero.mpr hb
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hw' : w ∈ L := hsat w (by rw [← hw]; exact L.sub_mem hx (L.mul_mem_right _ ha))
  change x ∈ Ideal.span {a} ⊔ Ideal.span {π}*L
  exact Submodule.mem_sup.mpr ⟨a*z,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),π*w,
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hw', by linear_combination -hw⟩

end F519Half.Infinity
end

section
namespace F519Half.CInfinity
open Polynomial GoodTwo IsLocalRing
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
open Infinity (localPrincipal)

noncomputable section
abbrev A := QuadraticAlgebra B[X] (X+5^18*X^20) (-1953125*X^10)
def base : B[X] →+* A := algebraMap _ _
def t : A := base X
def v : A := ⟨0,1⟩

theorem reverseEq : t*(1+5^18*t^19)=v*(v+1953125*t^10) := by
  have he : v*v=base (X+5^18*X^20)+base (-1953125*X^10)*v := by
    apply QuadraticAlgebra.ext
    · change 0*0+(X+5^18*X^20)*1*1=X+5^18*X^20+((-1953125*X^10)*0+(X+5^18*X^20)*0*1)
      ring
    · change 0*1+1*0+(-1953125*X^10)*1*1=0+((-1953125*X^10)*1+0*0+(-1953125*X^10)*0*1)
      ring
  simp only [map_add,map_mul,map_pow,map_neg,map_ofNat] at he
  unfold t
  linear_combination -he

def val : A →+* K where
  toFun z := down (z.re.eval 0)
  map_zero' := by change down ((0:B[X]).eval 0)=0; simp
  map_one' := by change down ((1:B[X]).eval 0)=1; simp
  map_add' x y := by simp
  map_mul' x y := by simp

theorem vt : val t=0 := by change down ((X:B[X]).eval 0)=0; simp
theorem vv : val v=0 := by change down ((0:B[X]).eval 0)=0; simp
theorem v2 : val 2=0 := by rw [map_ofNat];decide

def center := RingHom.ker val
instance : center.IsPrime := RingHom.ker_isPrime _
abbrev Stalk := Localization.AtPrime center
def j : A →+* Stalk := algebraMap _ _

theorem stalkNoetherian : IsNoetherianRing Stalk := by
  have _ : IsNoetherianRing B := IsLocalization.isNoetherianRing M B inferInstance
  have _ : IsScalarTower B[X] A A := by
    refine ⟨?_⟩
    intro r x y
    change (r • x)*y=r • (x*y)
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,smul_eq_mul] <;> ring
  have _ : IsNoetherianRing A := IsNoetherianRing.of_finite B[X] A
  exact IsLocalization.isNoetherianRing center.primeCompl Stalk inferInstance

theorem tDvd : j v ∣ j t := by
  have hu : IsUnit (j (1+5^18*t^19)) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff Stalk center _).mpr
    change val (1+5^18*t^19) ≠ 0
    rw [map_add,map_one,map_mul,map_pow,map_pow,vt,zero_pow (by decide : 19≠0),mul_zero,add_zero]
    exact one_ne_zero
  apply hu.dvd_mul_right.mp
  rw [← map_mul,reverseEq,map_mul]
  exact dvd_mul_right _ _

theorem closedPoint : maximalIdeal Stalk = Ideal.span {2,j v} := by
  have hm : maximalIdeal Stalk = center.map j := Localization.AtPrime.map_eq_maximalIdeal.symm
  rw [hm]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro z hz
    let P := Ideal.span {(2:Stalk),j v}
    change j z ∈ P
    have h2 : (2:Stalk) ∈ P := Ideal.subset_span (by simp)
    have hv : j v ∈ P := Ideal.subset_span (by simp)
    have ht : j t ∈ P := by
      obtain ⟨w,hw⟩ := tDvd
      rw [hw]
      exact P.mul_mem_right _ hv
    change down (z.re.eval 0)=0 at hz
    rw [← coeff_zero_eq_eval_zero] at hz
    obtain ⟨b,hb⟩ := downKer.mp hz
    obtain ⟨p,hp⟩ := X_dvd_sub_C (p:=z.re)
    have he : z=base (C (z.re.coeff 0))+t*base p+v*base z.im := by
      unfold t
      rw [← map_mul]
      apply QuadraticAlgebra.ext
      · change z.re=C (z.re.coeff 0)+X*p+(0*z.im+(X+5^18*X^20)*1*0)
        linear_combination hp
      · change z.im=0+0+(0*0+1*z.im+(-1953125*X^10)*1*0)
        ring
    rw [he,hb,map_add,map_add,map_mul,map_mul,map_mul,map_mul,map_mul,map_ofNat,map_ofNat,map_ofNat]
    exact P.add_mem (P.add_mem (P.mul_mem_right _ h2) (P.mul_mem_right _ ht)) (P.mul_mem_right _ hv)
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,SetLike.mem_coe] at hx ⊢
    rcases hx with rfl|rfl
    · rw [←map_ofNat j 2]
      exact Ideal.mem_map_of_mem j (show (2:A) ∈ center from v2)
    · exact Ideal.mem_map_of_mem j (show v ∈ center from vv)

theorem stalkPrincipal (L : Ideal Stalk) (hs : ∀ x : Stalk, 2*x ∈ L → x ∈ L) :
    L.IsPrincipal := by
  let _ := stalkNoetherian
  exact localPrincipal (R:=Stalk) (π:=2) (v:=j v) closedPoint L hs

theorem puncturedInfinityPIR (S : Type*) [CommRing S] [Algebra Stalk S]
    [IsLocalization.Away (2:Stalk) S] : IsPrincipalIdealRing S := by
  constructor
  intro I
  have hs : ∀ x : Stalk, 2*x ∈ I.under Stalk → x ∈ I.under Stalk := by
    intro x hx
    rw [Ideal.mem_under,map_mul] at hx
    exact (I.unit_mul_mem_iff_mem (IsLocalization.Away.algebraMap_isUnit 2)).mp hx
  have hh := stalkPrincipal _ hs
  have he := hh.map_ringHom (algebraMap Stalk S)
  rwa [IsLocalization.map_under (.powers (2:Stalk)) S I] at he

end
end F519Half.CInfinity
end
