import Conjectures.Goldbach.Anon16Fermat5p43.Part3Fibre
import Conjectures.Goldbach.Anon16Fermat5p43.Fields
/- Adapted from Anon16Fermat5p29, Part5RamifiedCharts. -/

/- Degree 43 adaptation of bangbangcow’s verified Anon16Fermat5p11. -/


namespace F543Profile
open Polynomial F543BoundedPole
variable {R : Type*} [CommRing R] {n k : ℕ}
theorem d_norm_linear_top (a b u v P : R[X]) (hab : Bounded n a b) (huv : Bounded n u v)
    (hk : 0 < k) :
    TopAgree k n (normPoly P 9094947017729282379150390625 (a+2^k*u) (b+2^k*v)) (normPoly P 9094947017729282379150390625 a b) := by
  let l := 2^(k-1)*normPoly P 9094947017729282379150390625 u v + a*u - P*b*v
  have he : normPoly P 9094947017729282379150390625 (a+2^k*u) (b+2^k*v)-normPoly P 9094947017729282379150390625 a b =
      2^(k+1)*l - 9094947017729282379150390625 * 2^k * (a*v+u*b) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [l,normPoly,show r.succ-1=r by omega,pow_succ]
    ring
  intro j hj
  have hz : (a*v+u*b).coeff j = 0 := by
    have ht : Weight 43 (n+n) (a*v+u*b) := add_weight (mul_weight hab.1 huv.2) (mul_weight huv.1 hab.2)
    rcases ht with ht|ht
    · rw [ht,coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← coeff_sub,he,coeff_sub,← map_ofNat (C:R →+* R[X]) 9094947017729282379150390625,← map_ofNat (C:R →+* R[X]) 2,
    ← map_pow,← map_pow,← map_mul,coeff_C_mul,coeff_C_mul,hz,mul_zero,sub_zero]
  exact dvd_mul_right _ _


variable [IsDomain R] [CharZero R]
theorem d_top_from_bounds {a b c d u v P q W : R[X]} (hab : Bounded n a b) (hcd : Bounded n c d)
    (hc : c = a+2^k*u) (hd : d = b+2^k*v)
    (hq : normPoly P 9094947017729282379150390625 c d = q+2^(k+1)*W) (hk : 0 < k) :
    TopAgree k n q (normPoly P 9094947017729282379150390625 a b) := by
  have huv := bounded_diff hab hcd hc hd
  exact (top_of_deep (k:=k) (by omega) hq).symm.trans
    (by rw [hc,hd]; exact d_norm_linear_top a b u v P hab huv hk)


end F543Profile

/- Adapted from Part061. -/
namespace F543Half.DLocalTwo
open Polynomial GoodTwo
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
open LocalTwo (translate)
noncomputable section

abbrev Integral := QuadraticAlgebra B[X] (X^43+5^80) (-9094947017729282379150390625)
abbrev Rational := QuadraticAlgebra ℚ[X] (X^43 - C (-(5^81/4))) 0
abbrev Fiber := LocalTwo.Fiber
def shift : ℚ[X] := C (9094947017729282379150390625/2)

def red : Integral →+* Fiber := by
  refine translate downP 0 ?_ ?_
  · rw [map_add,map_pow,map_pow,map_ofNat]
    have h5 : (5:K[X])=1 := by
      rw [← map_ofNat (C : K →+* K[X]) 5,show (5:K)=1 by decide,map_one]
    rw [h5,show downP X=X from Polynomial.map_X _]
    ring
  · rw [map_neg,map_ofNat,← map_ofNat (C : K →+* K[X]) 9094947017729282379150390625,← map_neg,
      show (-(9094947017729282379150390625:K))=1 by decide,map_one]
    ring

def inc : Integral →+* Rational := by
  refine translate upP shift ?_ ?_
  · rw [map_add,map_pow,map_pow,map_ofNat,show upP X=X from Polynomial.map_X _]
    unfold shift
    rw [zero_mul,add_zero,← map_pow,sub_sub]
    rw [show (5:ℚ[X])=C 5 by rw [map_ofNat], ← map_pow,← map_add]
    have he : -(5^81/4:ℚ)+(9094947017729282379150390625/2)^2 = -(5^80:ℚ) := by norm_num
    rw [he,map_neg];ring
  · rw [map_neg,map_ofNat,zero_sub]
    unfold shift
    rw [← map_ofNat (C : ℚ →+* ℚ[X]) 9094947017729282379150390625,← map_ofNat (C : ℚ →+* ℚ[X]) 2,← map_mul]
    norm_num

set_option maxRecDepth 4096 in
theorem incInj : Function.Injective inc := by
  intro x y he
  have him : upP x.im = upP y.im := congrArg QuadraticAlgebra.im he
  have hre : upP x.re - shift * upP x.im = upP y.re - shift * upP y.im :=
    congrArg QuadraticAlgebra.re he
  rw [him] at hre
  exact QuadraticAlgebra.ext (upPInj (sub_left_inj.mp hre)) (upPInj him)

set_option maxRecDepth 4096 in
theorem redSurj : Function.Surjective red := by
  intro z
  obtain ⟨x,hx⟩ := downPSurj z.re
  obtain ⟨y,hy⟩ := downPSurj z.im
  refine ⟨⟨x,y⟩,QuadraticAlgebra.ext ?_ hy⟩
  change downP x - 0*downP y=z.re
  rw [zero_mul,sub_zero,hx]

set_option maxRecDepth 4096 in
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


set_option maxRecDepth 4096 in
theorem denomChart (z : Rational) : ∃ (n : ℕ) (x : Integral), z*2^n=inc x := by
  obtain ⟨m,a,ha⟩ := clearP (z.re+shift*z.im)
  obtain ⟨n,b,hb⟩ := clearP z.im
  refine ⟨m+n,⟨a*2^n,b*2^m⟩,?_⟩
  rw [← map_ofNat (algebraMap ℚ[X] Rational) 2, ← map_pow]
  apply QuadraticAlgebra.ext
  · change z.re*2^(m+n)+(X^43-C (-(5^81/4)))*z.im*0=upP (a*2^n)-shift*upP (b*2^m)
    rw [map_mul,map_mul,map_pow,map_pow,map_ofNat,←ha,←hb,pow_add]
    ring
  · change z.re*0+z.im*2^(m+n)+0*z.im*0=upP (b*2^m)
    rw [map_mul,map_pow,map_ofNat,←hb,pow_add]
    ring

abbrev chartAlgebra : Algebra Integral Rational := inc.toAlgebra
local instance : Algebra Integral Rational := chartAlgebra

set_option maxRecDepth 4096 in
theorem awayChart : IsLocalization.Away (2:Integral) Rational := by
  apply IsLocalization.Away.mk
  · rw [map_ofNat,←map_ofNat (algebraMap ℚ[X] Rational) 2,←map_ofNat (C : ℚ →+* ℚ[X]) 2]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ)≠0)).map _).map _
  · intro x
    rw [map_ofNat]
    exact denomChart x
  · intro a b e
    exact ⟨0,by rw [incInj (show inc a=inc b from e)]⟩

set_option maxRecDepth 4096 in
theorem rationalNormNe {z : Rational} (hz : z ≠ 0) : QuadraticAlgebra.norm z ≠ 0 := by
  let f : ℚ[X] := X^43-C (-(5^81/4))
  have hd : f.natDegree=43 := natDegree_X_pow_sub_C _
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

set_option maxRecDepth 4096 in
theorem rationalDomain : IsDomain Rational := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  refine ⟨⟨?_⟩, inferInstance⟩
  intro a b h
  by_contra! hh
  have hn := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hn
  exact mul_ne_zero (rationalNormNe hh.1) (rationalNormNe hh.2) hn

set_option maxRecDepth 4096 in
theorem integralDomain : IsDomain Integral := by
  let _ := rationalDomain
  exact Function.Injective.isDomain inc incInj

set_option maxRecDepth 4096 in
theorem integralNoetherian : IsNoetherianRing Integral := by
  have _ : IsNoetherianRing B := IsLocalization.isNoetherianRing M B inferInstance
  have _ : IsScalarTower B[X] Integral Integral := by
    refine ⟨?_⟩
    intro r x y
    change (r • x)*y=r • (x*y)
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,smul_eq_mul] <;> ring
  exact IsNoetherianRing.of_finite B[X] Integral

set_option maxRecDepth 4096 in
theorem twoNe : (2:Integral) ≠ 0 := by
  intro h
  have hh := congrArg inc h
  rw [map_ofNat,map_zero] at hh
  have h2 : (2:ℚ[X])=0 := congrArg QuadraticAlgebra.re hh
  norm_num at h2

set_option maxRecDepth 4096 in
theorem chartTwentyThree : (X^43+1 : K[X]).natDegree = 43 := by
  rw [← map_one (C : K →+* K[X]),natDegree_X_pow_add_C]

set_option maxRecDepth 4096 in
theorem contractMul (I J : Ideal Rational) :
    (I*J).comap inc = I.comap inc * J.comap inc := by
  let _ := awayChart
  let _ := integralDomain
  let _ := integralNoetherian
  exact underMulGoodTwo chartTwentyThree redSurj twoNe redKer I J

set_option maxRecDepth 4096 in
theorem contractPow (I : Ideal Rational) (n : ℕ) :
    (I^n).comap inc = (I.comap inc)^n := by
  let _ := awayChart
  let _ := integralDomain
  let _ := integralNoetherian
  exact underPowGoodTwo chartTwentyThree redSurj twoNe redKer I n

end
end F543Half.DLocalTwo

/- Adapted from Part068. -/
namespace F543Half.DCommon
open Polynomial GoodTwo LocalTwo F543BoundedPole
noncomputable section

set_option maxRecDepth 4096 in
theorem qaBounds {D : Type*} [CommRing D] [IsDomain D] {f h : D[X]}
    (hf : f.natDegree=43) (hm : f.Monic) (hh : h.natDegree ≤ 21)
    (z : QuadraticAlgebra D[X] f h) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  have he : z.norm=normPoly f (-h) z.re z.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hh' : (-h).natDegree ≤ 21 := by rwa [natDegree_neg]
  rw [he]
  by_cases hb : z.im=0
  · simp [hb,normPoly,Bounded,Weight,natDegree_pow]
    rintro e; rw [e,natDegree_zero];omega
  by_cases ha : z.re=0
  · rw [(norm_odd hf hm hh' hb (Or.inl ha)).1]
    simp [ha,hb,Bounded,Weight]
  by_cases hl : 2*z.re.natDegree < 2*z.im.natDegree+43
  · rw [(norm_odd hf hm hh' hb (Or.inr hl)).1]
    simp [ha,hb,Bounded,Weight]
    omega
  · have hl' : 2*z.im.natDegree+43<2*z.re.natDegree := by omega
    rw [(norm_even hf hh' ha (Or.inr hl')).1]
    simp [ha,hb,Bounded,Weight]
    omega

set_option maxRecDepth 4096 in
theorem fiberBounds (z : Fiber) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  apply qaBounds DLocalTwo.chartTwentyThree
  · rw [←map_one (C : K →+* K[X])]
    exact monic_X_pow_add_C _ (by decide)
  · rw [natDegree_one];decide

end
end F543Half.DCommon

/- Adapted from Part069. -/
namespace F543Half.DInfinity
open Polynomial GoodTwo IsLocalRing
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
open Infinity (localPrincipal)

noncomputable section
abbrev A := QuadraticAlgebra B[X] (X+5^80*X^44) (-9094947017729282379150390625*X^22)
def base : B[X] →+* A := algebraMap _ _
def t : A := base X
def v : A := ⟨0,1⟩

set_option maxRecDepth 4096 in
theorem reverseEq : t*(1+5^80*t^43)=v*(v+9094947017729282379150390625*t^22) := by
  have he : v*v=base (X+5^80*X^44)+base (-9094947017729282379150390625*X^22)*v := by
    apply QuadraticAlgebra.ext
    · change 0*0+(X+5^80*X^44)*1*1=X+5^80*X^44+((-9094947017729282379150390625*X^22)*0+(X+5^80*X^44)*0*1)
      ring
    · change 0*1+1*0+(-9094947017729282379150390625*X^22)*1*1=0+((-9094947017729282379150390625*X^22)*1+0*0+(-9094947017729282379150390625*X^22)*0*1)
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

set_option maxRecDepth 4096 in
theorem vt : val t=0 := by change down ((X:B[X]).eval 0)=0; simp
set_option maxRecDepth 4096 in
theorem vv : val v=0 := by change down ((0:B[X]).eval 0)=0; simp
set_option maxRecDepth 4096 in
theorem v2 : val 2=0 := by rw [map_ofNat];decide

def center := RingHom.ker val
instance : center.IsPrime := RingHom.ker_isPrime _
abbrev Stalk := Localization.AtPrime center
def j : A →+* Stalk := algebraMap _ _

set_option maxRecDepth 4096 in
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

set_option maxRecDepth 4096 in
theorem tDvd : j v ∣ j t := by
  have hu : IsUnit (j (1+5^80*t^43)) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff Stalk center _).mpr
    change val (1+5^80*t^43) ≠ 0
    rw [map_add,map_one,map_mul,map_pow,map_pow,vt,zero_pow (by decide : 43≠0),mul_zero,add_zero]
    exact one_ne_zero
  apply hu.dvd_mul_right.mp
  rw [← map_mul,reverseEq,map_mul]
  exact dvd_mul_right _ _

set_option maxRecDepth 4096 in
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
      · change z.re=C (z.re.coeff 0)+X*p+(0*z.im+(X+5^80*X^44)*1*0)
        linear_combination hp
      · change z.im=0+0+(0*0+1*z.im+(-9094947017729282379150390625*X^22)*1*0)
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

set_option maxRecDepth 4096 in
theorem stalkPrincipal (L : Ideal Stalk) (hs : ∀ x : Stalk, 2*x ∈ L → x ∈ L) :
    L.IsPrincipal := by
  let _ := stalkNoetherian
  exact localPrincipal (R:=Stalk) (π:=2) (v:=j v) closedPoint L hs

set_option maxRecDepth 4096 in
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
end F543Half.DInfinity

/- Adapted from Part077. -/
namespace F543Half.LocalTwo
open Polynomial F543Half.GoodTwo F543Half.DCommon F543BoundedPole
noncomputable section

set_option maxRecDepth 4096 in
theorem dfiber_unit {w : Fiber} (hu : IsUnit w) : w = 1 := by
  have hn := natDegree_eq_zero_of_isUnit (hu.map QuadraticAlgebra.norm)
  obtain ⟨hr,hi⟩ := (fiberBounds w 0).mp hn.le
  have hi' : w.im = 0 := hi.resolve_right (by omega)
  have hd : w.re.natDegree = 0 := by
    rcases hr with h|h
    · rw [h,natDegree_zero]
    · omega
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd
  have hc' : c ≠ 0 := by
    intro e
    apply hu.ne_zero
    apply QuadraticAlgebra.ext
    · change w.re = 0
      rw [←hc,e,map_zero]
    · exact hi'
  have hone : c = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c hc'
  apply QuadraticAlgebra.ext
  · change w.re = 1
    rw [←hc,hone,map_one]
  · exact hi'

end
end F543Half.LocalTwo

/- Adapted from Part078. -/
section
namespace F543Half.DOverlap
open Polynomial GoodTwo DLocalTwo DInfinity
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
noncomputable section

def affine : B[X] →+* Integral := algebraMap _ _
def z : Integral := ⟨0,1⟩
def polyUnits : Submonoid B[X] where
  carrier := {p | down p.leadingCoeff ≠ 0}
  one_mem' := by simp
  mul_mem' {p q} hp hq := by
    change down (p*q).leadingCoeff ≠ 0
    rw [leadingCoeff_mul,map_mul]
    exact mul_ne_zero hp hq
def S := polyUnits.map affine
abbrev W := Localization S
def ρ : Integral →+* W := algebraMap _ _
def ψ := ρ.comp affine
def x : W := ψ X

set_option maxRecDepth 4096 in
theorem monicUnit (p : B[X]) (hp : p ∈ polyUnits) : IsUnit (ψ p) :=
  IsLocalization.map_units W (⟨affine p,p,hp,rfl⟩ : S)
set_option maxRecDepth 4096 in
theorem xUnit : IsUnit x := monicUnit X (by change down (X:B[X]).leadingCoeff ≠ 0; simp)
local instance ix : Invertible x := xUnit.invertible
def evalT : B[X] →+* W := eval₂RingHom (ψ.comp C) (⅟x)

set_option maxRecDepth 4096 in
theorem evalX (p : B[X]) : eval₂ (ψ.comp C) x p = ψ p := by
  have h : eval₂RingHom (ψ.comp C) x=ψ := by
    apply Polynomial.ringHom_ext
    · intro a
      change eval₂ (ψ.comp C) x (C a) = _
      rw [eval₂_C];rfl
    · change eval₂ (ψ.comp C) x X = _
      rw [eval₂_X];rfl
  exact DFunLike.congr_fun h p

set_option maxRecDepth 4096 in
theorem reflectX (p : B[X]) : evalT p.reverse*x^p.natDegree = ψ p := by
  rw [←evalX]
  exact eval₂_reverse_mul_pow (ψ.comp C) x p

set_option maxRecDepth 4096 in
theorem reflectT (p : B[X]) : ψ p.reverse*(⅟x)^p.natDegree=evalT p := by
  have h := eval₂_reverse_mul_pow (ψ.comp C) (⅟x) p
  rw [invOf_invOf,evalX] at h
  exact h

set_option maxRecDepth 4096 in
theorem evalTUnit (p : B[X]) (hp : down (p.coeff 0) ≠ 0) : IsUnit (evalT p) := by
  have h : p.reverse.coeff p.natDegree=p.coeff 0 := by
    rw [coeff_reverse,revAt_le le_rfl,tsub_self]
  have hne : p.reverse.coeff p.natDegree ≠ 0 := by intro e; exact hp (by rw [← h,e,map_zero])
  have hd := le_antisymm (reverse_natDegree_le p) (le_natDegree_of_ne_zero hne)
  have hg : p.reverse ∈ polyUnits := by
    change down p.reverse.leadingCoeff ≠ 0
    rw [leadingCoeff,hd,h]
    exact hp
  rw [←reflectT]
  exact (monicUnit _ hg).mul ((isUnit_of_invertible (⅟x)).pow _)

set_option maxRecDepth 4096 in
theorem zEquation : z*z=affine (X^43+5^80)-9094947017729282379150390625*z := by
  apply QuadraticAlgebra.ext
  · change 0*0+(X^43+5^80)*1*1=X^43+5^80-(9094947017729282379150390625*0+(X^43+5^80)*0*1)
    ring
  · change 0*1+1*0+(-9094947017729282379150390625)*1*1=0-(9094947017729282379150390625*1+0*0+(-9094947017729282379150390625)*0*1)
    ring

def y := ρ z * (⅟x)^22

set_option maxRecDepth 4096 in
theorem yEquation : y*y=evalT (X+5^80*X^44)+evalT (-9094947017729282379150390625*X^22)*y := by
  have h := congrArg ρ zEquation
  rw [map_mul,map_sub,map_mul,map_ofNat] at h
  change ρ z*ρ z= ψ (X^43+5^80)-9094947017729282379150390625*ρ z at h
  rw [map_add,map_pow,map_pow,map_ofNat] at h
  change ρ z*ρ z=x^43+5^80-9094947017729282379150390625*ρ z at h
  have hx : x^43*(⅟x)^43=1 := by rw [←mul_pow,mul_invOf_self,one_pow]
  simp only [map_add,map_mul,map_pow,map_ofNat,map_neg,
    show evalT X=⅟x from eval₂_X _ _]
  unfold y
  calc
    _ = (ρ z*ρ z)*(⅟x)^44 := by ring
    _ = (x^43*(⅟x)^43)*(⅟x)+5^80*(⅟x)^44 + -(9094947017729282379150390625:W)*(⅟x)^22*(ρ z*(⅟x)^22) := by rw [h];ring
    _ = _ := by rw [hx];ring

def raw : A →+* W where
  toFun a := evalT a.re+evalT a.im*y
  map_zero' := by simp
  map_one' := by change evalT 1+evalT 0*y=1; simp
  map_add' a b := by simp;ring
  map_mul' a b := by
    have hy := yEquation
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul] at hy ⊢
    calc
      _ = evalT a.re * evalT b.re +
          (evalT a.re*evalT b.im+evalT a.im*evalT b.re)*y +
          evalT a.im*evalT b.im*(y*y) := by rw [hy];ring
      _ = _ := by ring

set_option maxRecDepth 4096 in
theorem rawBase (p : B[X]) : raw (base p)=evalT p := by
  change evalT p+evalT 0*y=evalT p
  simp

set_option maxRecDepth 4096 in
theorem rawUnit (a : center.primeCompl) : IsUnit (raw a) := by
  have ha : val a.val ≠ 0 := a.prop
  have h0 : down ((QuadraticAlgebra.norm a.val).coeff 0) ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, QuadraticAlgebra.norm_def]
    change down (a.val.re.eval 0) ≠ 0 at ha
    simp [ha]
  have hu := (rawBase (QuadraticAlgebra.norm a.val)).symm ▸ evalTUnit _ h0
  change IsUnit (raw (algebraMap B[X] A (QuadraticAlgebra.norm a.val))) at hu
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

def gluing : Stalk →+* W := IsLocalization.lift rawUnit
set_option maxRecDepth 4096 in
theorem glue (a : A) : gluing (j a)=raw a := IsLocalization.lift_eq rawUnit _

end
end F543Half.DOverlap
end

section
namespace F543Half.DOverlap
open Polynomial GoodTwo DLocalTwo DInfinity
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
noncomputable section
local instance : Invertible x := ix
local instance : Algebra Integral Rational := chartAlgebra

set_option maxRecDepth 4096 in
theorem homogenize (a : Integral) : ∃ (b : A) (n : ℕ), raw b*x^n=ρ a := by
  let m := a.re.natDegree
  let n := a.im.natDegree
  let p := a.re.reverse * X^(n+22)
  let q := a.im.reverse * X^m
  refine ⟨⟨p,q⟩,m+n+22,?_⟩
  have hr : a=affine a.re + affine a.im * z := by
    apply QuadraticAlgebra.ext
    · change a.re=a.re+(a.im*0+(X^43+5^80)*0*1)
      ring
    · change a.im=0+(a.im*1+0*0+(-9094947017729282379150390625)*0*1)
      ring
  have hh : ρ a=ψ a.re + ψ a.im*ρ z := by
    change ρ a=ρ (affine a.re)+ρ (affine a.im)*ρ z
    rw [←map_mul,←map_add,←hr]
  change (evalT p+evalT q*y)*x^(m+n+22)=ρ a
  unfold p q y
  rw [map_mul,map_pow,map_mul,map_pow,show evalT X=⅟x from eval₂_X _ _]
  have h1 (k : ℕ) : (⅟x)^k*x^k=1 := by rw [←mul_pow,invOf_mul_self,one_pow]
  calc
    _ = (evalT a.re.reverse*x^m)*((⅟x)^(n+22)*x^(n+22)) +
         (evalT a.im.reverse*x^n)*ρ z*((⅟x)^(m+22)*x^(m+22)) := by simp only [pow_add];ring
    _ = ρ a := by rw [h1,h1, mul_one,mul_one,show evalT a.re.reverse*x^m=ψ a.re from reflectX _,
                       show evalT a.im.reverse*x^n=ψ a.im from reflectX _,hh]

set_option maxRecDepth 4096 in
theorem scaledCover (w : W) : ∃ (b : Stalk) (u : W), IsUnit u ∧ gluing b=w*u := by
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq S w
  obtain ⟨b,n,he⟩ := homogenize a
  have hn := xUnit.pow n
  obtain ⟨y,hy⟩ := hn.exists_right_inv
  refine ⟨j b,ρ s*y, (IsLocalization.map_units W s).mul (isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans hy⟩),?_⟩
  rw [glue,← mul_assoc]
  change raw b=IsLocalization.mk' W a s * algebraMap Integral W s * y
  rw [IsLocalization.mk'_spec]
  change raw b=ρ a*y
  rw [← he,mul_assoc,hy,mul_one]

set_option maxRecDepth 4096 in
theorem glueContraction (J : Ideal W) : (J.comap gluing).map gluing = J := by
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl)
  intro w hw
  obtain ⟨b,u,hu,hb⟩ := scaledCover w
  apply (Ideal.mul_unit_mem_iff_mem _ hu).mp
  rw [←hb]
  exact Ideal.mem_map_of_mem _ (show gluing b ∈ J by rw [hb];exact J.mul_mem_right _ hw)

set_option maxRecDepth 4096 in
theorem satExtend {I : Ideal Integral} (hi : ∀ x : Integral, 2*x ∈ I → x ∈ I) :
    ∀ w : W, 2*w ∈ I.map ρ → w ∈ I.map ρ := by
  intro w hw
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq S w
  have hs : IsUnit (ρ s) := IsLocalization.map_units W s
  have he : IsLocalization.mk' W a s * ρ s=ρ a := IsLocalization.mk'_spec W a s
  have h := (I.map ρ).mul_mem_right (ρ s) hw
  rw [mul_assoc,he,←map_ofNat ρ 2,←map_mul] at h
  obtain ⟨b,hb,hh⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S W I (2*a)).mp h
  rw [mul_left_comm] at hh
  apply (Ideal.mul_unit_mem_iff_mem _ hs).mp
  rw [he]
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff S W I a).mpr ⟨b,hb,hi _ hh⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem onOverlap {I : Ideal Integral} (hi : ∀ x : Integral, 2*x ∈ I → x ∈ I) :
    (I.map ρ).IsPrincipal := by
  have hs : ∀ x : Stalk, 2*x ∈ (I.map ρ).comap gluing → x ∈ (I.map ρ).comap gluing := by
    intro x hx
    rw [Ideal.mem_comap,map_mul,map_ofNat] at hx
    exact satExtend hi _ hx
  have hh := (stalkPrincipal _ hs).map_ringHom gluing
  rwa [glueContraction] at hh

set_option maxRecDepth 4096 in
theorem principalAtInfinity (I : Ideal Rational) : ((I.comap inc).map ρ).IsPrincipal := by
  apply onOverlap
  intro x hx
  rw [Ideal.mem_comap,map_mul] at hx
  have h : IsUnit (inc 2) := by
    let _ := awayChart
    exact IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
  exact (I.unit_mul_mem_iff_mem h).mp hx

end
end F543Half.DOverlap
end

/- Adapted from Part083. -/
namespace F543Half.DOverlap
open Polynomial GoodTwo DLocalTwo DInfinity
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
noncomputable section
local instance : Algebra Integral Rational := chartAlgebra

set_option maxRecDepth 4096 in
theorem clearFinite (I L : Ideal Integral) (h : I.map ρ ≤ L.map ρ) :
    ∃ s : S, ∀ a ∈ I, s.val*a ∈ L := by
  let _ := integralNoetherian
  have hh : ∀ J : Ideal Integral, J.FG →
      (J.map ρ ≤ L.map ρ → ∃ s : S, ∀ a ∈ J, s.val*a ∈ L) := by
    apply Submodule.fg_induction
    · intro x hx
      have h1 : ρ x ∈ L.map ρ := hx (Ideal.mem_map_of_mem ρ
        (show x ∈ Ideal.span {x} from Ideal.subset_span (by simp)))
      obtain ⟨s,hs,h2⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S W L x).mp h1
      refine ⟨⟨s,hs⟩,?_⟩
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (show a ∈ Ideal.span {x} from ha)
      change s*(x*b) ∈ L
      rw [←mul_assoc]
      exact L.mul_mem_right _ h2
    · intro J K _ _ hJ hK hsup
      obtain ⟨s,hs⟩ := hJ ((Ideal.map_mono le_sup_left).trans hsup)
      obtain ⟨u,hu⟩ := hK ((Ideal.map_mono le_sup_right).trans hsup)
      refine ⟨s*u,?_⟩
      intro a ha
      obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
      change (s.val*u.val)*(b+c) ∈ L
      rw [mul_add,mul_comm s.val u.val, mul_assoc u.val s.val b,mul_comm u.val s.val,mul_assoc]
      exact L.add_mem (L.mul_mem_left _ (hs b hb)) (L.mul_mem_left _ (hu c hc))
  exact hh I (IsNoetherian.noetherian I) h

set_option maxRecDepth 4096 in
theorem clearGenerator (I : Ideal Integral) (h : (I.map ρ).IsPrincipal) :
    ∃ a ∈ I, ∃ p : B[X], p ∈ polyUnits ∧ ∀ b ∈ I, a ∣ affine p*b := by
  let y := Submodule.IsPrincipal.generator (I.map ρ)
  have hy : y ∈ I.map ρ := Submodule.IsPrincipal.generator_mem _
  obtain ⟨⟨⟨a,ha⟩,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff S W).mp hy
  have hI : I.map ρ = (Ideal.span {a}).map ρ := by
    rw [Ideal.map_span,Set.image_singleton]
    change y*ρ s=ρ a at he
    have hu : IsUnit (ρ s) := IsLocalization.map_units W s
    rw [←he,Ideal.span_singleton_mul_right_unit hu]
    exact (Ideal.span_singleton_generator _).symm
  obtain ⟨⟨b,⟨p,hp,rfl⟩⟩,hb⟩ := clearFinite I _ hI.le
  exact ⟨a,ha,p,hp,fun t ht => Ideal.mem_span_singleton.mp (hb t ht)⟩

set_option maxRecDepth 4096 in
theorem clearRational (I : Ideal Rational) :
    ∃ a ∈ I, ∃ p : B[X], p ∈ polyUnits ∧ ∀ x ∈ I, a ∣ inc (affine p)*x := by
  obtain ⟨b,hb,p,hp,hd⟩ := clearGenerator _ (principalAtInfinity I)
  refine ⟨inc b,hb,p,hp,?_⟩
  intro x hx
  obtain ⟨n,t,ht⟩ := denomChart x
  have ht' : t ∈ I.comap inc := by rw [Ideal.mem_comap,←ht];exact I.mul_mem_right _ hx
  have h := map_dvd inc (hd t ht')
  rw [map_mul,←ht,←mul_assoc] at h
  have hu : IsUnit (2:Rational) := by
    let _ := awayChart
    have he := IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
    rwa [map_ofNat] at he
  exact (hu.pow n).dvd_mul_right.mp h

set_option maxRecDepth 4096 in
theorem unitLC {b : B} (hb : down b ≠ 0) : IsUnit b := by
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq M b
  have ha : a ∈ M := by
    intro h
    apply hb
    apply (IsLocalization.lift_mk'_spec (S:=B) oddUnit a 0 s).mpr
    rw [mul_zero]
    exact h
  have hh : IsUnit (algebraMap ℤ B a) := IsLocalization.map_units B (⟨a,ha⟩ : M)
  rw [←IsLocalization.mk'_spec B a s] at hh
  exact isUnit_of_mul_isUnit_left hh

set_option maxRecDepth 4096 in
theorem clearMonic (I : Ideal Rational) :
    ∃ a ∈ I, ∃ p : B[X], p.Monic ∧ ∀ x ∈ I, a ∣ inc (affine p)*x := by
  obtain ⟨a,ha,p,hp,hd⟩ := clearRational I
  obtain ⟨c,hc⟩ := (unitLC (b:=p.leadingCoeff) hp).exists_right_inv
  refine ⟨a,ha,p*C c,?_,?_⟩
  · rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,hc]
  · intro t ht
    rw [map_mul,map_mul,mul_comm (inc (affine p)),mul_assoc]
    exact dvd_mul_of_dvd_right (hd t ht) _

set_option maxRecDepth 4096 in
theorem affineNe {p : B[X]} (hp : p.Monic) : inc (affine p) ≠ 0 := by
  intro h
  rw [←map_zero inc] at h
  exact hp.ne_zero (congrArg QuadraticAlgebra.re (incInj h))

set_option maxRecDepth 4096 in
theorem normalizeIdeal (I : Ideal Rational) (hi : I ≠ ⊥) :
    ∃ (J : Ideal Rational) (p : B[X]) (a : Rational),
      p.Monic ∧ inc (affine p) ∈ J ∧ a ≠ 0 ∧
      Ideal.span {a}*J = Ideal.span {inc (affine p)}*I := by
  let _ := rationalDomain
  obtain ⟨a,ha,p,hp,hd⟩ := clearMonic I
  let r := inc (affine p)
  have hn : a ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro t ht
    have hu := hd t ht
    rw [e,zero_dvd_iff] at hu
    exact (mul_eq_zero.mp hu).resolve_left (affineNe hp)
  let J := (Ideal.span {r}*I).colon {a}
  refine ⟨J,p,a,hp,?_,hn,?_⟩
  · exact Submodule.mem_colon_singleton.mpr (Ideal.mem_span_singleton_mul.mpr ⟨a,ha,rfl⟩)
  · apply Ideal.ext
    intro t
    rw [Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [mul_comm a z]
      exact Submodule.mem_colon_singleton.mp hz
    · intro ht
      obtain ⟨x,hx,rfl⟩ := Ideal.mem_span_singleton_mul.mp ht
      obtain ⟨b,hb⟩ := hd x hx
      refine ⟨b,Submodule.mem_colon_singleton.mpr ?_,hb.symm⟩
      change b*a ∈ Ideal.span {inc (affine p)}*I
      rw [mul_comm b a,←hb]
      exact Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩

end
end F543Half.DOverlap

/- Adapted from Part087. -/
noncomputable section
namespace F543Half.DPole
open Polynomial LocalTwo GoodTwo
open DOverlap (unitLC)
variable {x y : ℚ}

set_option maxRecDepth 4096 in
theorem unit_or_den (x : ℚ) :
    (∃ a : B, up a=x) ∨ ∃ n : ℕ, 0<n ∧ ∃ a : B, down a ≠ 0 ∧ x*2^n=up a := by
  classical
  let n := Nat.find (clearQ x)
  obtain ⟨a,ha⟩ := Nat.find_spec (clearQ x)
  change x*2^n=up a at ha
  by_cases hz : n=0
  · left;exact ⟨a,by simpa [hz] using ha.symm⟩
  right
  refine ⟨n,Nat.pos_of_ne_zero hz,a,?_,ha⟩
  intro h
  obtain ⟨b,hb⟩ := downKer.mp h
  have he : x*2^(n-1)=up b := by
    rw [hb,map_mul,map_ofNat] at ha
    apply mul_right_cancel₀ (by norm_num : (2:ℚ) ≠ 0)
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega),ha,mul_comm]
  exact (Nat.find_min (clearQ x) (show n-1 < n by omega)) ⟨b,he⟩

set_option maxRecDepth 4096 in
theorem inv_parameter (h : ¬∃ a : B, up a=x) : ∃ t : B, down t=0 ∧ x*up t=1 := by
  obtain ⟨n,hn,a,ha,he⟩ := (unit_or_den x).resolve_left h
  obtain ⟨b,hb⟩ := (unitLC ha).exists_right_inv
  refine ⟨2^n*b,?_,?_⟩
  · rw [map_mul,map_pow,map_ofNat,show (2:K)=0 by decide,zero_pow hn.ne',zero_mul]
  · rw [map_mul,map_pow,map_ofNat,←mul_assoc,he,←map_mul,hb,map_one]

set_option maxRecDepth 4096 in
theorem integral_root {t : B} {z : ℚ}
    (he : z^2+9094947017729282379150390625*(up t)^22*z=up t+5^80*(up t)^44) :
    ∃ l : B, up l=z ∧ l^2+9094947017729282379150390625*t^22*l=t+5^80*t^44 := by
  rcases unit_or_den z with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using he
  · have hu : a^2+9094947017729282379150390625*t^22*a*2^n=(t+5^80*t^44)*(2^n)^2 := by
      apply upInj
      simp only [map_add,map_mul,map_pow,map_ofNat,←heq]
      linear_combination (2^n)^2*he
    have hd := congrArg down hu
    simp only [map_pow,map_mul,map_add,map_ofNat,show (2:K)=0 by decide,zero_pow hn.ne',
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
    exact False.elim (pow_ne_zero 2 ha hd)

set_option maxRecDepth 4096 in
theorem prime_two : Prime (2:B) := by
  have h2 : (2:B) ≠ 0 := by
    intro h
    have he := congrArg up h
    rw [map_ofNat,map_zero] at he
    norm_num at he
  refine ⟨h2,?_,?_⟩
  · intro h
    have hn := (h.map down).ne_zero
    exact hn (by rw [map_ofNat];decide)
  · intro a b h
    rw [←downKer,map_mul,mul_eq_zero] at h
    exact h.imp downKer.mp downKer.mp

set_option maxRecDepth 4096 in
theorem max_order {l : B} (h0 : l ≠ 0) (h : down l = 0) :
    ∃ k : ℕ, 0<k ∧ ∃ e : B, down e ≠ 0 ∧ l=2^k*e := by
  obtain ⟨e,he,he'⟩ := (FiniteMultiplicity.of_prime_left prime_two h0).exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity 2 l,?_,e,mt downKer.mp he',he⟩
  by_contra! hh
  rw [Nat.eq_zero_of_le_zero hh,pow_zero,one_mul] at he
  exact he' (downKer.mp (by rwa [←he]))

set_option maxRecDepth 4096 in
theorem pole_parameters (h : ¬∃ a : B, up a=x) (hy : y^2+9094947017729282379150390625*y=x^43+5^80) :
    ∃ t l w : B, down t=0 ∧ x*up t=1 ∧ y=up l*x^22 ∧
      l^2+9094947017729282379150390625*t^22*l=t+5^80*t^44 ∧ down l=0 ∧ down w=0 ∧ t=l*w ∧
      ∃ k : ℕ, 0<k ∧ ∃ e : B, down e ≠ 0 ∧ l=2^k*e := by
  obtain ⟨t,ht,hx⟩ := inv_parameter h
  have ht0 : t ≠ 0 := by intro hh;rw [hh,map_zero,mul_zero] at hx;exact zero_ne_one hx
  have he : (y*(up t)^22)^2 + 9094947017729282379150390625*(up t)^22*(y*(up t)^22)=up t+5^80*(up t)^44 := by
    have h0 : x^43*(up t)^44=up t := by rw [pow_succ (up t) 43,←mul_assoc,←mul_pow,hx,one_pow,one_mul]
    linear_combination (up t)^44*hy+h0
  obtain ⟨l,hl,heq⟩ := integral_root he
  have hd := congrArg down heq
  simp only [map_add,map_mul,map_pow,ht,zero_pow (by decide : 22 ≠ 0),zero_pow (by decide : 44 ≠ 0),
    mul_zero,zero_mul,add_zero] at hd
  have hl0 : down l=0 := by by_contra hh; exact pow_ne_zero 2 hh hd
  obtain ⟨c,hc⟩ := (unitLC (b:=1+5^80*t^43) (by rw [map_add,map_one,map_mul,map_pow,
    map_pow,ht,zero_pow (by decide),mul_zero,add_zero];exact one_ne_zero)).exists_right_inv
  let w := (l+9094947017729282379150390625*t^22)*c
  have hw : down w=0 := by
    rw [show w=(l+9094947017729282379150390625*t^22)*c by rfl,map_mul,map_add,map_mul,map_pow,ht,hl0,
      zero_pow (by decide),mul_zero,add_zero,zero_mul]
  have htw : t=l*w := by
    unfold w
    linear_combination -c*heq-t*hc
  have hn : l ≠ 0 := by intro h0;apply ht0;rw [htw,h0,zero_mul]
  refine ⟨t,l,w,ht,hx,?_,heq,hl0,hw,htw,max_order hn hl0⟩
  rw [hl,mul_assoc,←mul_pow,mul_comm (up t),hx,one_pow,mul_one]

end F543Half.DPole
end

/- Adapted from Part088. -/
namespace F543Half.DOverlap
open Polynomial GoodTwo DLocalTwo DInfinity
open LocalTwo (B)

noncomputable section
local instance : Algebra Integral Rational := chartAlgebra

set_option maxRecDepth 4096 in
theorem dividePrincipal {D : Type*} [CommRing D] [IsDomain D] (I : Ideal D) {a s : D}
    (ha : a ≠ 0) (hs : s ≠ 0) (h : Ideal.span {a}*I=Ideal.span {s}) :
    ∃ t : D, t ≠ 0 ∧ I=Ideal.span {t} := by
  have hh : s ∈ Ideal.span {a}*I := by rw [h];exact Ideal.subset_span (by simp)
  obtain ⟨t,_,ht⟩ := Ideal.mem_span_singleton_mul.mp hh
  refine ⟨t,fun e => hs (by rw [←ht,e,mul_zero]),?_⟩
  apply (Ideal.span_singleton_mul_left_inj ha).mp
  rw [mul_comm I,h,Ideal.span_singleton_mul_span_singleton,mul_comm t,ht]

def HasHalf (I : Ideal Rational) : Prop :=
  ∃ (J : Ideal Rational) (s : Rational), s ≠ 0 ∧ I * J^2 = Ideal.span {s}

def Good (I : Ideal Rational) : Prop :=
  ∃ p : B[X], p.Monic ∧ inc (affine p) ∈ I

set_option maxRecDepth 4096 in
theorem Good.nonzero {I : Ideal Rational} (hi : Good I) : I ≠ ⊥ := by
  obtain ⟨p,hp,hm⟩ := hi
  rintro he
  rw [he,Submodule.mem_bot] at hm
  exact affineNe hp hm

set_option maxRecDepth 4096 in
theorem Good.mul {I J : Ideal Rational} (hi : Good I) (hj : Good J) : Good (I*J) := by
  obtain ⟨p,hp,hm⟩ := hi
  obtain ⟨q,hq,hn⟩ := hj
  refine ⟨p*q,hp.mul hq,?_⟩
  rw [map_mul,map_mul]
  exact Ideal.mul_mem_mul hm hn

set_option maxRecDepth 4096 in
theorem normalizedHalf (I : Ideal Rational) (hi : Good I) (h : HasHalf I) :
    ∃ (L : Ideal Rational) (s : Rational), Good L ∧ s ≠ 0 ∧ Good (Ideal.span {s}) ∧
      L^2=Ideal.span {s}*I := by
  let _ := rationalDomain
  obtain ⟨J,s,hs,he⟩ := h
  have hj : J ≠ ⊥ := by
    intro e
    rw [e,sq,Ideal.bot_mul,Ideal.mul_bot] at he
    exact hs (Ideal.span_singleton_eq_bot.mp he.symm)
  obtain ⟨K,p,a,hp,hm,ha,hk⟩ := normalizeIdeal J hj
  have hg : Good K := ⟨p,hp,hm⟩
  let t := inc (affine p)
  have hr : Ideal.span {a^2}*(I*K^2) = Ideal.span {t^2*s} := by
    calc
      _ = I*(Ideal.span {a}*K)^2 := by rw [←Ideal.span_singleton_pow];ring
      _ = I*(Ideal.span {t}*J)^2 := by rw [hk]
      _ = Ideal.span {t}^2*(I*J^2) := by ring
      _ = _ := by rw [he,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]
  obtain ⟨r,hr0,hr⟩ := dividePrincipal _ (pow_ne_zero 2 ha) (mul_ne_zero (pow_ne_zero 2 (affineNe hp)) hs) hr
  refine ⟨I*K,r,hi.mul hg,hr0,?_,?_⟩
  · rw [←hr,sq]
    exact hi.mul (hg.mul hg)
  · rw [←hr];ring

set_option maxRecDepth 4096 in
theorem redZero {x : Integral} : DLocalTwo.red x=0 ↔ 2 ∣ x := by
  rw [←RingHom.mem_ker,redKer,Ideal.mem_span_singleton]

set_option maxRecDepth 4096 in
theorem primitiveGenerator {s : Rational} (hs : s ≠ 0) :
    ∃ u : Integral, DLocalTwo.red u ≠ 0 ∧ Ideal.span {s}=Ideal.span {inc u} := by
  let _ := integralDomain
  let _ := integralNoetherian
  let _ := rationalDomain
  let _ := awayChart
  obtain ⟨n,x,hx⟩ := denomChart s
  have hu : IsUnit (2:Rational) := by
    have he := IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
    rwa [map_ofNat] at he
  have hn : x ≠ 0 := by
    intro e
    rw [e,map_zero] at hx
    exact mul_ne_zero hs (hu.pow n).ne_zero hx
  have hd : FiniteMultiplicity (2:Integral) x := by
    by_contra h
    unfold FiniteMultiplicity at h
    push Not at h
    have he : x ∈ ⨅ k : ℕ, RingHom.ker DLocalTwo.red^k := by
      rw [Submodule.mem_iInf]
      intro k
      rw [redKer,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      cases k with
      | zero => simp
      | succ k => exact h k
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top DLocalTwo.red),Submodule.mem_bot] at he
    exact hn he
  obtain ⟨u,he,ho⟩ := hd.exists_eq_pow_mul_and_not_dvd
  refine ⟨u,mt redZero.mp ho,?_⟩
  rw [he,map_mul,map_pow,map_ofNat] at hx
  rw [←Ideal.span_singleton_mul_right_unit (x:=s) (hu.pow n),hx,
      Ideal.span_singleton_mul_left_unit (hu.pow _)]

set_option maxRecDepth 4096 in
theorem contractPrimitive {u : Integral} (hu : DLocalTwo.red u ≠ 0) :
    (Ideal.span {inc u}).comap inc=Ideal.span {u} := by
  let _ := integralDomain
  let _ := ASDomain chartTwentyThree
  apply Ideal.ext
  intro t
  rw [Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  refine ⟨?_,map_dvd inc⟩
  rintro ⟨x,hx⟩
  obtain ⟨n,b,hb⟩ := denomChart x
  have e : t*2^n=u*b := by apply incInj;rw [map_mul,map_mul,map_pow,map_ofNat,hx,mul_assoc,hb]
  clear x hx hb
  induction n generalizing b with
  | zero => exact ⟨b,by simpa using e⟩
  | succ n ih =>
    have hd : 2 ∣ u*b := by rw [←e,pow_succ (2:Integral) n,←mul_assoc];exact dvd_mul_left _ _
    rw [← redZero,map_mul] at hd
    obtain ⟨d,rfl⟩ := redZero.mp ((mul_eq_zero.mp hd).resolve_left hu)
    apply ih d
    apply mul_right_cancel₀ twoNe
    rw [pow_succ (2:Integral) n,←mul_assoc, mul_comm (2:Integral) d,←mul_assoc] at e
    exact e

set_option maxRecDepth 4096 in
theorem integralHalf (I : Ideal Rational) (hi : Good I) (h : HasHalf I) :
    ∃ (L : Ideal Rational) (u : Integral), Good L ∧ DLocalTwo.red u ≠ 0 ∧
      (∃ p : B[X], p.Monic ∧ u ∣ affine p) ∧
      (L.comap inc)^2=Ideal.span {u}*(I.comap inc) := by
  obtain ⟨L,s,hL,hs,⟨p,hp,hp'⟩,he⟩ := normalizedHalf I hi h
  obtain ⟨u,hu,hg⟩ := primitiveGenerator hs
  refine ⟨L,u,hL,hu,⟨p,hp,?_⟩,?_⟩
  · rw [←Ideal.mem_span_singleton,←contractPrimitive hu,Ideal.mem_comap,←hg]
    exact hp'
  · rw [←contractPow,he,contractMul,hg,contractPrimitive hu]

end
end F543Half.DOverlap

/- Adapted from Part093. -/
noncomputable section
namespace F543Half.DPole
open Polynomial GoodTwo F543Profile
open LocalTwo (B up down)
open DOverlap (unitLC)

def base : B[X] := X^43+5^80

def err (t w : B) : B[X] :=
  5^80*C w*X*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5+(C t*X)^6+(C t*X)^7+(C t*X)^8+(C t*X)^9+(C t*X)^10+(C t*X)^11+(C t*X)^12+(C t*X)^13+(C t*X)^14+(C t*X)^15+(C t*X)^16+(C t*X)^17+(C t*X)^18+(C t*X)^19+(C t*X)^20) +
  (5^80*C w*(C t)^21-9094947017729282379150390625)*X^22*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5+(C t*X)^6+(C t*X)^7+(C t*X)^8+(C t*X)^9+(C t*X)^10+(C t*X)^11+(C t*X)^12+(C t*X)^13+(C t*X)^14+(C t*X)^15+(C t*X)^16+(C t*X)^17+(C t*X)^18+(C t*X)^19+(C t*X)^20+(C t*X)^21)

def raw (t l w : B) := base + C l*err t w

variable {t l w : B}

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem cover (htw : t=l*w) (he : l^2+9094947017729282379150390625*t^22*l=t+5^80*t^44) :
    (1-C t*X)*raw t l w = X^43+5^80-9094947017729282379150390625*C l*X^22-(C l)^2*X^44 := by
  have he' := congrArg (C : B →+* B[X]) he
  simp only [map_pow,map_add,map_mul,map_ofNat] at he'
  have ht : C t=C l*C w := by rw [htw,map_mul]
  unfold raw err base
  rw [ht] at he' ⊢
  linear_combination X^44*he'

set_option maxRecDepth 4096 in
theorem err_reduction (ht : down t=0) (hw : down w=0) :
    (err t w).map down = (X:K[X])^22 := by
  simp only [err,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_ofNat,map_C,map_X,ht,hw,map_zero,mul_zero,zero_mul,
    zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 5 ≠ 0), zero_pow (by decide : 6 ≠ 0), zero_pow (by decide : 7 ≠ 0), zero_pow (by decide : 8 ≠ 0), zero_pow (by decide : 9 ≠ 0), zero_pow (by decide : 10 ≠ 0), zero_pow (by decide : 11 ≠ 0),zero_pow (by decide : 12 ≠ 0),zero_pow (by decide : 13 ≠ 0),zero_pow (by decide : 14 ≠ 0),zero_pow (by decide : 15 ≠ 0),zero_pow (by decide : 16 ≠ 0),zero_pow (by decide : 17 ≠ 0),zero_pow (by decide : 18 ≠ 0),zero_pow (by decide : 19 ≠ 0),zero_pow (by decide : 20 ≠ 0),zero_pow (by decide : 21 ≠ 0),add_zero,mul_one]
  rw [←map_ofNat (C : K →+* K[X]) 9094947017729282379150390625,show (9094947017729282379150390625:K)=1 by decide,map_one]
  have hn : (-1 : K[X]) = 1 := by
    rw [←map_one (C : K →+* K[X]),←map_neg,show (-1:K)=1 by decide]
  rw [zero_sub,hn,one_mul,zero_add]

set_option maxRecDepth 4096 in
theorem base_coeff : base.coeff 43 = 1 := by
  rw [base,coeff_add,coeff_X_pow_self,←map_ofNat (C : B →+* B[X]) 5,←map_pow,coeff_C]
  norm_num

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem raw_degree (t l w : B) : (raw t l w).natDegree ≤ 43 := by
  unfold raw base err
  compute_degree

set_option maxRecDepth 4096 in
theorem err_top (ht : down t=0) (hw : down w=0) : down ((err t w).coeff 43)=0 := by
  rw [← coeff_map,err_reduction ht hw,coeff_X_pow];decide

set_option maxRecDepth 4096 in
theorem normal (ht : down t=0) (hw : down w=0)
    {k : ℕ} {e : B} (he : down e ≠ 0) (hl : l=2^k*e) :
    ∃ c : B, IsUnit c ∧ (C c*raw t l w).Monic ∧
      (C c*raw t l w).natDegree=43 ∧ Perturb down k 43 21 (C c*raw t l w) base := by
  have hq := err_top ht hw
  have hu : down (1+l*(err t w).coeff 43)=1 := by rw [map_add,map_mul,hq,mul_zero,add_zero,map_one]
  obtain ⟨c,hc⟩ := (unitLC (by rw [hu];exact one_ne_zero)).exists_left_inv
  have hc1 : down c=1 := by
    have h := congrArg down hc
    rwa [map_mul,hu,mul_one,map_one] at h
  have hcu := unitLC (by rw [hc1];exact one_ne_zero)
  have hm : (C c*raw t l w).coeff 43 = 1 := by
    rw [coeff_C_mul,raw,coeff_add,coeff_C_mul,base_coeff,hc]
  have hd : (C c*raw t l w).natDegree ≤ 43 := by
    rw [natDegree_C_mul hcu.ne_zero];exact raw_degree _ _ _
  refine ⟨c,hcu,monic_of_natDegree_le_of_coeff_eq_one 43 hd hm,?_,?_⟩
  · exact hd.antisymm (le_natDegree_of_ne_zero (by rw [hm];exact one_ne_zero))
  let E := C e*C c*(err t w-C ((err t w).coeff 43)*base)
  have her : E.map down = X^22 := by
    have h1 : down e=1 := (by decide : ∀ x : K, x ≠ 0 → x = 1) _ he
    rw [show E=C e*C c*(err t w-C ((err t w).coeff 43)*base) by rfl,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_mul,map_C,map_C,map_C,h1,hc1,hq,
      map_zero,map_one,zero_mul,sub_zero,one_mul,one_mul,err_reduction ht hw]
  refine ⟨E,?_,by rw [her];exact pow_ne_zero _ X_ne_zero,by rw [her,natDegree_X_pow]⟩
  have heq := congrArg (C : B →+* B[X]) hc
  rw [hl] at heq
  simp only [map_mul,map_add,map_pow,map_one,map_ofNat] at heq
  unfold E raw
  rw [hl,map_mul,map_pow,map_ofNat]
  linear_combination base*heq

end F543Half.DPole
end

/- Adapted from Part094. -/
namespace F543Half.DOverlap
open Polynomial GoodTwo DLocalTwo
open LocalTwo (B)
noncomputable section

/- Stop at the first ideal which cannot be halved, or at the requested depth. -/
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem maximal (k : ℕ) (I : Ideal Rational) (hi : Good I) :
    ∃ (n : ℕ) (L : Ideal Rational) (u : Integral),
      n ≤ k ∧ (n=k ∨ ¬ HasHalf L) ∧ Good L ∧ DLocalTwo.red u ≠ 0 ∧
      (∃ p : B[X], p.Monic ∧ u ∣ affine p) ∧
      (L.comap inc)^(2^n) = Ideal.span {u} * (I.comap inc) := by
  let _ := ASDomain chartTwentyThree
  induction k generalizing I with
  | zero =>
    refine ⟨0,I,1,le_rfl,Or.inl rfl,hi,by simp,⟨1,monic_one,one_dvd _⟩,?_⟩
    rw [pow_zero,pow_one,Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.top_mul]
  | succ k ih =>
    by_cases h : HasHalf I
    · obtain ⟨J,v,hJ,hv,⟨p,hp,hvp⟩,hstep⟩ := integralHalf I hi h
      obtain ⟨n,L,u,hn,hstop,hL,hu,⟨q,hq,huq⟩,hit⟩ := ih J hJ
      refine ⟨n+1,L,u^2*v,Nat.succ_le_succ hn,hstop.imp_left (fun e => by omega),
        hL,?_,⟨q^2*p,(hq.pow _).mul hp,?_⟩,?_⟩
      · rw [map_mul,map_pow];exact mul_ne_zero (pow_ne_zero 2 hu) hv
      · rw [map_mul,map_pow];exact mul_dvd_mul (pow_dvd_pow_of_dvd huq _) hvp
      · rw [pow_succ (2:ℕ) n,pow_mul,hit,mul_pow,hstep,
          ←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_pow]
        ring
    · refine ⟨0,I,1,Nat.zero_le _,Or.inr h,hi,by simp,⟨1,monic_one,one_dvd _⟩,?_⟩
      rw [pow_zero,pow_one,Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.top_mul]

end
end F543Half.DOverlap

/- Adapted from Part095. -/
namespace F543Half.DOverlap
open Polynomial GoodTwo DLocalTwo F543BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

open DCommon (qaBounds fiberBounds)

set_option maxRecDepth 4096 in
theorem integralBounds (z : Integral) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  apply qaBounds
  · rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  · rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow]
    exact monic_X_pow_add_C _ (by decide)
  · rw [natDegree_neg,←map_ofNat (C : B →+* B[X]) 9094947017729282379150390625,natDegree_C];decide

set_option maxRecDepth 4096 in
theorem redNorm (z : Integral) : (DLocalTwo.red z).norm=downP z.norm := by
  have hre : (DLocalTwo.red z).re=downP z.re := by
    change downP z.re-0*downP z.im=_
    ring
  have him : (DLocalTwo.red z).im=downP z.im := rfl
  have h5 : (5:K[X])=1 := by
    rw [← map_ofNat (C : K →+* K[X]) 5,show (5:K)=1 by decide,map_one]
  have h6 : -(9094947017729282379150390625:K[X])=1 := by
    rw [← map_ofNat (C : K →+* K[X]) 9094947017729282379150390625,←map_neg,show (-(9094947017729282379150390625:K))=1 by decide,map_one]
  simp only [QuadraticAlgebra.norm_def,hre,him,map_add,map_mul,map_neg,map_ofNat,
     map_sub,map_pow,show downP X=X from Polynomial.map_X _,h5,h6,one_pow]

set_option maxRecDepth 4096 in
theorem normUnit {u : Integral} {p : B[X]} (hp : p.Monic) (hu : u ∣ affine p) :
    IsUnit u.norm.leadingCoeff := by
  have h := map_dvd QuadraticAlgebra.norm hu
  unfold affine at h
  rw [QuadraticAlgebra.norm_algebraMap] at h
  obtain ⟨v,hv⟩ := h
  have hc := (hp.pow 2).leadingCoeff
  rw [hv,leadingCoeff_mul] at hc
  exact isUnit_of_mul_isUnit_left (by rw [hc];exact isUnit_one : IsUnit (u.norm.leadingCoeff*v.leadingCoeff))

set_option maxRecDepth 4096 in
theorem redNormDegree {u : Integral} (hu : IsUnit u.norm.leadingCoeff) :
    (DLocalTwo.red u).norm.natDegree=u.norm.natDegree := by
  rw [redNorm]
  exact natDegree_map_eq_of_isUnit_leadingCoeff down hu

set_option maxRecDepth 4096 in
theorem lowLift (g : Fiber) : ∃ k : Integral, DLocalTwo.red k=g ∧ k.norm.natDegree ≤ g.norm.natDegree := by
  obtain ⟨a,ha,ha'⟩ := exists_degree_eq_of_mem_lifts (mem_lifts_of_surjective downSurj g.re)
  obtain ⟨b,hb,hb'⟩ := exists_degree_eq_of_mem_lifts (mem_lifts_of_surjective downSurj g.im)
  refine ⟨⟨a,b⟩,QuadraticAlgebra.ext ?_ hb,?_⟩
  · change downP a-0*downP b=g.re
    rw [zero_mul,sub_zero];exact ha
  · rw [integralBounds]
    have hh := (fiberBounds g _).mp le_rfl
    change Bounded _ a b
    unfold Bounded Weight at *
    rw [natDegree_eq_of_degree_eq ha',natDegree_eq_of_degree_eq hb']
    exact ⟨hh.1.imp_left (fun h => degree_eq_bot.mp (ha'.trans (degree_eq_bot.mpr h))),
      hh.2.imp_left (fun h => degree_eq_bot.mp (hb'.trans (degree_eq_bot.mpr h)))⟩

end
end F543Half.DOverlap

/- Adapted from Part097. -/
section
namespace F543Half.DOverlap
open Polynomial GoodTwo DLocalTwo F543BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

set_option maxRecDepth 4096 in
theorem redPow {m : ℕ} (hm : 0 < m) (e : Integral) : DLocalTwo.red (2^m*e) = 0 := by
  rw [redZero]
  exact dvd_mul_of_dvd_left (dvd_pow_self (2:Integral) hm.ne') _

set_option maxRecDepth 4096 in
theorem fiber_le {g l : Fiber} (hl : l ≠ 0) (he : Ideal.span {l} ≤ Ideal.span {g}) :
    g.norm.natDegree ≤ l.norm.natDegree := by
  obtain ⟨r,hr⟩ := (show g ∣ l from Ideal.span_singleton_le_span_singleton.mp he)
  have hn : g.norm*r.norm ≠ 0 := by rw [← map_mul,←hr];exact ASNormNe chartTwentyThree hl
  rw [hr,map_mul,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _

set_option maxRecDepth 4096 in
theorem fiber_degree {g l : Fiber} (hg : g ≠ 0) (hl : l ≠ 0) (he : Ideal.span {g}=Ideal.span {l}) :
    g.norm.natDegree=l.norm.natDegree :=
  le_antisymm (fiber_le hl he.ge) (fiber_le hg he.le)

local instance : IsDomain F543Residue.Special.S := F543Residue.Special.domain
noncomputable abbrev exponent := Nat.card (ClassGroup F543Residue.Special.S)

set_option maxRecDepth 4096 in
theorem exponent_odd : Odd exponent := F543Residue.Special.odd_card

def Approx (I : Ideal Integral) (M n : ℕ) : Prop :=
    ∃ k : Integral, DLocalTwo.red k ≠ 0 ∧ k.norm.natDegree ≤ M ∧
      ∃ t ∈ I^exponent, ∃ e : Integral, k=t+2^n*e

set_option maxRecDepth 4096 in
theorem first (I : Ideal Integral) (g : Fiber) (hg : g ≠ 0)
    (he : (I.map DLocalTwo.red)^exponent=Ideal.span {g}) : Approx I g.norm.natDegree 1 := by
  obtain ⟨k,hk,hN⟩ := lowLift g
  have hh : g ∈ (I^exponent).map DLocalTwo.red := by rw [Ideal.map_pow,he];exact Ideal.subset_span (by simp)
  obtain ⟨t,ht,ht'⟩ := (Ideal.mem_map_iff_of_surjective DLocalTwo.red redSurj).mp hh
  obtain ⟨e,ha⟩ := redZero.mp (show DLocalTwo.red (k-t)=0 by rw [map_sub,hk,ht',sub_self])
  refine ⟨k,by rw [hk];exact hg,hN,t,ht,e,?_⟩
  rw [pow_one];linear_combination ha

end
end F543Half.DOverlap
end

section
namespace F543Half.DOverlap
open Polynomial GoodTwo DLocalTwo F543BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

set_option maxRecDepth 4096 in
theorem powerApprox (I : Ideal Integral) {k t e : Integral} (ht : t ∈ I)
    (he : k=t+2*e) (n : ℕ) :
    ∃ q ∈ I^(2^n), ∃ c : Integral, k^(2^n)=q+2^(n+1)*c := by
  induction n with
  | zero => exact ⟨t,by simpa, e,by simpa⟩
  | succ n ih =>
    obtain ⟨q,hq,c,hc⟩ := ih
    rw [pow_succ (2:ℕ) n,pow_mul,pow_mul]
    exact square_lift _ (Nat.succ_pos n) hq hc

set_option maxRecDepth 4096 in
theorem residuePrincipal (I : Ideal Rational) (hi : Good I) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map DLocalTwo.red)^exponent=Ideal.span {g} := by
  let _ := ASDomain chartTwentyThree
  let _ := integralNoetherian
  let _ := integralDomain
  let _ := chartAlgebra
  let _ := awayChart
  exact F543Residue.Special.odd_principal _ (underNonzero redKer hi.nonzero)

end
end F543Half.DOverlap
end

/- Adapted from Part098. -/
namespace F543Half.DOverlap
open Polynomial DLocalTwo F543Profile
open LocalTwo (B)

set_option maxRecDepth 4096 in
theorem norm_error (G t e : Integral) (r : ℕ) (h : G = t+2^r*e) :
    ∃ W : B[X], G.norm = t.norm + 2^r*W := by
  rw [←map_ofNat affine 2,←map_pow] at h
  have hre : G.re = t.re+2^r*e.re := by
    rw [h]
    change t.re + (2^r*e.re+(X^43+5^80)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  have him : G.im = t.im+2^r*e.im := by
    rw [h]
    change t.im + (2^r*e.im+0*e.re+(-9094947017729282379150390625)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  refine ⟨2*t.re*e.re - 9094947017729282379150390625*(t.re*e.im+t.im*e.re) - 2*(X^43+5^80)*t.im*e.im + 2^r*e.norm,?_⟩
  simp only [QuadraticAlgebra.norm_def,hre,him]
  ring

set_option maxRecDepth 4096 in
theorem close_constant_mul {q F T : B[X]} (hq : q.Monic) (hF : F.natDegree ≤ q.natDegree)
    (hd : q ∣ T) {r : ℕ} {W : B[X]} (h : F = T + 2^r*W) :
    ∃ c : B, ∃ R : B[X], F = C c*q + 2^r*R := by
  have hd0 : (F /ₘ q).natDegree = 0 := by
    rw [natDegree_divByMonic F hq,Nat.sub_eq_zero_of_le hF]
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd0
  have hmod : F %ₘ q = 2^r*(W %ₘ q) := by
    rw [h, add_modByMonic, (modByMonic_eq_zero_iff_dvd hq).mpr hd,zero_add,
      ← map_ofNat (C:B →+* B[X]) 2,←map_pow,C_mul',C_mul',smul_modByMonic]
  refine ⟨c,W %ₘ q,?_⟩
  rw [hc,←hmod,mul_comm,add_comm,modByMonic_add_div]

set_option maxRecDepth 4096 in
theorem normCoeff (G H t e : Integral) (q : B[X]) (ε : B) (k : ℕ)
    (hq : q.Monic) (hG : G.norm.natDegree ≤ q.natDegree) (hd : q ∣ t.norm)
    (h : G=t+2^(k+1)*e) (hTop : TopAgree k q.natDegree H.norm G.norm)
    (hε : H.norm.coeff q.natDegree=ε) :
    TopAgree k q.natDegree H.norm (C ε*q) := by
  obtain ⟨W,hw⟩ := norm_error G t e (k+1) h
  obtain ⟨c,R,hc⟩ := close_constant_mul hq hG hd hw
  have hu := hTop.trans (top_of_deep (by omega) hc)
  have he := hu q.natDegree (by omega)
  rw [hε,coeff_C_mul,hq.coeff_natDegree,mul_one] at he
  apply hu.trans
  intro i _
  rw [coeff_C_mul,coeff_C_mul,←sub_mul]
  exact dvd_mul_of_dvd_left (dvd_sub_comm.mp he) _

end F543Half.DOverlap

/- Adapted from Part102. -/
namespace F543Half.DOverlap
open Polynomial GoodTwo DLocalTwo F543BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

set_option maxRecDepth 4096 in
theorem baseZero : CharZero B := by
  constructor
  intro m n h
  have hh := congrArg LocalTwo.up h
  rw [map_natCast,map_natCast] at hh
  exact Nat.cast_injective hh
local instance : CharZero B := baseZero

def Near (I : Ideal Integral) (k : ℕ) (H : Integral) :=
  ∃ t ∈ I, ∃ e : Integral, H=t+2^k*e

variable {I : Ideal Integral} {n m k : ℕ} {H G Y : Integral}

set_option maxRecDepth 4096 in
theorem Near.zero (I : Ideal Integral) (n : ℕ) : Near I n 0 :=
  ⟨0,I.zero_mem,0,by rw [mul_zero,add_zero]⟩

set_option maxRecDepth 4096 in
theorem Near.weaken (h : Near I n H) (h' : m ≤ n) : Near I m H := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨d,hd⟩ := pow_dvd_pow (2:Integral) h'
  exact ⟨t,ht,d*e,by rw [he,hd,mul_assoc]⟩

set_option maxRecDepth 4096 in
theorem Near.sub (h : Near I n H) (h' : Near I n G) : Near I n (H-G) := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨u,hu,d,hd⟩ := h'
  exact ⟨t-u,I.sub_mem ht hu,e-d,by rw [he,hd];ring⟩

set_option maxRecDepth 4096 in
theorem Near.compose (h : Near I (n+1) H) (h' : Near I n G) :
    Near I (n+1) (H+2*G) := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨u,hu,d,hd⟩ := h'
  exact ⟨t+2*u,I.add_mem ht (I.mul_mem_left _ hu),e+d,
    by rw [he,hd,pow_succ (2:Integral) n];ring⟩

set_option maxRecDepth 4096 in
theorem Near.of_double (h : Near I (n+1) (2*H)) (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I) :
    Near I n H := by
  obtain ⟨t,ht,e,he⟩ := h
  refine ⟨H-2^n*e,hs _ ?_,e,by ring⟩
  rw [mul_sub,←mul_assoc,←pow_succ' (2:Integral) n,he,add_sub_cancel_right]
  exact ht

set_option maxRecDepth 4096 in
theorem Near.redmem (h : Near I n H) (hn : 0 < n) : DLocalTwo.red H ∈ I.map DLocalTwo.red := by
  obtain ⟨t,ht,e,he⟩ := h
  rw [he,map_add,redPow hn,add_zero]
  exact Ideal.mem_map_of_mem DLocalTwo.red ht

set_option maxRecDepth 4096 in
theorem Near.fixed {g : Fiber} (h : Near I n H) (hn : 0 < n)
    (he : I.map DLocalTwo.red=Ideal.span {g})
    (hr : DLocalTwo.red H ≠ 0) (hb : H.norm.natDegree ≤ g.norm.natDegree) :
    DLocalTwo.red H = g := by
  have hh := h.redmem hn
  rw [he,Ideal.mem_span_singleton] at hh
  obtain ⟨r,hrr⟩ := hh
  have hm := ASNormNe chartTwentyThree hr
  have hg := congrArg QuadraticAlgebra.norm hrr
  rw [map_mul] at hg
  have h0 := mul_ne_zero_iff.mp (hg ▸ hm : g.norm*r.norm ≠ 0)
  have h1 := congrArg natDegree hg
  rw [natDegree_mul h0.1 h0.2] at h1
  have h2 : (DLocalTwo.red H).norm.natDegree ≤ H.norm.natDegree := by
    rw [redNorm];exact natDegree_map_le
  have hd : r.norm.natDegree=0 := by omega
  have hu : IsUnit r := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
    obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd
    exact Polynomial.isUnit_iff.mpr ⟨c,isUnit_iff_ne_zero.mpr
      (fun e => h0.2 (by rw [←hc,e,map_zero])),hc⟩
  rw [hrr,LocalTwo.dfiber_unit hu,mul_one]

set_option maxRecDepth 4096 in
theorem decompose {H G E : Integral} (he : G=H+2^k*E) :
    G.re=H.re+2^k*E.re ∧ G.im=H.im+2^k*E.im := by
  rw [he,←map_ofNat affine 2,←map_pow]
  change H.re+(2^k*E.re+(X^43+5^80)*0*E.im)=_ ∧
    H.im+(2^k*E.im+0*E.re+(-9094947017729282379150390625)*0*E.im)=_
  simp

set_option maxRecDepth 4096 in
theorem halveBudget {R : Integral} (hH : H.norm.natDegree ≤ m)
    (hG : G.norm.natDegree ≤ m) (hr : H-G=2*R) : R.norm.natDegree ≤ m := by
  have he : H=G+2^1*R := by rw [pow_one];linear_combination hr
  have hc := decompose he
  rw [integralBounds] at hH hG ⊢
  exact F543Profile.bounded_diff hG hH hc.1 hc.2

set_option maxRecDepth 4096 in
theorem combineBudget {R : Integral} (hG : G.norm.natDegree ≤ m)
    (hR : R.norm.natDegree ≤ m) : (G+2*R).norm.natDegree ≤ m := by
  have hc := decompose (show G+2*R=G+2^1*R by rw [pow_one])
  rw [integralBounds] at hG hR ⊢
  rw [hc.1,hc.2]
  have h2 : Weight 0 0 ((2:B[X])^1) := by
    right;rw [pow_one,← map_ofNat (C:B →+* B[X]) 2,natDegree_C]
  constructor
  · exact add_weight hG.1 (by simpa using mul_weight h2 hR.1)
  · exact add_weight hG.2 (by simpa using mul_weight h2 hR.2)

set_option maxRecDepth 4096 in
theorem extend_one {g : Fiber} (he : I.map DLocalTwo.red=Ideal.span {g})
    (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I)
    (hY : Near I (k+1) Y) (hY' : Y.norm.natDegree ≤ g.norm.natDegree)
    (hyr : DLocalTwo.red Y ≠ 0)
    (hH : Near I k H) (hH' : H.norm.natDegree ≤ g.norm.natDegree) :
    ∃ G : Integral, Near I (k+1) G ∧ G.norm.natDegree ≤ g.norm.natDegree ∧
      ∃ E : Integral, G=H+2^k*E := by
  induction k generalizing H with
  | zero => exact ⟨0,Near.zero _ _,by simp,-H,by simp⟩
  | succ k ih =>
    have chooseY : ∃ A : Integral, Near I (k+2) A ∧ A.norm.natDegree ≤ g.norm.natDegree ∧
        DLocalTwo.red H=DLocalTwo.red A := by
      by_cases h0 : DLocalTwo.red H=0
      · exact ⟨0,Near.zero _ _,by simp,by rw [h0,map_zero]⟩
      · exact ⟨Y,hY,hY',(hH.fixed (Nat.succ_pos _) he h0 hH').trans
          (hY.fixed (Nat.succ_pos _) he hyr hY').symm⟩
    obtain ⟨A,hA,hA',hra⟩ := chooseY
    obtain ⟨R,hR⟩ := redZero.mp (show DLocalTwo.red (H-A)=0 by rw [map_sub,hra,sub_self])
    have hh := hH.sub (hA.weaken (Nat.le_succ _))
    rw [hR] at hh
    obtain ⟨S,hS,hS',E,hE⟩ := ih (hY.weaken (Nat.le_succ _)) (hh.of_double hs)
      (halveBudget hH' hA' hR)
    refine ⟨A+2*S,hA.compose hS,combineBudget hA' hS',E,?_⟩
    rw [hE,pow_succ (2:Integral) k]
    linear_combination -hR

set_option maxRecDepth 4096 in
theorem near_degree {g : Fiber} (he : I.map DLocalTwo.red=Ideal.span {g})
    (hH : Near I k H) (hk : 0 < k) (hH' : DLocalTwo.red H ≠ 0) :
    g.norm.natDegree ≤ H.norm.natDegree := by
  have hm := hH.redmem hk
  rw [he] at hm
  have hl : g.norm.natDegree ≤ (DLocalTwo.red H).norm.natDegree :=
    fiber_le hH' ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  apply hl.trans
  rw [redNorm]
  exact natDegree_map_le

set_option maxRecDepth 4096 in
theorem match_degree {g : Fiber} {q : B[X]} (hq : q.Monic)
    (he : I.map DLocalTwo.red=Ideal.span {g})
    (hd : ∀ t ∈ I, q ∣ t.norm)
    (hY : Near I (n+1) Y) (hY' : Y.norm.natDegree ≤ g.norm.natDegree)
    (hyr : DLocalTwo.red Y ≠ 0)
    (hH : Near I k H) (hk : 0 < k) (hH' : DLocalTwo.red H ≠ 0)
    (hN : H.norm.natDegree ≤ q.natDegree) :
    g.norm.natDegree=q.natDegree := by
  apply le_antisymm ((near_degree he hH hk hH').trans hN)
  have hh := hY.fixed (Nat.succ_pos n) he hyr hY'
  have hg : g ≠ 0 := hh ▸ hyr
  obtain ⟨t,ht,e,hT⟩ := hY
  rw [hT,map_add,redPow (Nat.succ_pos n),add_zero] at hh
  have h : q.map down ∣ g.norm := by
    rw [←hh, redNorm]
    obtain ⟨v,hv⟩ := hd _ ht
    refine ⟨downP v,?_⟩
    rw [hv,map_mul];rfl
  obtain ⟨z,hz⟩ := h
  have h0 : q.map down*z ≠ 0 := by rw [←hz];exact ASNormNe chartTwentyThree hg
  rw [hz,natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),hq.natDegree_map]
  exact Nat.le_add_right _ _

end
end F543Half.DOverlap

/- Adapted from Part104. -/
namespace F543Half.DOverlap
open Polynomial GoodTwo DLocalTwo F543BoundedPole F543Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
variable {I : Ideal Integral} {n m k : ℕ} {H G : Integral} {g : Fiber}

set_option maxRecDepth 4096 in
theorem proportional (he : I.map DLocalTwo.red=Ideal.span {g})
    (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I)
    (hG : Near I k G) (hG' : G.norm.natDegree ≤ g.norm.natDegree)
    (hgr : DLocalTwo.red G ≠ 0)
    (hH : Near I k H) (hH' : H.norm.natDegree ≤ g.norm.natDegree) :
    ∃ (c : B) (E : Integral), H=affine (C c)*G+2^k*E := by
  induction k generalizing H with
  | zero => exact ⟨0,H,by rw [map_zero,map_zero,zero_mul,pow_zero,one_mul,zero_add]⟩
  | succ k ih =>
    have choose : ∃ (A : Integral) (a : B), Near I (k+1) A ∧
        A.norm.natDegree ≤ g.norm.natDegree ∧ DLocalTwo.red H=DLocalTwo.red A ∧
        A=affine (C a)*G := by
      by_cases h0 : DLocalTwo.red H=0
      · exact ⟨0,0,Near.zero _ _,by simp,by rw [h0,map_zero],by rw [map_zero,map_zero,zero_mul]⟩
      · exact ⟨G,1,hG,hG',(hH.fixed (Nat.succ_pos _) he h0 hH').trans
          (hG.fixed (Nat.succ_pos _) he hgr hG').symm,by rw [map_one,map_one,one_mul]⟩
    obtain ⟨A,a,hA,hA',hra,ha⟩ := choose
    obtain ⟨R,hR⟩ := redZero.mp (show DLocalTwo.red (H-A)=0 by rw [map_sub,hra,sub_self])
    have hh := hH.sub hA
    rw [hR] at hh
    obtain ⟨b,E,he'⟩ := ih (hG.weaken (Nat.le_succ _)) (hh.of_double hs) (halveBudget hH' hA' hR)
    refine ⟨a+2*b,E,?_⟩
    rw [map_add,map_add,map_mul,map_mul,map_ofNat,map_ofNat,pow_succ (2:Integral) k]
    rw [ha,he'] at hR
    linear_combination hR

set_option maxRecDepth 4096 in
theorem compare (he : I.map DLocalTwo.red=Ideal.span {g})
    (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I)
    (hG : Near I k G) (hG' : G.norm.natDegree ≤ g.norm.natDegree)
    (hgr : DLocalTwo.red G ≠ 0)
    (hH : Near I k H) (hH' : H.norm.natDegree ≤ g.norm.natDegree) (hk : 0<k) :
    let d := g.norm.natDegree
    TopAgree k d (C (G.norm.coeff d)*H.norm) (C (H.norm.coeff d)*G.norm) := by
  obtain ⟨c,E,hE⟩ := proportional he hs hG hG' hgr hH hH'
  let A := affine (C c)*G
  have hN : A.norm=C (c^2)*G.norm := by
    unfold A affine
    rw [map_mul,QuadraticAlgebra.norm_algebraMap,map_pow]
  have hA' : A.norm.natDegree ≤ g.norm.natDegree := by
    rw [hN]
    have ht := natDegree_mul_le (p:=C (c^2)) (q:=G.norm)
    rw [natDegree_C,zero_add] at ht
    exact ht.trans hG'
  have hx : TopAgree k g.norm.natDegree H.norm (C (c^2)*G.norm) := by
    rw [←hN]
    have ha := (integralBounds _ _).mp hA'
    have hh := (integralBounds _ _).mp hH'
    obtain ⟨h1,h2⟩ := decompose (show H=A+2^k*E from hE)
    have hev := bounded_diff ha hh h1 h2
    have hq (z : Integral) : z.norm=normPoly (X^43+5^80) 9094947017729282379150390625 z.re z.im := by
      rw [QuadraticAlgebra.norm_def,normPoly];ring
    rw [hq H,hq A,h1,h2]
    exact d_norm_linear_top A.re A.im E.re E.im _ ha hev hk
  intro d j hj
  have hj' := hx j hj
  have hd := hx d (by unfold d;omega)
  rw [coeff_C_mul] at hj' hd
  rw [coeff_C_mul,coeff_C_mul]
  have hv := dvd_sub (dvd_mul_of_dvd_left hj' (G.norm.coeff d))
    (dvd_mul_of_dvd_left hd (G.norm.coeff j))
  convert hv using 1
  ring

end
end F543Half.DOverlap

/- Local evaluation for the ramified curve.
   Adapted from bangbangcow's Anon16Fermat5p11 Parts 024, 040 and 108. -/
/- Adapted from Part024. -/
namespace Fermat543.D43

section
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}

/-- Distance to a square of exact order 2r+1. -/
def Gap (b : R) (r : ℕ) (z : R) : Prop :=
  ∃ x u : R, z = x^2 + b^(2*r+1)*u ∧ ¬ b ∣ u

private theorem cancelProduct [IsDomain R] (hb : Prime b) (n : ℕ) {x y u : R}
    (he : x*y = b^(2*n+1)*u) (hd : b^(n+1) ∣ x-y) : b ∣ u := by
  induction n generalizing x y with
  | zero =>
    simp only [mul_zero,zero_add,pow_one] at he hd
    have h : b ∣ x*y := ⟨u,he⟩
    have hxy : b ∣ x ∧ b ∣ y := by
      rcases hb.dvd_or_dvd h with hx|hy
      · exact ⟨hx, (sub_sub_cancel x y) ▸ dvd_sub hx hd⟩
      · exact ⟨(sub_add_cancel x y) ▸ dvd_add hd hy,hy⟩
    obtain ⟨⟨a,rfl⟩,⟨c,rfl⟩⟩ := hxy
    refine ⟨a*c,mul_left_cancel₀ hb.ne_zero ?_⟩
    rw [←he];ring
  | succ n ih =>
    have h : b ∣ x*y := by rw [he,pow_succ];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hd' : b ∣ x-y := dvd_trans (dvd_pow_self b (Nat.succ_ne_zero _)) hd
    have hxy : b ∣ x ∧ b ∣ y := by
      rcases hb.dvd_or_dvd h with hx|hy
      · exact ⟨hx, (sub_sub_cancel x y) ▸ dvd_sub hx hd'⟩
      · exact ⟨(sub_add_cancel x y) ▸ dvd_add hd' hy,hy⟩
    obtain ⟨⟨a,rfl⟩,⟨c,rfl⟩⟩ := hxy
    apply ih (x:=a) (y:=c)
    · apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne_zero)
      rw [show 2*(n+1)+1 = 2+(2*n+1) by omega,pow_add,mul_assoc (b^2)] at he
      rw [←he];ring
    · obtain ⟨d,hd⟩ := hd
      refine ⟨d,mul_left_cancel₀ hb.ne_zero ?_⟩
      rw [pow_succ' b (n+1),mul_assoc] at hd
      rw [←hd];ring

theorem Gap.no_square [IsDomain R] (h : Gap b r z) (hb : Prime b) (he : b^43 ∣ 2)
    (hr : r < 43) (x : R) : z ≠ x^2 := by
  obtain ⟨y,u,hu,hn⟩ := h
  intro hx
  apply hn
  apply cancelProduct hb r (x:=x+y) (y:=x-y)
  · rw [hx] at hu
    linear_combination hu
  · rw [show x+y-(x-y)=2*y by ring]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow b hr).trans he) _

theorem Gap.shift (h : Gap b r z) (hd : b^(2*r+2) ∣ w-z) : Gap b r w := by
  obtain ⟨x,u,hu,hn⟩ := h
  obtain ⟨a,ha⟩ := hd
  refine ⟨x,u+b*a,?_,fun ht => hn ?_⟩
  · rw [pow_succ b (2*r+1)] at ha
    linear_combination ha+hu
  · simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b a)

theorem Gap.unique [IsDomain R] (h : Gap b r z) (h' : Gap b s z) (hb : Prime b) (he : b^43 ∣ 2)
    (hr : r < 43) (hs : s < 43) : r = s := by
  rcases lt_trichotomy r s with hlt|heq|hgt
  · obtain ⟨x,u,hu,_⟩ := h'
    have hd : b^(2*r+2) ∣ x^2-z := by
      rw [hu,sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
    exact ((h.shift hd).no_square hb he hr x rfl).elim
  · exact heq
  · obtain ⟨x,u,hu,_⟩ := h
    have hd : b^(2*s+2) ∣ x^2-z := by
      rw [hu,sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
    exact ((h'.shift hd).no_square hb he hs x rfl).elim

theorem Gap.mul_square (h : Gap b r z) (hb : Prime b) {x : R} (hx : ¬ b ∣ x) :
    Gap b r (z*x^2) := by
  obtain ⟨w,u,hu,hn⟩ := h
  refine ⟨w*x,u*x^2,by rw [hu]; ring,fun ht => ?_⟩
  rcases hb.dvd_or_dvd ht with hd|hd
  · exact hn hd
  · exact hx (hb.dvd_of_dvd_pow hd)

private theorem unit_tail (hb : Prime b) (x : R) : ¬ b ∣ 1+b*x := by
  intro ht
  have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b x)
  exact hb.not_isUnit (isUnit_of_dvd_one hd)


end
open Polynomial
noncomputable section
variable {R D S : Type*} [CommRing R] [CommRing D] [CommRing S]
variable {b : D} {n i : ℕ} {E : R[X]}

def weighted (ι : R →+* D) (b : D) (n : ℕ) (E : R[X]) : D :=
  ∑ j ∈ Finset.range (n+1), ι (E.coeff j)*(-125)^j*b^(2*(n-j))

theorem weighted_eval {K : Type*} [CommRing K] (ι : R →+* D) (l : D →+* K) (t : K)
    (ht : (l b)^2*t= -125) (hd : E.natDegree ≤ n) :
    l (weighted ι b n E) = (l b)^(2*n)*E.eval₂ (l.comp ι) t := by
  rw [weighted,map_sum,eval₂_eq_sum_range' _ (show E.natDegree < n+1 by omega),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,RingHom.comp_apply,← ht,mul_pow,
    ← pow_mul,show 2*n=2*j+2*(n-j) by omega,pow_add]
  ring

structure Dyadic (ι : R →+* D) (φ : R →+* S) (b : D) : Prop where
  prime : Prime b
  two : b^43 ∣ 2
  eq : b^43=2*5^24
  inv : ∃ d : D, d*5^24=1
  zero : ∀ x, φ x = 0 → 2 ∣ ι x
  unit : ∀ x, φ x ≠ 0 → ¬ b ∣ ι x

variable {ι : R →+* D} {φ : R →+* S}

theorem Dyadic.odd (h : Dyadic ι φ b) : ¬ b ∣ (-125:D) := by
  intro ht
  have h2 : b ∣ (2:D) := (dvd_pow_self b (by decide : 43 ≠ 0)).trans h.two
  have h1 : b ∣ (1:D) := by
    rw [show (1:D) = -125+2*63 by ring]
    exact dvd_add ht (dvd_mul_of_dvd_left h2 _)
  exact h.prime.not_isUnit (isUnit_of_dvd_one h1)

theorem Dyadic.high (h : Dyadic ι φ b)
    (hz : ∀ j, n ≤ j+21 → (E.map φ).coeff j = 0) :
    b^43 ∣ weighted ι b n E := by
  apply Finset.dvd_sum
  intro j _
  by_cases hj : n ≤ j+21
  · have hd := hz j hj
    rw [coeff_map] at hd
    apply h.two.trans
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h.zero _ hd) _) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _

theorem Dyadic.low [IsDomain D] (h : Dyadic ι φ b) (hi : i ≤ 21)
    (hh : E.map φ ≠ 0) (hd : (E.map φ).natDegree+i=n) :
    ∃ d : D, weighted ι b n E = b^(2*i)*d ∧ ¬ b ∣ d := by
  let m := (E.map φ).natDegree
  let q (j : ℕ) := ι (E.coeff j)*(-125)^j*b^(2*(n-j))
  have hm : m+i=n := hd
  have hs : b^(2*i+1) ∣ ∑ j ∈ (Finset.range (n+1)).erase m, q j := by
    apply Finset.dvd_sum
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    unfold q
    rcases lt_or_gt_of_ne hj' with hlt|hgt
    · exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _
    · have hz : φ (E.coeff j) = 0 := by
        rw [← coeff_map]
        exact coeff_eq_zero_of_natDegree_lt hgt
      have h2 := h.two.trans (h.zero _ hz)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((pow_dvd_pow b (show 2*i+1 ≤ 43 by omega)).trans h2) _) _
  obtain ⟨u,hu⟩ := hs
  refine ⟨ι (E.coeff m)*(-125)^m+b*u,?_,?_⟩
  · change ∑ j ∈ Finset.range (n+1), q j = _
    rw [←Finset.add_sum_erase _ q (show m ∈ Finset.range (n+1) by
      exact Finset.mem_range.mpr (by omega)),hu]
    unfold q
    rw [show n-m=i by omega,pow_succ]
    ring
  · intro ht
    have ha : b ∣ ι (E.coeff m)*(-125)^m := by
      simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b u)
    rcases h.prime.dvd_or_dvd ha with h1|h2
    · apply h.unit _ _ h1
      rw [← coeff_map,show m = (E.map φ).natDegree from rfl,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hh
    · exact h.odd (h.prime.dvd_of_dvd_pow h2)

theorem Dyadic.profile [IsDomain D] (h : Dyadic ι φ b) (hE : E.natDegree ≤ n)
    {z x : D} (hz : z=x^2+2*weighted ι b n E) {r : ℕ}
    (hr : r<43) (hg : Gap b r z) :
    E.map φ ≠ 0 ∧ (E.map φ).natDegree+(r-21)=n ∧ 21 ≤ r := by
  by_cases ha : ∀ j, n ≤ j+21 → (E.map φ).coeff j=0
  · have hs : b^(2*r+2) ∣ x^2-z := by
      rw [hz,sub_add_cancel_left]
      apply dvd_neg.mpr
      apply (pow_dvd_pow b (show 2*r+2 ≤ 43+43 by omega)).trans
      rw [pow_add]
      exact mul_dvd_mul h.two (h.high ha)
    exact ((hg.shift hs).no_square h.prime h.two hr x rfl).elim
  push Not at ha
  obtain ⟨j,hj,hne⟩ := ha
  have hm : (E.map φ).natDegree ≤ n := natDegree_map_le.trans hE
  have hm' : j ≤ (E.map φ).natDegree := le_natDegree_of_ne_zero hne
  have hne' : E.map φ ≠ 0 := fun hh => hne (by rw [hh,coeff_zero])
  obtain ⟨d,hd,hnd⟩ := h.low (n:=n) (i:=n-(E.map φ).natDegree) (by omega) hne' (by omega)
  have hgap : Gap b (21+(n-(E.map φ).natDegree)) z := by
    obtain ⟨a,ha⟩ := h.inv
    have h2 : 2 = b^43*a := by rw [h.eq,mul_assoc,mul_comm _ a,ha,mul_one]
    refine ⟨x,a*d,?_,?_⟩
    · rw [hz,hd,show 2*(21+(n-(E.map φ).natDegree))+1=43+2*(n-(E.map φ).natDegree) by omega,
        pow_add,h2]
      ring
    · intro hdiv
      rcases h.prime.dvd_or_dvd hdiv with h'|h'
      · exact h.prime.not_isUnit (isUnit_of_dvd_one (by rw [←ha];exact dvd_mul_of_dvd_left h' _))
      · exact hnd h'
  have := hg.unique hgap h.prime h.two hr (by omega)
  exact ⟨hne',by omega,by omega⟩

end
end Fermat543.D43

namespace Fermat543.D43
open Polynomial
noncomputable section
variable {R D S K : Type*} [CommRing R] [CommRing D] [CommRing S] [Field K]
variable {b : D} {n : ℕ} {t : K} {l : D →+* K}
variable {ι : R →+* D} {φ : R →+* S} {A B E q : R[X]}

theorem weighted_half (ι : R →+* D) (ht : (l b)^2*t= -125)
    {e : ℕ} (hd : A=0 ∨ 2*A.natDegree+e ≤ n) :
    ∃ u : D, l b ^ n*A.eval₂ (l.comp ι) t = (l b)^e*l u := by
  rcases hd with rfl|hd
  · exact ⟨0,by simp⟩
  refine ⟨∑ j ∈ Finset.range (A.natDegree+1),
    ι (A.coeff j)*(-125)^j*b^(n-(2*j+e)),?_⟩
  rw [map_sum,eval₂_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,RingHom.comp_apply,←ht,mul_pow,
    ←pow_mul]
  calc
    _ = l b ^ (2*j+e+(n-(2*j+e))) * (l (ι (A.coeff j))*t^j) := by
      rw [show 2*j+e+(n-(2*j+e))=n by omega]
    _ = _ := by rw [pow_add,pow_add];ring

theorem weighted_norm (ι : R →+* D) (hl : Function.Injective l) (ht : (l b)^2*t= -125)
    (he : b^43=2*5^24) (hq : q.natDegree ≤ n) (hE : E.natDegree ≤ n)
    (hA : A=0 ∨ 2*A.natDegree+0 ≤ n) (hB : B=0 ∨ 2*B.natDegree+43 ≤ n)
    (hn : q=A^2-5^40*A*B-(X^43+5^80)*B^2+2*E) :
    ∃ x : D, weighted ι b n q = x^2+2*weighted ι b n E := by
  obtain ⟨u,hu⟩ := weighted_half ι ht hA
  obtain ⟨v,hv⟩ := weighted_half ι ht hB
  have h2 : l b ^ 43 = 2*5^24 := by rw [←map_pow,he,map_mul,map_ofNat,map_pow,map_ofNat]
  have hθ : 4*5^48*(t^43+5^80)+5^128=0 := by
    have hp := congrArg (fun x : K => x^43) ht
    simp only [mul_pow,←pow_mul,show 2*43=43*2 by decide,pow_mul (l b) 43 2,h2] at hp
    linear_combination hp
  rw [pow_zero,one_mul] at hu
  rw [h2] at hv
  refine ⟨u-5^64*v,hl ?_⟩
  rw [map_add,map_pow,map_sub,map_mul,map_pow,map_ofNat,map_mul,map_ofNat,
    weighted_eval _ _ _ ht hq,weighted_eval _ _ _ ht hE,hn]
  let f := eval₂RingHom (l.comp ι) t
  change l b ^ (2*n)*f _ = _ + 2*(l b ^ (2*n)* f E)
  change l b ^ n * f A = l u at hu
  change l b ^ n * f B = 2*5^24*l v at hv
  rw [map_add,map_sub,map_sub,map_pow,map_mul,map_mul,map_pow,map_ofNat,map_mul,
    map_add,map_pow,map_pow,map_ofNat,map_pow,map_mul,map_ofNat,
    show f X=t from eval₂_X _ _,mul_comm 2 n,pow_mul]
  calc
    _ = (l b^n*f A)^2-5^40*(l b^n*f A)*(l b^n*f B)-
        (t^43+5^80)*(l b^n*f B)^2+2*((l b^n)^2*f E) := by ring
    _ = _ := by rw [hu,hv];linear_combination -(l v)^2*hθ

end
end Fermat543.D43

/- Adapted from Part040. -/
namespace Fermat543.D43
open Polynomial
noncomputable section
variable {R D S K : Type*} [CommRing R] [CommRing D] [CommRing S]
  [Field K] [Algebra D K] [IsIntegrallyClosedIn D K]
variable {b : D} {n : ℕ} {t : K}
variable {ι : R →+* D} {φ : R →+* S} {A B E q : R[X]}

theorem class_to_local {z c : D}
    (hl : Function.Injective (algebraMap D K))
    (hu : ¬b ∣ z) (hc : IsUnit c)
    (hx : ∃ x : K, algebraMap D K z = algebraMap D K c*x^2) :
    ∃ x : D, z=c*x^2 ∧ ¬b ∣ x := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hc
  have hi : IsIntegral D (x^2) := by
    apply IsIntegrallyClosedIn.isIntegral_iff.mpr
    refine ⟨z*d,?_⟩
    rw [map_mul,hx,mul_right_comm,← map_mul,hd,map_one,one_mul]
  obtain ⟨a,ha⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0<2) hi
  have he : z=c*a^2 := hl (by rw [map_mul,map_pow,ha,hx])
  refine ⟨a,he,fun h => hu ?_⟩
  rw [he,sq]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _


end
end Fermat543.D43

/- Localization at a prime above 2 adapted from bangbangcow's Anon16Fermat5p11. -/
/- Adapted from Part108. -/
noncomputable section
namespace Fermat543.D43
open F543Half NumberField IsDedekindDomain
open LocalTwo (B M up down downKer)
open scoped NumberField nonZeroDivisors


private theorem odd_int_unit {D : Type*} [CommRing D] {b : D}
    (hb : b^43 ∣ 2) (hp : Prime b) (m : M) : ¬ b ∣ Int.castRingHom D m.val := by
  have hu : (m.val : ZMod 2) ≠ 0 := m.prop
  have he : (m.val : ZMod 2) = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hu
  have hd : (2:ℤ) ∣ m.val-1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by rw [Int.cast_sub,he,Int.cast_one,sub_self])
  have hz := map_dvd (Int.castRingHom D) hd
  rw [map_sub,map_one,map_ofNat] at hz
  have h2 : b ∣ (2:D) := (dvd_pow_self b (by decide : 43 ≠ 0)).trans hb
  intro h
  apply hp.not_isUnit
  apply isUnit_of_dvd_one
  simpa only [sub_sub_cancel] using dvd_sub h (h2.trans hz)

abbrev AtTwo (v : HeightOneSpectrum (𝓞 K)) := Localization.AtPrime v.asIdeal

theorem dyadic_at_prime (v : HeightOneSpectrum (𝓞 K)) (hv : (2:𝓞 K) ∈ v.asIdeal)
    (b : 𝓞 K) (hb : b^43=2*5^24)
    (hprime : Prime (algebraMap (𝓞 K) (AtTwo v) b))
    (hmax : Ideal.span {algebraMap (𝓞 K) (AtTwo v) b} = IsLocalRing.maximalIdeal (AtTwo v)) :
    ∃ (_alg : Algebra (AtTwo v) K) (ι : B →+* (AtTwo v)),
      IsScalarTower (𝓞 K) (AtTwo v) K ∧ IsIntegrallyClosedIn (AtTwo v) K ∧
      Dyadic ι down ((algebraMap (𝓞 K) (AtTwo v)) b) ∧ Function.Injective (algebraMap (AtTwo v) K) ∧
      (algebraMap (AtTwo v) K).comp ι = (algebraMap ℚ K).comp up ∧
      (∀ d : (AtTwo v), ¬(algebraMap (𝓞 K) (AtTwo v)) b ∣ d → IsUnit d) ∧
      (∀ x : 𝓞 K, x ∉ v.asIdeal → ¬(algebraMap (𝓞 K) (AtTwo v)) b ∣ (algebraMap (𝓞 K) (AtTwo v)) x) := by
  let P : Ideal (𝓞 K) := v.asIdeal
  let S := P.primeCompl
  have hS : S ≤ (𝓞 K)⁰ := P.primeCompl_le_nonZeroDivisors
  have hunit (s : S) : IsUnit (algebraMap (𝓞 K) K s.val) :=
    isUnit_iff_ne_zero.mpr (map_ne_zero_iff _ (IsFractionRing.injective _ _)
      |>.mpr (nonZeroDivisors.ne_zero (hS s.property)))
  let j : (AtTwo v) →+* K := IsLocalization.lift hunit
  let alg : Algebra (AtTwo v) K := j.toAlgebra
  have ht : IsScalarTower (𝓞 K) (AtTwo v) K :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq (S:=(AtTwo v)) hunit x).symm)
  let _ := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S (AtTwo v) K
  let _ := isIntegrallyClosed_of_isLocalization (AtTwo v) S hS
  have hcl : IsIntegrallyClosedIn (AtTwo v) K := inferInstance
  have he : ((algebraMap (𝓞 K) (AtTwo v)) b)^43=2*5^24 := by
    rw [←map_pow,hb,map_mul,map_ofNat,map_pow,map_ofNat]
  have h5 : (5:𝓞 K) ∉ v.asIdeal := by
    intro h
    apply v.isPrime.one_notMem
    rw [show (1:𝓞 K) = 5 + (-2)*2 by ring]
    exact v.asIdeal.add_mem h (v.asIdeal.mul_mem_left _ hv)
  have hunit5 := (IsLocalization.AtPrime.isUnit_to_map_iff (AtTwo v) P (5:𝓞 K)).mpr h5
  rw [map_ofNat] at hunit5
  obtain ⟨d,hd⟩ := (hunit5.pow 24).exists_left_inv
  have hb' : ((algebraMap (𝓞 K) (AtTwo v)) b)^43 ∣ 2 :=
    ⟨d,by rw [he,mul_assoc,mul_comm _ d,hd,mul_one]⟩
  have hu (d : (AtTwo v)) (hd : ¬(algebraMap (𝓞 K) (AtTwo v)) b ∣ d) : IsUnit d := by
    rw [← IsLocalRing.notMem_maximalIdeal,←hmax,Ideal.mem_span_singleton]; exact hd
  let ι : B →+* (AtTwo v) := IsLocalization.lift (fun m : M => hu _ (odd_int_unit hb' hprime m))
  have hι : Dyadic ι down ((algebraMap (𝓞 K) (AtTwo v)) b) := by
    refine ⟨hprime,hb',he,⟨d,hd⟩,?_,?_⟩
    · intro x hx
      simpa only [map_ofNat] using map_dvd ι (downKer.mp hx)
    · intro x hx hd
      have h1 : down x=1 := (show ∀ z : ZMod 2, z ≠ 0 → z=1 by decide) _ hx
      have h := map_dvd ι (downKer.mp (show down (x-1)=0 by rw [map_sub,map_one,h1,sub_self]))
      rw [map_ofNat,map_sub,map_one] at h
      have h2 : (algebraMap (𝓞 K) (AtTwo v)) b ∣ (2:(AtTwo v)) := (dvd_pow_self _ (by decide : 43 ≠ 0)).trans hb'
      apply hprime.not_isUnit
      apply isUnit_of_dvd_one
      simpa only [sub_sub_cancel] using dvd_sub hd (h2.trans h)
  refine ⟨alg,ι,ht,hcl,hι,IsFractionRing.injective _ _,?_,hu,?_⟩
  · exact IsLocalization.ringHom_ext M (RingHom.ext_int _ _)
  · intro x hx hd
    have h : IsUnit ((algebraMap (𝓞 K) (AtTwo v)) x) := (IsLocalization.AtPrime.isUnit_to_map_iff (AtTwo v) P x).mpr
      hx
    exact hprime.not_isUnit (isUnit_of_dvd_one (hd.trans h.dvd))

theorem place_exists : ∃ v : HeightOneSpectrum (𝓞 K), (2:𝓞 K) ∈ v.asIdeal := by
  have hnu : ¬IsUnit (2:𝓞 K) := by
    intro h
    have hm := h.map (Algebra.norm ℤ)
    have he : Algebra.norm ℤ (2:𝓞 K) = 2^43 := by
      simpa only [Nat.cast_ofNat,RingOfIntegers.rank,field_degree] using
        Algebra.norm_natCast (R:=ℤ) (S:=𝓞 K) 2
    rw [he,Int.isUnit_iff] at hm
    norm_num at hm
  obtain ⟨I,hI,hi⟩ := Ideal.exists_le_maximal (Ideal.span {(2:𝓞 K)})
    (by rwa [Ne,Ideal.span_singleton_eq_top])
  have h : (2:𝓞 K) ∈ I := hi (Ideal.subset_span (by simp))
  refine ⟨⟨I,hI.isPrime,?_⟩,h⟩
  intro e
  rw [e,Submodule.mem_bot] at h
  norm_num at h

end Fermat543.D43
end

/- Odd x-coordinates on the ramified curve have two possible distances to
   a square. The same approximating square works in both residue classes. -/
namespace Fermat543.D43
open F543Half.LocalTwo (B down downKer)

variable {D : Type*} [CommRing D] {ι : B →+* D} {b : D}

theorem Dyadic.gapDisc (h : Dyadic ι down b)
    (x a : D) {n r : ℕ} (he : 2*r+1 = 43+n) (ha : ¬ b ∣ a) :
    Gap b r (x^2 + 2*b^n*a) := by
  obtain ⟨d,hd⟩ := h.inv
  have h2 : 2 = b^43*d := by rw [h.eq,mul_assoc,mul_comm _ d,hd,mul_one]
  refine ⟨x,d*a,?_,?_⟩
  · rw [he,pow_add]
    linear_combination b^n*a*h2
  · intro hdiv
    rcases h.prime.dvd_or_dvd hdiv with hh|hh
    · exact h.prime.not_isUnit (isUnit_of_dvd_one (by rw [←hd];exact dvd_mul_of_dvd_left hh _))
    · exact ha hh


end Fermat543.D43
