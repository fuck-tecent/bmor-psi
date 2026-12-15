import Conjectures.Goldbach.Anon16Fermat5p17.AValuation
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Multiplicity

section
/- Adapted from Anon16Fermat5p11.Part069 by bangbangcow. -/
namespace F517Half.CInfinity
open Polynomial GoodTwo IsLocalRing
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
open Infinity (localPrincipal)

noncomputable section
abbrev A := QuadraticAlgebra B[X] (X+5^16*X^18) (-390625*X^9)
def base : B[X] →+* A := algebraMap _ _
def t : A := base X
def v : A := ⟨0,1⟩

theorem reverseEq : t*(1+5^16*t^17)=v*(v+390625*t^9) := by
  have he : v*v=base (X+5^16*X^18)+base (-390625*X^9)*v := by
    apply QuadraticAlgebra.ext
    · change 0*0+(X+5^16*X^18)*1*1=X+5^16*X^18+((-390625*X^9)*0+(X+5^16*X^18)*0*1)
      ring
    · change 0*1+1*0+(-390625*X^9)*1*1=0+((-390625*X^9)*1+0*0+(-390625*X^9)*0*1)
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
  have hu : IsUnit (j (1+5^16*t^17)) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff Stalk center _).mpr
    change val (1+5^16*t^17) ≠ 0
    rw [map_add,map_one,map_mul,map_pow,map_pow,vt,zero_pow (by decide : 17≠0),mul_zero,add_zero]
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
      · change z.re=C (z.re.coeff 0)+X*p+(0*z.im+(X+5^16*X^18)*1*0)
        linear_combination hp
      · change z.im=0+0+(0*0+1*z.im+(-390625*X^9)*1*0)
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
end F517Half.CInfinity
end

section
/- Adapted from Anon16Fermat5p11.Part078 by bangbangcow. -/
section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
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

theorem monicUnit (p : B[X]) (hp : p ∈ polyUnits) : IsUnit (ψ p) :=
  IsLocalization.map_units W (⟨affine p,p,hp,rfl⟩ : S)
theorem xUnit : IsUnit x := monicUnit X (by change down (X:B[X]).leadingCoeff ≠ 0; simp)
local instance ix : Invertible x := xUnit.invertible
def evalT : B[X] →+* W := eval₂RingHom (ψ.comp C) (⅟x)

theorem evalX (p : B[X]) : eval₂ (ψ.comp C) x p = ψ p := by
  have h : eval₂RingHom (ψ.comp C) x=ψ := by
    apply Polynomial.ringHom_ext
    · intro a
      change eval₂ (ψ.comp C) x (C a) = _
      rw [eval₂_C];rfl
    · change eval₂ (ψ.comp C) x X = _
      rw [eval₂_X];rfl
  exact DFunLike.congr_fun h p

theorem reflectX (p : B[X]) : evalT p.reverse*x^p.natDegree = ψ p := by
  rw [←evalX]
  exact eval₂_reverse_mul_pow (ψ.comp C) x p

theorem reflectT (p : B[X]) : ψ p.reverse*(⅟x)^p.natDegree=evalT p := by
  have h := eval₂_reverse_mul_pow (ψ.comp C) (⅟x) p
  rw [invOf_invOf,evalX] at h
  exact h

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

theorem zEquation : z*z=affine (X^17+5^16)-390625*z := by
  apply QuadraticAlgebra.ext
  · change 0*0+(X^17+5^16)*1*1=X^17+5^16-(390625*0+(X^17+5^16)*0*1)
    ring
  · change 0*1+1*0+(-390625)*1*1=0-(390625*1+0*0+(-390625)*0*1)
    ring

def y := ρ z * (⅟x)^9

theorem yEquation : y*y=evalT (X+5^16*X^18)+evalT (-390625*X^9)*y := by
  have h := congrArg ρ zEquation
  rw [map_mul,map_sub,map_mul,map_ofNat] at h
  change ρ z*ρ z= ψ (X^17+5^16)-390625*ρ z at h
  rw [map_add,map_pow,map_pow,map_ofNat] at h
  change ρ z*ρ z=x^17+5^16-390625*ρ z at h
  have hx : x^17*(⅟x)^17=1 := by rw [←mul_pow,mul_invOf_self,one_pow]
  simp only [map_add,map_mul,map_pow,map_ofNat,map_neg,
    show evalT X=⅟x from eval₂_X _ _]
  unfold y
  calc
    _ = (ρ z*ρ z)*(⅟x)^18 := by ring
    _ = (x^17*(⅟x)^17)*(⅟x)+5^16*(⅟x)^18 + -(390625:W)*(⅟x)^9*(ρ z*(⅟x)^9) := by rw [h];ring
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

theorem rawBase (p : B[X]) : raw (base p)=evalT p := by
  change evalT p+evalT 0*y=evalT p
  simp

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
theorem glue (a : A) : gluing (j a)=raw a := IsLocalization.lift_eq rawUnit _

end
end F517Half.COverlap
end

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
noncomputable section
local instance : Invertible x := ix
local instance : Algebra Integral Rational := chartAlgebra

theorem homogenize (a : Integral) : ∃ (b : A) (n : ℕ), raw b*x^n=ρ a := by
  let m := a.re.natDegree
  let n := a.im.natDegree
  let p := a.re.reverse * X^(n+9)
  let q := a.im.reverse * X^m
  refine ⟨⟨p,q⟩,m+n+9,?_⟩
  have hr : a=affine a.re + affine a.im * z := by
    apply QuadraticAlgebra.ext
    · change a.re=a.re+(a.im*0+(X^17+5^16)*0*1)
      ring
    · change a.im=0+(a.im*1+0*0+(-390625)*0*1)
      ring
  have hh : ρ a=ψ a.re + ψ a.im*ρ z := by
    change ρ a=ρ (affine a.re)+ρ (affine a.im)*ρ z
    rw [←map_mul,←map_add,←hr]
  change (evalT p+evalT q*y)*x^(m+n+9)=ρ a
  unfold p q y
  rw [map_mul,map_pow,map_mul,map_pow,show evalT X=⅟x from eval₂_X _ _]
  have h1 (k : ℕ) : (⅟x)^k*x^k=1 := by rw [←mul_pow,invOf_mul_self,one_pow]
  calc
    _ = (evalT a.re.reverse*x^m)*((⅟x)^(n+9)*x^(n+9)) +
         (evalT a.im.reverse*x^n)*ρ z*((⅟x)^(m+9)*x^(m+9)) := by simp only [pow_add];ring
    _ = ρ a := by rw [h1,h1, mul_one,mul_one,show evalT a.re.reverse*x^m=ψ a.re from reflectX _,
                       show evalT a.im.reverse*x^n=ψ a.im from reflectX _,hh]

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

theorem glueContraction (J : Ideal W) : (J.comap gluing).map gluing = J := by
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl)
  intro w hw
  obtain ⟨b,u,hu,hb⟩ := scaledCover w
  apply (Ideal.mul_unit_mem_iff_mem _ hu).mp
  rw [←hb]
  exact Ideal.mem_map_of_mem _ (show gluing b ∈ J by rw [hb];exact J.mul_mem_right _ hw)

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

theorem onOverlap {I : Ideal Integral} (hi : ∀ x : Integral, 2*x ∈ I → x ∈ I) :
    (I.map ρ).IsPrincipal := by
  have hs : ∀ x : Stalk, 2*x ∈ (I.map ρ).comap gluing → x ∈ (I.map ρ).comap gluing := by
    intro x hx
    rw [Ideal.mem_comap,map_mul,map_ofNat] at hx
    exact satExtend hi _ hx
  have hh := (stalkPrincipal _ hs).map_ringHom gluing
  rwa [glueContraction] at hh

theorem principalAtInfinity (I : Ideal Rational) : ((I.comap inc).map ρ).IsPrincipal := by
  apply onOverlap
  intro x hx
  rw [Ideal.mem_comap,map_mul] at hx
  have h : IsUnit (inc 2) := by
    let _ := awayChart
    exact IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
  exact (I.unit_mul_mem_iff_mem h).mp hx

end
end F517Half.COverlap
end
end

section
/- Adapted from Anon16Fermat5p11.Part083 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
noncomputable section
local instance : Algebra Integral Rational := chartAlgebra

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

theorem clearMonic (I : Ideal Rational) :
    ∃ a ∈ I, ∃ p : B[X], p.Monic ∧ ∀ x ∈ I, a ∣ inc (affine p)*x := by
  obtain ⟨a,ha,p,hp,hd⟩ := clearRational I
  obtain ⟨c,hc⟩ := (unitLC (b:=p.leadingCoeff) hp).exists_right_inv
  refine ⟨a,ha,p*C c,?_,?_⟩
  · rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,hc]
  · intro t ht
    rw [map_mul,map_mul,mul_comm (inc (affine p)),mul_assoc]
    exact dvd_mul_of_dvd_right (hd t ht) _

theorem affineNe {p : B[X]} (hp : p.Monic) : inc (affine p) ≠ 0 := by
  intro h
  rw [←map_zero inc] at h
  exact hp.ne_zero (congrArg QuadraticAlgebra.re (incInj h))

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
end F517Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part088 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B)

noncomputable section
local instance : Algebra Integral Rational := chartAlgebra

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

theorem Good.nonzero {I : Ideal Rational} (hi : Good I) : I ≠ ⊥ := by
  obtain ⟨p,hp,hm⟩ := hi
  rintro he
  rw [he,Submodule.mem_bot] at hm
  exact affineNe hp hm

theorem Good.mul {I J : Ideal Rational} (hi : Good I) (hj : Good J) : Good (I*J) := by
  obtain ⟨p,hp,hm⟩ := hi
  obtain ⟨q,hq,hn⟩ := hj
  refine ⟨p*q,hp.mul hq,?_⟩
  rw [map_mul,map_mul]
  exact Ideal.mul_mem_mul hm hn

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

theorem redZero {x : Integral} : CLocalTwo.red x=0 ↔ 2 ∣ x := by
  rw [←RingHom.mem_ker,redKer,Ideal.mem_span_singleton]

theorem primitiveGenerator {s : Rational} (hs : s ≠ 0) :
    ∃ u : Integral, CLocalTwo.red u ≠ 0 ∧ Ideal.span {s}=Ideal.span {inc u} := by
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
    have he : x ∈ ⨅ k : ℕ, RingHom.ker CLocalTwo.red^k := by
      rw [Submodule.mem_iInf]
      intro k
      rw [redKer,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      cases k with
      | zero => simp
      | succ k => exact h k
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top CLocalTwo.red),Submodule.mem_bot] at he
    exact hn he
  obtain ⟨u,he,ho⟩ := hd.exists_eq_pow_mul_and_not_dvd
  refine ⟨u,mt redZero.mp ho,?_⟩
  rw [he,map_mul,map_pow,map_ofNat] at hx
  rw [←Ideal.span_singleton_mul_right_unit (x:=s) (hu.pow n),hx,
      Ideal.span_singleton_mul_left_unit (hu.pow _)]

theorem contractPrimitive {u : Integral} (hu : CLocalTwo.red u ≠ 0) :
    (Ideal.span {inc u}).comap inc=Ideal.span {u} := by
  let _ := integralDomain
  let _ := ASDomain chartSeventeen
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

theorem integralHalf (I : Ideal Rational) (hi : Good I) (h : HasHalf I) :
    ∃ (L : Ideal Rational) (u : Integral), Good L ∧ CLocalTwo.red u ≠ 0 ∧
      (∃ p : B[X], p.Monic ∧ u ∣ affine p) ∧
      (L.comap inc)^2=Ideal.span {u}*(I.comap inc) := by
  obtain ⟨L,s,hL,hs,⟨p,hp,hp'⟩,he⟩ := normalizedHalf I hi h
  obtain ⟨u,hu,hg⟩ := primitiveGenerator hs
  refine ⟨L,u,hL,hu,⟨p,hp,?_⟩,?_⟩
  · rw [←Ideal.mem_span_singleton,←contractPrimitive hu,Ideal.mem_comap,←hg]
    exact hp'
  · rw [←contractPow,he,contractMul,hg,contractPrimitive hu]

end
end F517Half.COverlap
end
