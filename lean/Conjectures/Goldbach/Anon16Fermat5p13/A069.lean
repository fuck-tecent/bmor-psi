import Conjectures.Goldbach.Anon16Fermat5p13.A061
import Conjectures.Goldbach.Anon16Fermat5p13.A060

/- Adapted from Anon16Fermat5p11.Part069 by bangbangcow. -/
namespace F513Half.CInfinity
open Polynomial GoodTwo IsLocalRing
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
open Infinity (localPrincipal)

noncomputable section
abbrev A := QuadraticAlgebra B[X] (X+5^12*X^14) (-15625*X^7)
def base : B[X] →+* A := algebraMap _ _
def t : A := base X
def v : A := ⟨0,1⟩

theorem reverseEq : t*(1+5^12*t^13)=v*(v+15625*t^7) := by
  have he : v*v=base (X+5^12*X^14)+base (-15625*X^7)*v := by
    apply QuadraticAlgebra.ext
    · change 0*0+(X+5^12*X^14)*1*1=X+5^12*X^14+((-15625*X^7)*0+(X+5^12*X^14)*0*1)
      ring
    · change 0*1+1*0+(-15625*X^7)*1*1=0+((-15625*X^7)*1+0*0+(-15625*X^7)*0*1)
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
  have hu : IsUnit (j (1+5^12*t^13)) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff Stalk center _).mpr
    change val (1+5^12*t^13) ≠ 0
    rw [map_add,map_one,map_mul,map_pow,map_pow,vt,zero_pow (by decide : 13≠0),mul_zero,add_zero]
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
      · change z.re=C (z.re.coeff 0)+X*p+(0*z.im+(X+5^12*X^14)*1*0)
        linear_combination hp
      · change z.im=0+0+(0*0+1*z.im+(-15625*X^7)*1*0)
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
end F513Half.CInfinity
