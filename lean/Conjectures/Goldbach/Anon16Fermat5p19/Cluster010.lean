import Conjectures.Goldbach.Anon16Fermat5p19.Cluster009
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster004
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster008

namespace F519Half.Ideals
open Polynomial
noncomputable def sectionY (f r : ℚ[X]) : Curve f := ⟨-r,1⟩
noncomputable def pairIdeal (f u r : ℚ[X]) : Ideal (Curve f) :=
  Ideal.span {embed f u, sectionY f r}
end F519Half.Ideals

noncomputable section
namespace F519Half.CPole
open Polynomial F519Profile Ideals
open LocalTwo (B up down upP)
open COverlap (Good affine z)
open CLocalTwo (Integral Rational inc)

abbrev model : ℚ[X] := X^19 - C (-(5^19/4))
def v (l : B) := upP (C l * X^10) + C (1953125/2:ℚ)
def I (p : B[X]) (l : B) : Ideal Rational := pairIdeal model (upP p) (v l)
def H (l : B) : Integral := ⟨-(C l*X^10),1⟩

theorem model_identity (l : B) : model - (v l)^2 =
    X^19+5^18-1953125*C (up l)*X^10-(C (up l))^2*X^20 := by
  let s := C (1953125/2:ℚ)
  have h2 : s+s=1953125 := by unfold s; rw [←map_add,show (1953125/2:ℚ)+1953125/2=1953125 by norm_num,map_ofNat]
  have hq : -C (-(5^19/4:ℚ)) - s^2 = 5^18 := by
    unfold s
    rw [←map_neg,←map_pow,←map_sub,show - -(5^19/4:ℚ) - (1953125/2)^2 = 5^18 by norm_num,
      map_pow,map_ofNat]
  unfold model v
  rw [map_mul,map_pow,show upP X=X from Polynomial.map_X _,
    show upP (C l)=C (up l) from Polynomial.map_C _]
  change X^19-C (-(5^19/4:ℚ)) - (C (up l)*X^10+s)^2 = _
  linear_combination hq-C (up l)*X^10*h2

theorem model_dvd {p : B[X]} {t l c : B} (hc : IsUnit c)
    (he : (1-C t*X)*p = C c * (X^19+5^18-1953125*C l*X^10-(C l)^2*X^20)) :
    upP p ∣ model - (v l)^2 := by
  have h := congrArg upP he
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_one,show upP X=X from Polynomial.map_X _,
    show upP (C l)=C (up l) from Polynomial.map_C _] at h
  rw [model_identity]
  apply ((hc.map C).map upP).dvd_mul_left.mp
  rw [←h]
  exact dvd_mul_left _ _

theorem good {p : B[X]} (hp : p.Monic) (l : B) : Good (I p l) := by
  refine ⟨p,hp,?_⟩
  have he : inc (affine p) = embed model (upP p) := by
    apply QuadraticAlgebra.ext
    · change upP p-CLocalTwo.shift*upP 0=upP p
      rw [map_zero,mul_zero,sub_zero]
    · exact map_zero _
  rw [he]
  exact Ideal.subset_span (by simp)

theorem H_mem (p : B[X]) (l : B) : H l ∈ (I p l).comap inc := by
  have he : inc (H l) = sectionY model (v l) := by
    apply QuadraticAlgebra.ext
    · change upP (-(C l*X^10)) - CLocalTwo.shift * upP 1 = -(v l)
      rw [map_neg,map_one,mul_one,CLocalTwo.shift,v];ring
    · exact map_one _
  rw [Ideal.mem_comap,he]
  exact Ideal.subset_span (by simp)

theorem H_close {l e : B} {k : ℕ} (he : l = 2^k*e) :
    H l = z + 2^k * affine (-(C e*X^10)) := by
  rw [←map_ofNat affine 2,←map_pow,←map_mul]
  apply QuadraticAlgebra.ext
  · change -(C l * X^10) = 0+2^k * -(C e * X^10)
    rw [he,map_mul,map_pow,map_ofNat];ring
  · change (1:B[X]) = 1+0
    rw [add_zero]

theorem base_full : Full down 19 base := by
  have h : base.map down = X^19+1 := by
    rw [base,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_ofNat,
      map_X,←map_ofNat (C : GoodTwo.K →+* GoodTwo.K[X]) 5,show (5:GoodTwo.K)=1 by decide,map_one,
      one_pow]
  unfold Full
  rw [h]
  exact ⟨fun he => by have hd := CLocalTwo.chartNineteen;rw [he,natDegree_zero] at hd;omega,
    CLocalTwo.chartNineteen⟩

theorem at_pole {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+1953125*y=x^19+5^18) :
    ∃ k : ℕ, 0<k ∧ ∃ (p : B[X]) (l e : B), p.Monic ∧ p.natDegree=19 ∧ l=2^k*e ∧
      Perturb down k 19 9 p base ∧ Perturb down k (19*COverlap.exponent) 9 (p^COverlap.exponent) (base^COverlap.exponent) ∧
      Good (I p l) ∧ upP p ∣ model-(v l)^2 ∧
      z + 2^k * affine (-(C e*X^10)) ∈ (I p l).comap inc := by
  obtain ⟨t,l,w,ht,_,_,he,_,hw,htw,k,hk,e,he0,hl⟩ := pole_parameters h hy
  obtain ⟨c,hc,hm,hd,hg⟩ := normal ht hw he0 hl
  refine ⟨k,hk,C c*raw t l w,l,e,hm,hd,hl,hg,
    hg.odd_pow base_full hk (by decide) (r:=COverlap.exponent) COverlap.exponent_odd,good hm _,?_,?_⟩
  · apply model_dvd (t:=t) hc
    rw [mul_left_comm,cover htw he]
  · rw [← H_close hl]
    exact H_mem _ _

end F519Half.CPole
