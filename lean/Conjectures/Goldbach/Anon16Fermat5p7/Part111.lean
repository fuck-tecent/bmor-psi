import Conjectures.Goldbach.Anon16Fermat5p7.Part110

noncomputable section
namespace F57Half.CPole
open Polynomial F57Profile Ideals F57Lattice
open LocalTwo (B up down upP upInj)
open COverlap (Good affine z pointP)
open CLocalTwo (Integral Rational inc)

theorem z_integral {t : B} {w : ℚ} (he : w^2+125*w=(up t)^7+5^6) :
    ∃ b : B, up b=w ∧ b^2+125*b=t^7+5^6 := by
  rcases unit_or_den w with ⟨b,hb⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨b,hb,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hb] using he
  · have hu : a^2+125*a*2^n=(t^7+5^6)*(2^n)^2 := by
      apply upInj
      simp only [map_add,map_mul,map_pow,map_ofNat,←heq]
      linear_combination (2^n)^2*he
    have hd := congrArg down hu
    simp only [map_pow,map_mul,map_add,map_ofNat,show (2:GoodTwo.K)=0 by decide,zero_pow hn.ne',
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
    exact False.elim (pow_ne_zero 2 ha hd)

theorem integral_of_near {F : Integral}
    (hf : Approx ((pointP.comap inc)^11) 1 F)
    (hn : ∀ {k : ℕ} (J : Ideal Rational), Good J → ∀ p : B[X], p.Monic → p.natDegree=7 →
      0<k → Perturb down k 7 3 p (X^7+5^6) →
      (∀ m : ℕ, ∀ t ∈ ((J.comap inc)*(pointP.comap inc)^m)^11, (p*(X-C 5)^m)^11 ∣ t.norm) →
      (∀ m : ℕ, Approx (((J.comap inc)*(pointP.comap inc)^m)^11) (depth k m) (z^11*F^m)) → False)
    {x w : ℚ} (he : w^2+125*w=x^7+5^6) :
    ∃ a b : B, up a=x ∧ up b=w ∧ b^2+125*b=a^7+5^6 := by
  have hx : ∃a : B, up a=x := by
    by_contra h
    obtain ⟨k,hk,p,l,e,hm,hd,_,hp,_,hi,hdiv,hz⟩ := at_pole h he
    exact hn (I p l) hi p hm hd hk hp (pole_norm hm hdiv) (pole_near hf hz)
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb,h⟩ := z_integral (t:=a) (w:=w) (by rw [ha];exact he)
  exact ⟨a,b,ha,hb,h⟩

end F57Half.CPole
