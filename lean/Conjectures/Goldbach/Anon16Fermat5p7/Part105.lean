import Conjectures.Goldbach.Anon16Fermat5p7.Part084
import Conjectures.Goldbach.Anon16Fermat5p7.Part104

namespace F57Half.COverlap
open Polynomial GoodTwo CLocalTwo
open LocalTwo (B upP)
open Fermat57.C7Monic (generate_all)
noncomputable section

abbrev c7f : ℚ[X] := X^7 - C (-(5^7/4))
def pointP : Ideal Rational := Ideals.pointIdeal c7f 5 (625/2)

theorem inc_affine (p : B[X]) : inc (affine p) = (⟨upP p,0⟩ : Rational) := by
  apply QuadraticAlgebra.ext
  · change upP p-CLocalTwo.shift*upP 0 = upP p
    rw [map_zero,mul_zero,sub_zero]
  · exact map_zero _

theorem goodP : Good pointP := by
  refine ⟨X-C 5,monic_X_sub_C _,?_⟩
  rw [inc_affine]
  have h : upP (X-C 5) = X-C 5 := by
    change (X-C 5 : B[X]).map LocalTwo.up = X-C 5
    rw [Polynomial.map_sub,map_X,map_C,map_ofNat]
  rw [h]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem step_half (I : Ideal Rational) (hi : Good I) :
    ∃ (e : ℕ) (L : Ideal Rational) (u : Integral),
      e ≤ 1 ∧ Good L ∧ CLocalTwo.red u ≠ 0 ∧ (∃ p : B[X], p.Monic ∧ u ∣ affine p) ∧
      (L.comap inc)^2 = Ideal.span {u} * (I.comap inc) * (pointP.comap inc)^e := by
  rcases generate_all I hi.nonzero with h|h
  · obtain ⟨L,u,hL,hu,hp,he⟩ := integralHalf I hi h
    exact ⟨0,L,u,by decide,hL,hu,hp,by rw [pow_zero,mul_one,he]⟩
  · obtain ⟨L,u,hL,hu,hp,he⟩ := integralHalf (I*pointP) (hi.mul goodP) h
    exact ⟨1,L,u,by decide,hL,hu,hp,by rw [pow_one,he,contractMul,mul_assoc]⟩




theorem iterate_half (n : ℕ) (I : Ideal Rational) (hi : Good I) :
    ∃ (m : ℕ) (L : Ideal Rational) (u : Integral),
      m < 2^n ∧ Good L ∧ CLocalTwo.red u ≠ 0 ∧ (∃ p : B[X], p.Monic ∧ u ∣ affine p) ∧
      (L.comap inc)^(2^n) = Ideal.span {u} * (I.comap inc) * (pointP.comap inc)^m := by
  let _ := ASDomain chartSeven
  induction n generalizing I with
  | zero =>
    refine ⟨0,I,1,by simp,hi,by simp,⟨1,monic_one,one_dvd _⟩,?_⟩
    rw [pow_zero,pow_zero,pow_one,mul_one,Ideal.span_singleton_eq_top.mpr isUnit_one,
      Ideal.top_mul]
  | succ n ih =>
    obtain ⟨e,J,v,he,hJ,hv,⟨p,hp,hvp⟩,hstep⟩ := step_half I hi
    obtain ⟨m,L,u,hm,hL,hu,⟨q,hq,huq⟩,hit⟩ := ih J hJ
    refine ⟨e+2*m,L,u^2*v,?_,hL,?_,⟨q^2*p,(hq.pow _).mul hp,?_⟩,?_⟩
    · rw [pow_succ];omega
    · rw [map_mul,map_pow];exact mul_ne_zero (pow_ne_zero 2 hu) hv
    · rw [map_mul,map_pow];exact mul_dvd_mul (pow_dvd_pow_of_dvd huq _) hvp
    · rw [pow_succ (2:ℕ) n,pow_mul,hit,mul_pow,mul_pow,hstep,
        ←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_pow,
        pow_add,mul_comm 2 m,pow_mul]
      ring

end
end F57Half.COverlap
