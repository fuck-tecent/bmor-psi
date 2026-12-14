import Conjectures.Goldbach.Anon16Fermat5p7.Part066
import Conjectures.Goldbach.Anon16Fermat5p7.Part068
import Conjectures.Goldbach.Anon16Fermat5p7.Part069

namespace F57Half.Overlap
open Polynomial LocalTwo
noncomputable section

def IntegralLimit : Prop :=
  ∀ (I : Ideal Integral) (p : B[X]), p.Monic → (algebraMap B[X] Integral) p ∈ I →
    ∀ g : Fiber, g ≠ 0 → (I.map LocalTwo.red)^11 = Ideal.span {g} →
    (∀ n : ℕ, ∃ k : Integral, LocalTwo.red k ≠ 0 ∧ k.norm.natDegree ≤ g.norm.natDegree ∧
      ∃ t ∈ I^11, ∃ e : Integral, k=t+2^n*e) →
    ∃ k ∈ I^11, LocalTwo.red k ≠ 0 ∧ k.norm.natDegree ≤ g.norm.natDegree

theorem principalGood (hl : IntegralLimit) (I : Ideal Rational) (hi : Good I) :
    ∃ t : Rational, t ≠ 0 ∧ I^11=Ideal.span {t} := by
  obtain ⟨g,hg,he,h⟩ := approxAll I hi
  obtain ⟨p,hp,hm⟩ := hi
  obtain ⟨k,hk,hk0,hd⟩ := hl (I.comap inc) p hp hm g hg he h
  refine ⟨inc k,?_,exact_gen I g k he hk hk0 hd⟩
  intro h0
  apply hk0
  rw [incInj (h0.trans (map_zero inc).symm),map_zero]

theorem principalAll (hl : IntegralLimit) (I : Ideal Rational) (hi : I ≠ ⊥) :
    ∃ t : Rational, t ≠ 0 ∧ I^11=Ideal.span {t} := by
  let _ := rationalDomain
  obtain ⟨J,p,a,hp,hm,ha,hJ⟩ := normalizeIdeal I hi
  obtain ⟨s,hs,he⟩ := principalGood hl J ⟨p,hp,hm⟩
  have hh : Ideal.span {inc (affine p)^11}*I^11=Ideal.span {a^11*s} := by
    rw [←Ideal.span_singleton_pow,←mul_pow,←hJ,mul_pow,he,
      Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]
  exact dividePrincipal _ (pow_ne_zero _ (affineNe hp)) (mul_ne_zero (pow_ne_zero _ ha) hs) hh

theorem noD7 (hl : IntegralLimit) (x y : ℚ) : y^2 ≠ 4*x^7+5^9 := by
  intro hp
  let I : Ideal Rational := Ideals.pointIdeal Ideals.chartD x (y/2)
  have hn : I ≠ ⊥ := by
    intro e
    have h : Ideals.linear Ideals.chartD (y/2) ∈ I := Ideal.subset_span (by simp)
    rw [e,Submodule.mem_bot] at h
    exact one_ne_zero (show (1:ℚ[X])=0 from congrArg QuadraticAlgebra.im h)
  obtain ⟨s,_,hs⟩ := principalAll hl I hn
  apply Ideals.noPrincipalMonic11 hp
  exact ⟨⟨s,hs⟩⟩

end
end F57Half.Overlap
