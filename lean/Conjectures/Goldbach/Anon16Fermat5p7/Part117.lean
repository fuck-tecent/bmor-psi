import Conjectures.Goldbach.Anon16Fermat5p7.Part115
import Conjectures.Goldbach.Anon16Fermat5p7.Part116
import Conjectures.Goldbach.Anon16Fermat5p7.Part105

namespace F57Half.COverlap
open Polynomial GoodTwo CLocalTwo F57BoundedPole F57Profile
open LocalTwo (B down downP downSurj)
noncomputable section
local instance : CharZero B := baseZero
local instance : Algebra Integral Rational := chartAlgebra

theorem cancelTwo (J : Ideal Rational) :
    ∀ t : Integral, 2*t ∈ (J.comap inc)^11 → t ∈ (J.comap inc)^11 := by
  intro t ht
  rw [←contractPow,Ideal.mem_comap,map_mul] at ht
  rw [←contractPow,Ideal.mem_comap]
  have h : IsUnit (inc 2) := by
    let _ := awayChart
    exact IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
  exact ((J^11).unit_mul_mem_iff_mem h).mp ht

theorem closeTop {n k : ℕ} (J : Ideal Rational) {g : Fiber}
    (he : ((J.comap inc).map CLocalTwo.red)^11=Ideal.span {g})
    (ha : Approx (J.comap inc) g.norm.natDegree (n+1))
    (q : B[X]) (H : Integral) (ε : B) (hq : q.Monic)
    (hd : ∀ t ∈ (J.comap inc)^11, q ∣ t.norm) (hk : 0 < k) (hn : k ≤ n)
    (hH : CLocalTwo.red H ≠ 0) (hb : H.norm.natDegree ≤ q.natDegree)
    (hε : H.norm.coeff q.natDegree=ε)
    (haH : Near ((J.comap inc)^11) k H) :
    TopAgree k q.natDegree H.norm (C ε*q) := by
  obtain ⟨Y,hy,hy',haY⟩ := ha
  change Near ((J.comap inc)^11) (n+1) Y at haY
  rw [← Ideal.map_pow] at he
  have hdeg := match_degree hq he hd haY hy' hy haH hk hH hb
  obtain ⟨G,⟨t,ht,e,hGe⟩,hGn,E,hE⟩ := extend_one he (cancelTwo J)
    (haY.weaken (Nat.succ_le_succ hn)) hy' hy haH (by rwa [hdeg])
  rw [hdeg] at hGn
  apply normCoeff G H t e q ε k hq hGn (hd _ ht) hGe _ hε
  have hH' := (integralBounds _ _).mp hb
  have hG' := (integralBounds _ _).mp hGn
  obtain ⟨h1,h2⟩ := decompose hE
  have hev := bounded_diff hH' hG' h1 h2
  have heq (z : Integral) : z.norm=normPoly (X^7+5^6) 125 z.re z.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  rw [heq,heq G,h1,h2]
  exact (norm_linear_top H.re H.im E.re E.im _ hH' hev hk).symm

theorem Good.pow (I : Ideal Rational) (hi : Good I) (m : ℕ) : Good (I^m) := by
  obtain ⟨p,hp,hm⟩ := hi
  refine ⟨p^m,hp.pow m,?_⟩
  rw [map_pow,map_pow]
  exact Ideal.pow_mem_pow hm m

theorem readout (n : ℕ) (I : Ideal Rational) (hi : Good I) :
    ∃ m : ℕ, m<2^n ∧ ∀ (q : B[X]) (k : ℕ) (H : Integral) (ε : B),
      q.Monic →
      (∀ t ∈ ((I.comap inc)*(pointP.comap inc)^m)^11, q∣t.norm) →
      0<k → k≤n → CLocalTwo.red H≠0 → H.norm.natDegree ≤ q.natDegree →
      H.norm.coeff q.natDegree=ε →
      (∃ t ∈ ((I.comap inc)*(pointP.comap inc)^m)^11, ∃ e : Integral, H=t+2^k*e) →
      TopAgree k q.natDegree H.norm (C ε*q) := by
  obtain ⟨m,L,u,hm,hl,hu,hup,hh⟩ := iterate_half n I hi
  let J := I*pointP^m
  have hj : Good J := hi.mul (Good.pow _ goodP m)
  have hj' : J.comap inc = I.comap inc*(pointP.comap inc)^m := by
    unfold J;rw [contractMul,contractPow]
  rw [mul_assoc,←hj'] at hh
  obtain ⟨g,_,he,ha⟩ := approxAt J L hj hl n u hu hup hh
  refine ⟨m,hm,?_⟩
  rw [←hj']
  intro q k H ε hq hd hk hn hH hb hε haH
  exact closeTop J he ha q H ε hq hd hk hn hH hb hε haH

end
end F57Half.COverlap
