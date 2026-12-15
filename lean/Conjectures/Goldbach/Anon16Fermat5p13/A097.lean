import Conjectures.Goldbach.Anon16Fermat5p13.A095
import Conjectures.Goldbach.Anon16Fermat5p13.A053

/- Adapted from Anon16Fermat5p11.Part097 by bangbangcow. -/
section
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo F513BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

theorem redPow {m : ℕ} (hm : 0 < m) (e : Integral) : CLocalTwo.red (2^m*e) = 0 := by
  rw [redZero]
  exact dvd_mul_of_dvd_left (dvd_pow_self (2:Integral) hm.ne') _

theorem fiber_le {g l : Fiber} (hl : l ≠ 0) (he : Ideal.span {l} ≤ Ideal.span {g}) :
    g.norm.natDegree ≤ l.norm.natDegree := by
  obtain ⟨r,hr⟩ := (show g ∣ l from Ideal.span_singleton_le_span_singleton.mp he)
  have hn : g.norm*r.norm ≠ 0 := by rw [← map_mul,←hr];exact ASNormNe chartThirteen hl
  rw [hr,map_mul,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _

theorem fiber_degree {g l : Fiber} (hg : g ≠ 0) (hl : l ≠ 0) (he : Ideal.span {g}=Ideal.span {l}) :
    g.norm.natDegree=l.norm.natDegree :=
  le_antisymm (fiber_le hl he.ge) (fiber_le hg he.le)

local instance : IsDomain F513Residue.Special.S := F513Residue.Special.domain
noncomputable abbrev exponent := Nat.card (ClassGroup F513Residue.Special.S)

theorem exponent_odd : Odd exponent := F513Residue.Special.odd_card

def Approx (I : Ideal Integral) (M n : ℕ) : Prop :=
    ∃ k : Integral, CLocalTwo.red k ≠ 0 ∧ k.norm.natDegree ≤ M ∧
      ∃ t ∈ I^exponent, ∃ e : Integral, k=t+2^n*e

theorem first (I : Ideal Integral) (g : Fiber) (hg : g ≠ 0)
    (he : (I.map CLocalTwo.red)^exponent=Ideal.span {g}) : Approx I g.norm.natDegree 1 := by
  obtain ⟨k,hk,hN⟩ := lowLift g
  have hh : g ∈ (I^exponent).map CLocalTwo.red := by rw [Ideal.map_pow,he];exact Ideal.subset_span (by simp)
  obtain ⟨t,ht,ht'⟩ := (Ideal.mem_map_iff_of_surjective CLocalTwo.red redSurj).mp hh
  obtain ⟨e,ha⟩ := redZero.mp (show CLocalTwo.red (k-t)=0 by rw [map_sub,hk,ht',sub_self])
  refine ⟨k,by rw [hk];exact hg,hN,t,ht,e,?_⟩
  rw [pow_one];linear_combination ha

end
end F513Half.COverlap
end

section
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo F513BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

theorem powerApprox (I : Ideal Integral) {k t e : Integral} (ht : t ∈ I)
    (he : k=t+2*e) (n : ℕ) :
    ∃ q ∈ I^(2^n), ∃ c : Integral, k^(2^n)=q+2^(n+1)*c := by
  induction n with
  | zero => exact ⟨t,by simpa, e,by simpa⟩
  | succ n ih =>
    obtain ⟨q,hq,c,hc⟩ := ih
    rw [pow_succ (2:ℕ) n,pow_mul,pow_mul]
    exact square_lift _ (Nat.succ_pos n) hq hc

theorem residuePrincipal (I : Ideal Rational) (hi : Good I) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g} := by
  let _ := ASDomain chartThirteen
  let _ := integralNoetherian
  let _ := integralDomain
  let _ := chartAlgebra
  let _ := awayChart
  exact F513Residue.Special.odd_principal _ (underNonzero redKer hi.nonzero)

end
end F513Half.COverlap
end
