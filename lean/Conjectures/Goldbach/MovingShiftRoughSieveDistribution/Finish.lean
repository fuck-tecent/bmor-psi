import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.MovingShiftRoughSieveDistribution.Primes
import Conjectures.Goldbach.MovingShiftRoughSieveDistribution.Shift
import Conjectures.Goldbach.MovingShiftRoughSieveDistribution.Size
import Conjectures.Goldbach.MovingShiftRoughSieveDistribution.Decay
import Conjectures.Goldbach.MovingShiftRoughSieveDistribution.Divisors

namespace Rough
open Finset Filter Real

theorem distribution (hgrh : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    (by
  classical
  exact
    ∀ A K : ℝ, 0 < A → 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,

    ∀ X : ℕ, Y ≤ 5*X → 2*X ≤ Y →
    ∀ c s : ℤ, c ≠ 0 → Even c → c.natAbs ≤ 2*Y → (s = 1 ∨ s = -1) →
    let I := Finset.Ioc X (2*X)
    let m := fun p : ℕ => (c+s*(p:ℤ)).toNat
    (∀ p ∈ I, Y ≤ 3*m p ∧ m p ≤ 2*Y) →
    let P := I.filter Nat.Prime

    let R := (Finset.Icc 2 Y).filter fun r => Nat.Prime r ∧ ¬ r ∣ c.natAbs ∧
      r^24 ≤ Y ∧ Y ≤ r^42
    let D := fun r : ℕ => (Finset.Icc 1 Y).filter fun d =>
      d^20 ≤ Y^9 ∧ Squarefree d ∧ Nat.Coprime d (r*c.natAbs)
    let E := fun r d : ℕ => (∑ p ∈ P.filter (fun p => r*d ∣ m p), Real.log p)
      - (X : ℝ) / Nat.totient (r*d)
    (∑ r ∈ R, ∑ d ∈ D r, K^(d.primeFactors.card) * |E r d|) ≤
      C * X / (Real.log Y)^A) := by
  intro A K _ hk
  obtain ⟨C,hc,h⟩ := Conjectures.Goldbach.GrhProgressionError hgrh
  obtain ⟨B,hb,w⟩ := divisor_bound K hk
  let U := 18*C+2
  have hu : 0 < U := by unfold U; positivity
  refine ⟨5*B*U,by positivity,?_⟩
  obtain ⟨Y₀,g⟩ := eventually_atTop.mp
    ((primes C hc h).and ((decay A B U hb hu).and (eventually_gt_atTop 1)))
  refine ⟨Y₀,?_⟩
  intro Y hy X xy yx c s _ _ _ hs I m hm P R D E
  obtain ⟨a,b,t⟩ := g Y hy
  have hr (r) (u : r ∈ R) : 1 ≤ r ∧ r^24 ≤ Y := by
    obtain ⟨_,p,_,r24,_⟩ := mem_filter.mp u
    exact ⟨p.pos,r24⟩
  have hd (r) (_ : r ∈ R) (d) (v : d ∈ D r) : 1 ≤ d ∧ d^20 ≤ Y^9 :=
    ⟨(mem_Icc.mp (mem_filter.mp v).1).1,(mem_filter.mp v).2.1⟩
  apply le_trans _ (b X xy)
  apply size Y R D hr hd _ (by positivity)
  intro r u d v
  have bound := modulus_bound Y r d t (hr r u).2 (hd r u d v).2
  have cp : c.natAbs.Coprime (r*d) := by
    obtain ⟨_,pr,nd,_,_⟩ := mem_filter.mp u
    have cd := (mem_filter.mp v).2.2.2
    exact (pr.coprime_iff_not_dvd.mpr nd).symm.mul_right (Nat.coprime_mul_iff_right.mp cd).2.symm
  have pq : 0 < r*d := Nat.mul_pos (hr r u).1 (hd r u d v).1
  obtain ⟨k,ck,z⟩ := shift Y X (by omega) c s hs (fun p i => (hm p i).1) (r*d) pq cp
  have eqn : P.filter (fun p => r*d ∣ m p) = P.filter (fun p => p % (r*d) = k % (r*d)) := by
    exact filter_congr (fun p hp => z p (mem_filter.mp hp).1)
  have est : |E r d| ≤ U * Real.sqrt Y * Real.log Y^2 := by
    unfold E
    rw [eqn]
    exact a X xy yx (r*d) k pq bound ck
  have kw : K^d.primeFactors.card ≤ B * (Y:ℝ)^(1/240:ℝ) := by
    refine (w d (hd r u d v).1).trans (mul_le_mul_of_nonneg_left ?_ hb.le)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (mem_Icc.mp
      (mem_filter.mp v).1).2) (by norm_num)
  exact mul_le_mul kw est (abs_nonneg _) (by positivity)

end Rough

