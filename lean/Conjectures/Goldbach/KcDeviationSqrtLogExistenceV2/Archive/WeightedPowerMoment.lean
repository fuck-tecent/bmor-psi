import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Source: KcDeviationNearPointGrh.WeightedPowerMoment by woainiaki13,
   Goldbach research desk commit 3413fe01836381717de664b3d7f829950268b7e4. -/

open Finset

namespace KcNearGcdMass
private theorem coprime_indicator (u v : ℕ) (hu : 0 < u) :
    (∑ c ∈ u.divisors, if c ∣ v then (ArithmeticFunction.moebius c : ℝ) else 0) =
      if u.gcd v = 1 then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  have he : u.divisors.filter (fun c => c ∣ v) = (u.gcd v).divisors := by
    ext c
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hu.ne', (Nat.gcd_pos_of_pos_left v hu).ne']
  rw [he]
  have hz : ∑ i ∈ (u.gcd v).divisors, (ArithmeticFunction.moebius i : ℤ) =
      if u.gcd v = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  split_ifs at * with eq <;> exact_mod_cast hz

theorem exact_gcd_indicator (g u l : ℕ) (hg : 0 < g) (hu : 0 < u) :
    (∑ c ∈ u.divisors, if g*c ∣ l then (ArithmeticFunction.moebius c : ℝ) else 0) =
      if (g*u).gcd l = g then 1 else 0 := by
  by_cases h : g ∣ l
  · obtain ⟨v, rfl⟩ := h
    have hh : (g*u).gcd (g*v) = g ↔ u.gcd v = 1 := by
      rw [Nat.gcd_mul_left]
      constructor
      · intro e
        exact Nat.eq_of_mul_eq_mul_left hg (show g * u.gcd v = g * 1 by simpa using e)
      · intro e; simp [e]
    simpa only [Nat.mul_dvd_mul_iff_left hg, hh] using coprime_indicator u v hu
  · have hh : (g*u).gcd l ≠ g := fun e => h (e ▸ Nat.gcd_dvd_right (g*u) l)
    simp only [if_neg hh]
    apply sum_eq_zero
    intro c hc
    exact if_neg (fun hc' => h ((dvd_mul_right g c).trans hc'))

end KcNearGcdMass
