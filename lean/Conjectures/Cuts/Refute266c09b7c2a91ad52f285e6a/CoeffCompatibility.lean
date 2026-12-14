import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FrozenAnnulus
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.SmoothedMajor
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ArithmeticFamily
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction AnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
namespace SignedArcs

theorem principalCoefficient_eq_arithmetic (n q : ℕ) (hq : 0<q) :
    principalCoefficient rationalSlope (n:ℤ) q = (SignedRamanujan.coeff n q : ℂ) := by
  have he : (Nat.gcd n q).divisors = q.divisors.filter (fun d => d∣n) := by
    have hnq : Nat.gcd n q ≠ 0 := by
      intro h
      have hd := Nat.gcd_dvd_right n q
      rw [h,zero_dvd_iff] at hd
      exact hq.ne' hd
    ext d
    simp [Nat.mem_divisors,hnq,hq.ne',Nat.dvd_gcd_iff,and_comm]
  unfold principalCoefficient rationalSlope
  rw [ramanujanSum_eq_sum_divisors hq, Int.natAbs_neg, Int.natAbs_natCast, he,
    SignedRamanujan.coeff_divisor_formula]
  push_cast
  ring_nf
  congr 1
  exact sum_congr rfl (fun j _ => mul_comm _ _)

end SignedArcs
