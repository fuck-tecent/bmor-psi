import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.RingTheory.Coprime.Basic

namespace FctCube15

theorem no_norm {s t q a : ℤ} (hc : IsCoprime s t)
    (hj : jacobiSym a q.natAbs = -1) (hd : q ∣ s ^ 2 - a * t ^ 2) : False := by
  obtain ⟨p, hp, hpq, hpa⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have : Fact p.Prime := ⟨hp⟩
  have hdq : (p : ℤ) ∣ q := by
    rw [← Int.dvd_natAbs]
    exact_mod_cast hpq
  obtain ⟨hs, ht⟩ := jacobiSym.prime_dvd_of_eq_neg_one hpa (hdq.trans hd)
  have hu := Int.isUnit_iff.mp (hc.isUnit_of_dvd' hs ht)
  have := hp.two_le
  omega

theorem no_plus_two {s t q : ℤ} (hc : IsCoprime s t) (hq : 0 < q) (h8 : q % 8 = 5)
    (hd : q ∣ s ^ 2 + 2 * t ^ 2) : False := by
  refine no_norm (q := q) (a := -2) hc ?_ (by simpa using hd)
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd q.natAbs)]
  change jacobiSym (-2) (q.natAbs % 8) = -1
  rw [show q.natAbs % 8 = 5 by omega]
  norm_num

theorem no_plus_six {s t q : ℤ} (hc : IsCoprime s t) (hq : 0 < q) (h8 : q % 8 = 5)
    (h3 : q % 3 = 1) (hd : q ∣ s ^ 2 + 6 * t ^ 2) : False := by
  refine no_norm (q := q) (a := -6) hc ?_ (by simpa using hd)
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd q.natAbs)]
  change jacobiSym (-6) (q.natAbs % 24) = -1
  rw [show q.natAbs % 24 = 13 by omega]
  norm_num

theorem no_minus_six {s t q : ℤ} (hc : IsCoprime s t) (hq : 0 < q) (h8 : q % 8 = 5)
    (h3 : q % 3 = 1) (hd : q ∣ s ^ 2 - 6 * t ^ 2) : False := by
  refine no_norm hc ?_ hd
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd q.natAbs)]
  change jacobiSym 6 (q.natAbs % 24) = -1
  rw [show q.natAbs % 24 = 13 by omega]
  norm_num

theorem no_plus_one {s t q : ℤ} (hc : IsCoprime s t) (hq : 0 < q) (h4 : q % 4 = 3)
    (hd : q ∣ s ^ 2 + t ^ 2) : False := by
  refine no_norm (q := q) (a := -1) hc ?_ (by simpa using hd)
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd q.natAbs)]
  change jacobiSym (-1) (q.natAbs % 4) = -1
  rw [show q.natAbs % 4 = 3 by omega]
  norm_num

end FctCube15
