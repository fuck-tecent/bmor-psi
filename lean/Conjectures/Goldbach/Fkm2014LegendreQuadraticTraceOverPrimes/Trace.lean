import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Common

namespace Fkm2014
open Finset

variable {p : ℕ} [Fact p.Prime]

lemma abs_qr_le (x : ZMod p) : |qr p x| ≤ 1 := by
  by_cases h : x = 0
  · simp [h, qr]
  · rcases quadraticChar_dichotomy h with h' | h' <;> simp [qr, h']

lemma norm_weight (a : ℤ) (n : ℕ) : ‖weight p a n‖ ≤ 1 := by
  rw [weight, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_right (abs_qr_le _) (abs_nonneg _)).trans (by simpa using abs_qr_le (p := p) ((n : ZMod p) + (a : ZMod p)))

lemma qr_mul (x y : ZMod p) : qr p (x*y) = qr p x * qr p y := by
  simp [qr, map_mul]

lemma qr_square {x : ZMod p} (hx : x ≠ 0) : qr p x ^ 2 = 1 := by
  unfold qr
  exact_mod_cast quadraticChar_sq_one hx

lemma weight_mul (a : ℤ) (m n : ℕ) (hn : (n : ZMod p) ≠ 0) :
    weight p a (m*n) = ((qr p (m : ZMod p) *
       qr p ((m : ZMod p) + (a : ZMod p)*(n : ZMod p)⁻¹) : ℝ) : ℂ) := by
  unfold weight
  push_cast
  have he : (m:ZMod p)*n + a = ((m:ZMod p) + (a:ZMod p)*(n:ZMod p)⁻¹)*n := by
    field_simp
  rw [he, qr_mul, qr_mul]
  have hh := qr_square hn
  push_cast
  exact_mod_cast (show qr p (m:ZMod p) * qr p (n:ZMod p) *
      (qr p ((m:ZMod p) + (a:ZMod p)*(n:ZMod p)⁻¹) * qr p (n:ZMod p)) =
      qr p (m:ZMod p)*qr p ((m:ZMod p) + (a:ZMod p)*(n:ZMod p)⁻¹) by
    linear_combination (qr p (m:ZMod p) * qr p ((m:ZMod p)+(a:ZMod p)*(n:ZMod p)⁻¹)) * hh)

lemma shift_nonzero (a : ℤ) (ha : a.natAbs.Coprime p) : (a : ZMod p) ≠ 0 := by
  intro hz
  exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp ha.symm
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz))

lemma nat_inj_below {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : (i:ZMod p) = (j:ZMod p)) : i = j := by
  simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using congrArg ZMod.val h

lemma nat_ne_zero {n : ℕ} (hn : 0 < n) (hn' : n < p) : (n:ZMod p) ≠ 0 := by
  intro h
  exact hn.ne' (nat_inj_below hn' (Fact.out : Nat.Prime p).pos (by simpa using h))

lemma jacobi_eq (a : ℤ) (n : ℕ) :
    (jacobiSym ((n : ℤ)*((n : ℤ)+a)) p : ℝ) =
      qr p (n:ZMod p) * qr p ((n:ZMod p)+(a:ZMod p)) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simp [legendreSym, qr, map_mul]

end Fkm2014
