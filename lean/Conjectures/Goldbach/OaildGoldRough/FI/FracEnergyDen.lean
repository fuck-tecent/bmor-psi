import Mathlib

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/FracEnergyDen.lean, Apache-2.0. -/

/-!
# Common denominators in a zero sum of rational numbers

For a sum of reduced fractions the square of their least common
denominator is at most the product of the denominators times the
denominator of their sum. This permits counting the possible lists of
denominators by one harmonic sum.
-/

open Finset
namespace FIGold.Fraction

theorem remove_gcd {a b s : ℕ} (ha : 0 < a) (h : a ∣ s*b) :
    a / a.gcd b ∣ s := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  refine (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right ?_
  apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left a b) hg).mpr
  rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  exact h

private theorem denominator_pair (x y : ℚ) :
    x.den * y.den ≤ (x+y).den * (x.den.gcd y.den)^2 := by
  have hx : x.den ∣ (x+y).den * y.den := by
    simpa only [add_sub_cancel_right] using Rat.sub_den_dvd (x+y) y
  have hy : y.den ∣ (x+y).den * x.den := by
    simpa only [add_sub_cancel_left] using Rat.sub_den_dvd (x+y) x
  have hd := remove_gcd y.den_pos hy
  rw [Nat.gcd_comm] at hd
  have hg := Nat.gcd_pos_of_pos_left y.den x.den_pos
  have h := (Nat.coprime_div_gcd_div_gcd hg).mul_dvd_of_dvd_of_dvd (remove_gcd x.den_pos hx) hd
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_of_dvd (x+y).den_pos h))
  rw [sq, mul_mul_mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

theorem denominator_product {ι : Type*} (S : Finset ι) (q : ι → ℚ) :
    (S.lcm fun i => (q i).den)^2 ≤ (∑ i ∈ S, q i).den * ∏ i ∈ S, (q i).den := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let L := S.lcm fun j => (q j).den
    let t := ∑ j ∈ S, q j
    let a := (q i).den
    have ha : 0 < a := (q i).den_pos
    have hg : 0 < a.gcd L := Nat.gcd_pos_of_pos_left L ha
    have hd : a.gcd t.den ∣ a.gcd L :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (Rat.den_sum_dvd_lcm_den S q))
    have h : a*t.den ≤ (q i + t).den * (a.gcd L)^2 :=
      (denominator_pair _ _).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hg hd) 2))
    rw [lcm_insert,lcm_eq_nat_lcm,sum_insert hi,prod_insert hi]
    change (a.lcm L)^2 ≤ (q i + t).den * (a * ∏ j ∈ S, (q j).den)
    apply le_of_mul_le_mul_left _ (pow_pos hg 2)
    calc
      _ = a^2 * L^2 := by rw [← mul_pow,Nat.gcd_mul_lcm,mul_pow]
      _ ≤ a^2 * (t.den * ∏ j ∈ S, (q j).den) := Nat.mul_le_mul_left _ ih
      _ = (a*t.den) * (a * ∏ j ∈ S, (q j).den) := by ring
      _ ≤ ((q i + t).den * (a.gcd L)^2) * (a * ∏ j ∈ S, (q j).den) :=
        Nat.mul_le_mul_right _ h
      _ = _ := by ring

theorem den_reduced {h : ℤ} {d : ℕ} (hd : 0 < d) (hc : h.natAbs.Coprime d) :
    ((h : ℚ) / d).den = d := by
  have h' := Rat.den_div_eq_of_coprime (a:=h) (b:=(d:ℤ))
    (by exact_mod_cast hd) (by simpa using hc)
  exact_mod_cast h'

theorem lcm_bound {m D : ℕ} (t : Fin (2*m) → ℤ × ℕ)
    (ht : ∀ i, 0 < (t i).2 ∧ (t i).2 ≤ D ∧ (t i).1.natAbs.Coprime (t i).2)
    (hz : ∑ i, ((t i).1 : ℚ) / (t i).2 = 0) :
    (univ.lcm fun i => (t i).2) ≤ D^m := by
  have hd (i) := den_reduced (ht i).1 (ht i).2.2
  have h := denominator_product univ (fun i => ((t i).1 : ℚ) / (t i).2)
  simp only [hd,hz,Rat.den_zero,one_mul] at h
  have hp : (∏ i, (t i).2) ≤ D^(2*m) := by
    simpa using prod_le_prod (s:=univ) (f:=fun i => (t i).2)
      (g:=fun _ => D) (fun i _ => (ht i).2.1)
  have h' := h.trans hp
  rw [show D^(2*m) = (D^m)^2 by rw [mul_comm 2 m,pow_mul]] at h'
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) h'

end FIGold.Fraction
