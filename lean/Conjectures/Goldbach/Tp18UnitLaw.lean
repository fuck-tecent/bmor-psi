import Conjectures.QuadraticPrimes.FiDiagonalFormLocalAndClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Finset
namespace Tp18
variable {p : ℕ} [Fact p.Prime]

lemma liftSum (n : ℕ) (F : ZMod p → ℤ) :
    (∑ x ∈ range (p*n), F x) = (∑ x : ZMod p, F x) * (n : ℤ) := by
  rw [FiDiag.blocks p n (fun x => F x), ← FiDiag.rangeZ, sum_mul]
  apply sum_congr rfl
  intro x _
  simp [mul_comm]

lemma total (hp : 2 < p) (n : ℕ) (t : ℚ) :
    (∑ x ∈ range (p*n), if (p : ℤ) ∣ (x : ℤ) then (0 : ℚ)
       else 1 + t * legendreSym p x) = ((p : ℚ)-1)*n := by
  let I := fun x : ZMod p => if x ≠ 0 then (1 : ℤ) else 0
  have hi := liftSum n I
  have hi' : (∑ x : ZMod p, I x) = (p : ℤ)-1 := by
    unfold I
    rw [FiDiag.withoutZero (fun _ => 1)]
    simp [ZMod.card]
  rw [hi'] at hi
  have hs := liftSum n (quadraticChar (ZMod p))
  rw [quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega), zero_mul] at hs
  have hiq := congrArg (Int.cast : ℤ → ℚ) hi
  have hsq := congrArg (Int.cast : ℤ → ℚ) hs
  push_cast at hiq hsq
  calc
    _ = ∑ x ∈ range (p*n), ((I x : ℚ) + t * (quadraticChar (ZMod p) x : ℚ)) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast]
      by_cases h : (x : ZMod p) = 0 <;> simp [I, legendreSym, h]
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hiq, hsq, mul_zero, add_zero]

lemma unit (e : ℕ) (he : 1 ≤ e) (a : ℤ) :
    Int.gcd a (↑(p^e : ℕ)) = 1 ↔ ¬ (p : ℤ) ∣ a := by
  rw [Int.natCast_dvd]
  unfold Int.gcd
  rw [Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_pow_right_iff he,
    Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]

end Tp18

theorem Conjectures.Goldbach.Tp18UnitLaw : (by
  classical
  exact
    ∀ c d : ℤ, 0 < c → 0 < d → Int.gcd c d = 1 →
    let S := fun (m : ℕ) (a : ℤ) =>
      (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
        Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
    let w := fun (m : ℕ) (a : ℤ) => if Int.gcd a m = 1 then (S m a : ℚ) else 0
    let R := fun (m : ℕ) (a : ℤ) => w m a / (∑ x ∈ Finset.range m, w m x)
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
    let t : ℚ := if (p : ℤ) ∣ d then legendreSym p c else if (p : ℤ) ∣ c then legendreSym p d
      else -(legendreSym p d : ℚ) / ((p : ℚ)-1-legendreSym p (-c*d))
    ∀ (e : ℕ), 1 ≤ e → ∀ a : ℤ,
      R (p^e) a = if (p : ℤ) ∣ a then 0 else
        (1 + t * legendreSym p a) / (((p : ℚ)-1) * (p : ℚ)^(e-1))) := by
  intro c d hc hd hg S w R p inst hp t e he a
  have hpq : (2 : ℚ) < p := by exact_mod_cast hp
  have bound : (legendreSym p (-c*d) : ℚ) ≤ 1 := by
    suffices legendreSym p (-c*d) ≤ 1 by exact_mod_cast this
    by_cases h : ((-c*d : ℤ) : ZMod p) = 0
    · rw [(legendreSym.eq_zero_iff _ _).mpr h]; decide
    have := legendreSym.eq_one_or_neg_one p h
    omega
  have pos : 0 < (p : ℚ)-1-legendreSym p (-c*d) := by linarith
  have pos' : 0 < (p : ℚ)-1 := by linarith
  let K : ℚ := if (p : ℤ) ∣ d then (p : ℚ)^e else if (p : ℤ) ∣ c then
      (p : ℚ)^(e-1) * (p-1 : ℚ) else
      (p : ℚ)^(e-1) * ((p : ℚ)-1-legendreSym p (-c*d))
  have hk : K ≠ 0 := by
    have pp : (0 : ℚ) < p := by linarith
    unfold K
    split_ifs <;> positivity
  have four : legendreSym p (-4*c*d) = legendreSym p (-c*d) := by
    rw [show -4*c*d = 2^2 * (-c*d) by ring, legendreSym.mul,
      legendreSym.sq_one' p (a := 2) (by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp), one_mul]
  have hw (b : ℤ) : w (p^e) b =
      K * (if (p : ℤ) ∣ b then 0 else 1 + t * legendreSym p b) := by
    dsimp only [w]
    by_cases hb : (p : ℤ) ∣ b
    · rw [if_neg (mt (Tp18.unit e he b).mp (not_not.mpr hb)), if_pos hb, mul_zero]
    rw [if_pos ((Tp18.unit e he b).mpr hb), if_neg hb]
    have H := Conjectures.QuadraticPrimes.FiDiagonalFormLocalAndClasses.1 c d b p e hc hd hg hp he hb
    change (S (p^e) b : ℤ) = _ at H
    rw [four, legendreSym.mul p b c, legendreSym.mul p b d] at H
    have Hq := congrArg (Int.cast : ℤ → ℚ) H
    push_cast at Hq
    rw [Hq]
    dsimp only [K, t]
    have hn := pos.ne'
    split_ifs <;> push_cast <;> field_simp <;> ring
  have den : (∑ x ∈ range (p^e), w (p^e) x) = K * (((p : ℚ)-1) * (p : ℚ)^(e-1)) := by
    simp_rw [hw]
    rw [← mul_sum, show p^e = p * p^(e-1) by rw [← pow_succ', Nat.sub_add_cancel he],
      Tp18.total hp]
    push_cast
    rfl
  dsimp only [R]
  rw [den, hw, mul_div_mul_left _ _ hk]
  split <;> simp_all only [zero_div, if_true, if_false]

