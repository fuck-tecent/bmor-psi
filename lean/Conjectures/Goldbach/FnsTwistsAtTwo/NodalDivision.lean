import Mathlib.Algebra.CharP.Two
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Tactic.LinearCombination

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open Polynomial WeierstrassCurve
open scoped nonZeroDivisors

variable {k : Type*} [Field k]

private def powerDifference (w : k) (m : ℤ) : k :=
  w ^ m - w ^ (-m)

private def nodalSequence (w : k) (m : ℤ) : k :=
  powerDifference w m * (powerDifference w 1) ^ (-(m ^ 2))

private theorem powerDifference_pair {w : k} (hw : w ≠ 0) (p q : ℤ) :
    powerDifference w (p + q) * powerDifference w (p - q) =
      powerDifference w p ^ 2 - powerDifference w q ^ 2 := by
  have hp : w ^ p * w ^ (-p) = 1 := by rw [← zpow_add₀ hw, add_neg_cancel, zpow_zero]
  have hq : w ^ q * w ^ (-q) = 1 := by rw [← zpow_add₀ hw, add_neg_cancel, zpow_zero]
  simp only [powerDifference, sub_eq_add_neg p q, neg_add, neg_neg, zpow_add₀ hw]
  linear_combination (2 - (w ^ q) ^ 2 - (w ^ (-q)) ^ 2) * hp +
    ((w ^ p) ^ 2 + (w ^ (-p)) ^ 2 - 2) * hq

/-- The terms of the elliptic sequence relation have the same power of the normalizing factor. -/
private theorem nodalSequence_pair {w : k} (hw : w ≠ 0) (hd : powerDifference w 1 ≠ 0)
    (p q r : ℤ) :
    nodalSequence w (p + q) * nodalSequence w (p - q) * nodalSequence w r * nodalSequence w r =
      (powerDifference w p ^ 2 - powerDifference w q ^ 2) * powerDifference w r ^ 2 *
        powerDifference w 1 ^ (-(2 * (p ^ 2 + q ^ 2 + r ^ 2))) := by
  let d := powerDifference w 1
  unfold nodalSequence
  calc
    _ = (powerDifference w (p + q) * powerDifference w (p - q) * powerDifference w r ^ 2) *
          (d ^ (-((p + q) ^ 2)) * d ^ (-((p - q) ^ 2)) * d ^ (-(r ^ 2)) * d ^ (-(r ^ 2))) := by
      dsimp only [d]
      ring
    _ = _ := by
      rw [powerDifference_pair hw, ← zpow_add₀ hd, ← zpow_add₀ hd, ← zpow_add₀ hd]
      congr 2
      ring

private theorem nodalSequence_isElliptic {w : k} (hw : w ≠ 0) (hd : powerDifference w 1 ≠ 0) :
    IsEllipticSequence (nodalSequence w) := by
  intro p q r
  simp only [IsEllipticNet.rel, add_zero, nodalSequence_pair hw hd]
  rw [show -(2 * (p ^ 2 + r ^ 2 + q ^ 2)) = -(2 * (p ^ 2 + q ^ 2 + r ^ 2)) by ring,
    show -(2 * (q ^ 2 + r ^ 2 + p ^ 2)) = -(2 * (p ^ 2 + q ^ 2 + r ^ 2)) by ring]
  ring

variable [CharP k 2]

private theorem powerDifference_double {w : k} (hw : w ≠ 0) (m : ℤ) :
    powerDifference w (2 * m) = powerDifference w m ^ 2 := by
  simp only [powerDifference, two_mul, neg_add, zpow_add₀ hw, CharTwo.sub_eq_add,
    pow_two, CharTwo.add_mul_self]

private theorem nodalSequence_eq_normEDS {w : k} (hw : w ≠ 0) (hd : powerDifference w 1 ≠ 0) :
    let x := (powerDifference w 1 ^ 2)⁻¹
    nodalSequence w = normEDS x (x ^ 4 + x ^ 3) (x ^ 5) := by
  let d := powerDifference w 1
  let x := (d ^ 2)⁻¹
  change nodalSequence w = normEDS x (x ^ 4 + x ^ 3) (x ^ 5)
  have hxPow (j : ℕ) : x ^ j = d ^ (-((2 * j : ℕ) : ℤ)) := by
    rw [show x = (d ^ 2)⁻¹ from rfl, inv_pow, ← pow_mul, zpow_neg, zpow_natCast]
  have hx : x = d ^ (-2 : ℤ) := by simpa using hxPow 1
  have hd2 : powerDifference w 2 = d ^ 2 := powerDifference_double hw 1
  have hd3 : powerDifference w 3 = d ^ 3 - d := by
    apply mul_right_cancel₀ hd
    calc
      powerDifference w 3 * d = powerDifference w 2 ^ 2 - d ^ 2 := powerDifference_pair hw 2 1
      _ = (d ^ 3 - d) * d := by rw [hd2]; ring
  have hd4 : powerDifference w 4 = d ^ 4 := by
    calc
      powerDifference w 4 = powerDifference w 2 ^ 2 := powerDifference_double hw 2
      _ = d ^ 4 := by rw [hd2]; ring
  have h1 : nodalSequence w 1 = 1 := by
    change d * d ^ (-1 : ℤ) = 1
    rw [zpow_neg_one, mul_inv_cancel₀ hd]
  have h2 : nodalSequence w 2 = x := by
    change powerDifference w 2 * d ^ (-4 : ℤ) = x
    rw [hd2, hx, ← zpow_natCast d 2, ← zpow_add₀ hd]
    norm_num1
    rfl
  have h3 : nodalSequence w 3 = x ^ 4 + x ^ 3 := by
    change powerDifference w 3 * d ^ (-9 : ℤ) = x ^ 4 + x ^ 3
    have hd_mul : d * d ^ (-9 : ℤ) = d ^ (-8 : ℤ) := by
      rw [← zpow_one_add₀ hd]
      norm_num1
      rfl
    rw [hd3, sub_mul, hxPow, hxPow, ← zpow_natCast d 3, ← zpow_add₀ hd, hd_mul,
      CharTwo.sub_eq_add]
    exact add_comm _ _
  have h4 : nodalSequence w 4 = x ^ 5 * x := by
    change powerDifference w 4 * d ^ (-16 : ℤ) = x ^ 5 * x
    rw [hd4, hxPow, hx, ← zpow_natCast d 4, ← zpow_add₀ hd, ← zpow_add₀ hd]
    norm_num1
    rfl
  refine (nodalSequence_isElliptic hw hd).ext
    (IsEllipticSequence.normEDS x (x ^ 4 + x ^ 3) (x ^ 5)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [h1]
    exact one_mem _
  · rw [h2]
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hd))
  · simpa only [normEDS_one] using h1
  · simpa only [normEDS_two] using h2
  · simpa only [normEDS_three] using h3
  · simpa only [normEDS_four] using h4

/-- An odd-order root of unity distinct from one gives a root of the nodal division polynomial. -/
theorem nodal_preΨ_eval_eq_zero (a₂ : k) (w : kˣ) (hw : (w : k) ≠ 1) {n : ℕ}
    (hn : Odd n) (hpow : (w : k) ^ n = 1) :
    ((⟨1, a₂, 0, 0, 0⟩ : WeierstrassCurve k).preΨ (n : ℤ)).eval
      ((((w : k) - (w : k)⁻¹) ^ 2)⁻¹) = 0 := by
  have hw₀ : (w : k) ≠ 0 := Units.ne_zero w
  have hd₁ : powerDifference (w : k) 1 = (w : k) - (w : k)⁻¹ := by
    simp [powerDifference]
  have hd : powerDifference (w : k) 1 ≠ 0 := by
    rw [hd₁, sub_ne_zero]
    intro heq
    apply hw
    apply CharTwo.mul_self_inj.mp
    calc
      (w : k) * (w : k) = (w : k) * (w : k)⁻¹ := congrArg ((w : k) * ·) heq
      _ = 1 * 1 := by rw [mul_inv_cancel₀ hw₀, one_mul]
  let x := (powerDifference (w : k) 1 ^ 2)⁻¹
  let W : WeierstrassCurve k := ⟨1, a₂, 0, 0, 0⟩
  have h2k : (2 : k) = 0 := CharTwo.two_eq_zero
  have h3k : (3 : k) = 1 := by linear_combination h2k
  have h4k : (4 : k) = 0 := by linear_combination 2 * h2k
  have h2 : W.Ψ₂Sq.eval x = x ^ 2 := by
    simp [W, WeierstrassCurve.Ψ₂Sq, b₂, b₄, b₆, h2k, h4k]
  have h3 : W.Ψ₃.eval x = x ^ 4 + x ^ 3 := by
    simp [W, WeierstrassCurve.Ψ₃, b₂, b₄, b₆, b₈, h2k, h3k, h4k]
  have h4 : W.preΨ₄.eval x = x ^ 5 := by
    simp [W, WeierstrassCurve.preΨ₄, b₂, b₄, b₆, b₈, h2k, h4k]
  have heval : (W.preΨ (n : ℤ)).eval x = preNormEDS (x ^ 4) (x ^ 4 + x ^ 3) (x ^ 5) n := by
    rw [preΨ, ← coe_evalRingHom, map_preNormEDS]
    simp only [coe_evalRingHom, eval_pow, h2, h3, h4, ← pow_mul]
  have hneven : ¬Even (n : ℤ) := by simpa only [Int.even_natCast] using Nat.not_even_iff_odd.mpr hn
  have hseq : nodalSequence (w : k) n = normEDS x (x ^ 4 + x ^ 3) (x ^ 5) n :=
    congrFun (nodalSequence_eq_normEDS hw₀ hd) (n : ℤ)
  rw [normEDS, ite_eq_right hneven, mul_one] at hseq
  rw [← hd₁]
  change (W.preΨ (n : ℤ)).eval x = 0
  rw [heval, ← hseq]
  simp only [nodalSequence, powerDifference, zpow_neg, zpow_natCast, hpow, inv_one, sub_self, zero_mul]

end Conjectures.Goldbach.FnsTwistsAtTwoAux
