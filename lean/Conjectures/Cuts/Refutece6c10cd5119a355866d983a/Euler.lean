import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

namespace Erdos672

set_option maxRecDepth 100000 in
private lemma odd_sq_mod_four_672 {z : ℤ} (h : Odd z) : z^2 % 4 = 1 := by
  obtain ⟨m,rfl⟩ := h
  rw [show (2*m+1)^2 = 4 * (m^2+m) + 1 by ring]
  omega

set_option maxRecDepth 100000 in
theorem ap4_prod_ne_sq_d_eq_one (n q : ℕ) (hn : 0 < n) :
    n * (n + 1) * (n + 1 + 1) * (n + 1 + 1 + 1) ≠ q ^ 2 := by
  intro heq
  set x := n ^ 2 + 3 * n + 1 with hx_def
  have hkey : n * (n + 1) * (n + 1 + 1) * (n + 1 + 1 + 1) + 1 = x ^ 2 := by
    rw [hx_def]; ring
  have hxq : q ^ 2 + 1 = x ^ 2 := by rw [← heq]; exact hkey
  have hx5 : 5 ≤ x := by rw [hx_def]; nlinarith
  have hqx : q < x := by
    by_contra h
    have hle : x ≤ q := by omega
    have : x ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hqx' : q + 1 ≤ x := by omega
  have hstep : (q + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hqx' 2
  nlinarith [hxq, hx5, hstep]

set_option maxRecDepth 100000 in
theorem coprime_of_sq_sub_sq_eq_pow4 (x q d : ℕ) (hxq : q ^ 2 + d ^ 4 = x ^ 2)
    (hcop : Nat.Coprime x d) : Nat.Coprime x q := by
  set g := Nat.gcd x q with hg_def
  have hgx : g ∣ x := Nat.gcd_dvd_left x q
  have hgq : g ∣ q := Nat.gcd_dvd_right x q
  have hgx2 : g ∣ x ^ 2 := dvd_pow hgx two_ne_zero
  have hgq2 : g ∣ q ^ 2 := dvd_pow hgq two_ne_zero
  have hgd4 : g ∣ d ^ 4 := by
    have hsub : g ∣ x ^ 2 - q ^ 2 := Nat.dvd_sub hgx2 hgq2
    have heqsub : x ^ 2 - q ^ 2 = d ^ 4 := by omega
    rwa [heqsub] at hsub
  have hcop_gd : Nat.Coprime g d := hcop.coprime_dvd_left hgx
  have hcop_gd4 : Nat.Coprime g (d ^ 4) := hcop_gd.pow_right 4
  have hg1 : g = 1 := by
    have := hcop_gd4
    unfold Nat.Coprime at this
    rwa [Nat.gcd_eq_left hgd4] at this
  show Nat.gcd x q = 1
  rw [← hg_def, hg1]

set_option maxRecDepth 100000 in
theorem gcd_sub_add_dvd_two_of_coprime (x q : ℤ) (hcop : Int.gcd x q = 1) :
    Int.gcd (x - q) (x + q) ∣ 2 := by
  have hga : (↑(Int.gcd (x - q) (x + q)) : ℤ) ∣ (x - q) := Int.gcd_dvd_left (x - q) (x + q)
  have hgb : (↑(Int.gcd (x - q) (x + q)) : ℤ) ∣ (x + q) := Int.gcd_dvd_right (x - q) (x + q)
  have hg2x : (↑(Int.gcd (x - q) (x + q)) : ℤ) ∣ 2 * x := by
    have hsum : (x - q) + (x + q) = 2 * x := by ring
    rw [← hsum]; exact dvd_add hga hgb
  have hg2q : (↑(Int.gcd (x - q) (x + q)) : ℤ) ∣ 2 * q := by
    have hdiff : (x + q) - (x - q) = 2 * q := by ring
    rw [← hdiff]; exact dvd_sub hgb hga
  have hbez : (1 : ℤ) = x * Int.gcdA x q + q * Int.gcdB x q := by
    have := Int.gcd_eq_gcd_ab x q
    rwa [hcop, Nat.cast_one] at this
  have h2 : (2 : ℤ) = (2 * x) * Int.gcdA x q + (2 * q) * Int.gcdB x q := by
    linear_combination 2 * hbez
  have hgdvd2 : (↑(Int.gcd (x - q) (x + q)) : ℤ) ∣ (2 : ℤ) := by
    rw [h2]
    exact dvd_add (hg2x.mul_right _) (hg2q.mul_right _)
  exact_mod_cast hgdvd2

set_option maxRecDepth 100000 in
private theorem pow_four_natAbs (y : ℤ) : y ^ 4 = ((y.natAbs : ℤ)) ^ 4 := by
  have h1 : (|y| : ℤ) ^ 2 = y ^ 2 := sq_abs y
  have h2 : (y.natAbs : ℤ) = |y| := (Int.abs_eq_natAbs y).symm
  calc y ^ 4 = (y ^ 2) ^ 2 := by ring
    _ = ((|y| : ℤ) ^ 2) ^ 2 := by rw [h1]
    _ = (|y| : ℤ) ^ 4 := by ring
    _ = ((y.natAbs : ℤ)) ^ 4 := by rw [h2]

set_option maxRecDepth 100000 in
private theorem abs_pow_four (y : ℤ) : (|y| : ℤ) ^ 4 = y ^ 4 := by
  rw [pow_four_natAbs y, Int.abs_eq_natAbs]

set_option maxRecDepth 100000 in
theorem sg7b_odd_branch (d : ℕ) (a b : ℤ) (hab : a * b = (d : ℤ) ^ 4)
    (hgcd1 : Int.gcd a b = 1) (ha_pos : 0 < a) (hb_pos : 0 < b) :
    ∃ e f : ℕ, a = (e : ℤ) ^ 4 ∧ b = (f : ℤ) ^ 4 ∧ e * f = d := by
  have hunit_ab : IsUnit (GCDMonoid.gcd a b) := by
    rw [← Int.coe_gcd, hgcd1, Nat.cast_one]; exact isUnit_one
  obtain ⟨d1, hd1⟩ := exists_associated_pow_of_mul_eq_pow hunit_ab hab
  have hunit_ba : IsUnit (GCDMonoid.gcd b a) := (gcd_comm' a b).isUnit_iff.mp hunit_ab
  have hab' : b * a = (d : ℤ) ^ 4 := by rw [mul_comm]; exact hab
  obtain ⟨d2, hd2⟩ := exists_associated_pow_of_mul_eq_pow hunit_ba hab'
  obtain ⟨u1, hu1⟩ := hd1
  obtain ⟨u2, hu2⟩ := hd2
  have hd1_nonneg : (0 : ℤ) ≤ d1 ^ 4 := by positivity
  have hd2_nonneg : (0 : ℤ) ≤ d2 ^ 4 := by positivity
  have hu1_one : u1 = 1 := by
    rcases Int.units_eq_one_or u1 with h | h
    · exact h
    · exfalso; rw [h] at hu1; simp only [Units.val_neg, Units.val_one, mul_neg, mul_one] at hu1
      omega
  have hu2_one : u2 = 1 := by
    rcases Int.units_eq_one_or u2 with h | h
    · exact h
    · exfalso; rw [h] at hu2; simp only [Units.val_neg, Units.val_one, mul_neg, mul_one] at hu2
      omega
  rw [hu1_one, Units.val_one, mul_one] at hu1
  rw [hu2_one, Units.val_one, mul_one] at hu2
  refine ⟨d1.natAbs, d2.natAbs, ?_, ?_, ?_⟩
  · rw [← hu1]; exact pow_four_natAbs d1
  · rw [← hu2]; exact pow_four_natAbs d2
  · have hz : ((d1.natAbs * d2.natAbs : ℕ) : ℤ) ^ 4 = (d : ℤ) ^ 4 := by
      push_cast
      rw [mul_pow, abs_pow_four d1, abs_pow_four d2, hu1, hu2, hab]
    have hz' : (d1.natAbs * d2.natAbs) ^ 4 = d ^ 4 := by exact_mod_cast hz
    exact Nat.pow_left_injective (by norm_num) hz'

set_option maxRecDepth 100000 in
theorem sg7c_bridge (n d e f : ℕ) (hef : e * f = d)
    (hsum : (e : ℤ) ^ 4 + (f : ℤ) ^ 4 = 2 * ((n : ℤ) ^ 2 + 3 * n * d + d ^ 2)) :
    ((f : ℤ) ^ 2 - (e : ℤ) ^ 2) ^ 2 = 2 * (n : ℤ) * ((n : ℤ) + 3 * d) := by
  have hefz : (e : ℤ) * (f : ℤ) = (d : ℤ) := by exact_mod_cast hef
  linear_combination hsum - 2 * ((d : ℤ) + (e : ℤ) * (f : ℤ)) * hefz

set_option maxRecDepth 100000 in
private theorem sq_mod_four (m : ℕ) : m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1 := by
  have h : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  have hpm : m ^ 2 % 4 = (m % 4) ^ 2 % 4 := by rw [Nat.pow_mod]
  rw [hpm]
  interval_cases (m % 4) <;> decide

set_option maxRecDepth 100000 in
private theorem odd_sq_mod_eight (m : ℕ) (hm : Odd m) : m ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := hm
  subst hk
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
  have heq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [hj] at heq
  omega

set_option maxRecDepth 100000 in
private theorem eq_zero_of_sq_eq_two_mul_sq_nat :
    ∀ b : ℕ, ∀ a : ℕ, a ^ 2 = 2 * b ^ 2 → b = 0 := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hab
    rcases Nat.eq_zero_or_pos b with hb | hb
    · exact hb
    · exfalso
      rcases Nat.even_or_odd a with hae | hao
      · obtain ⟨k, hk⟩ := hae
        have hb2 : b ^ 2 = 2 * k ^ 2 := by subst hk; nlinarith
        have hkb : k < b := by nlinarith [hb2, sq_nonneg k, hb]
        have hk0 := ih k hkb b hb2
        subst hk0; simp at hb2; omega
      · obtain ⟨k, hk⟩ := hao
        subst hk
        have hexp : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
        rw [hexp] at hab; omega

set_option maxRecDepth 100000 in
private theorem eq_zero_of_sq_eq_two_mul_sq (a b : ℤ) (h : a ^ 2 = 2 * b ^ 2) : b = 0 := by
  have hnat : a.natAbs ^ 2 = 2 * b.natAbs ^ 2 := by
    have h1 : (a.natAbs : ℤ) ^ 2 = 2 * (b.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]; exact h
    exact_mod_cast h1
  have := eq_zero_of_sq_eq_two_mul_sq_nat b.natAbs a.natAbs hnat
  simpa using this

set_option maxRecDepth 100000 in
private theorem fsap_three_dvd_of_sq_add_sq (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have hz : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h
  push_cast at hz
  obtain ⟨ha, hb⟩ := key _ _ hz
  constructor
  · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha
  · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb

set_option maxRecDepth 100000 in
private theorem fsap_descent_core (x y a b : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : IsCoprime x y) (hab : IsCoprime a b) (hy2 : 2 ∣ y)
    (h1 : x ^ 2 - y ^ 2 = a ^ 2 - b ^ 2) (h2 : x * y = 2 * (a * b)) :
    ∃ X Y : ℤ, X ≠ 0 ∧ Y ≠ 0 ∧ IsCoprime X Y ∧ (∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) ∧
      (∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2) ∧ X.natAbs * Y.natAbs * 2 ≤ x.natAbs * y.natAbs := by
  obtain ⟨y', rfl⟩ := hy2
  have hy' : y' ≠ 0 := by rintro rfl; simp at hy
  have h2' : x * y' = a * b := by
    have : 2 * (x * y') = 2 * (a * b) := by linear_combination h2
    exact mul_left_cancel₀ two_ne_zero this
  have hxab : x ∣ a * b := Dvd.intro y' h2'
  obtain ⟨x₁, x₂, hx₁a, hx₂b, hx12⟩ := exists_dvd_and_dvd_of_dvd_mul hxab
  obtain ⟨y₁, hy₁⟩ := hx₁a
  obtain ⟨y₂, hy₂⟩ := hx₂b
  have hx₁ : x₁ ≠ 0 := by rintro rfl; simp at hx12; exact hx hx12
  have hx₂ : x₂ ≠ 0 := by rintro rfl; simp at hx12; exact hx hx12
  have hy12 : y' = y₁ * y₂ := by
    have : x₁ * x₂ * y' = x₁ * x₂ * (y₁ * y₂) := by
      rw [← hx12, h2', hy₁, hy₂, hx12]; ring
    exact mul_left_cancel₀ (mul_ne_zero hx₁ hx₂) this
  have hy₁ne : y₁ ≠ 0 := by rintro rfl; simp at hy12; exact hy' hy12
  have hy₂ne : y₂ ≠ 0 := by rintro rfl; simp at hy12; exact hy' hy12
  subst hx12 hy₁ hy₂ hy12
  have hkey : x₂ ^ 2 * (x₁ ^ 2 + y₂ ^ 2) = y₁ ^ 2 * (x₁ ^ 2 + 4 * y₂ ^ 2) := by
    linear_combination h1
  have hc21 : IsCoprime x₂ y₁ :=
    hxy.mono ⟨x₁, by ring⟩ ⟨2 * y₂, by ring⟩
  have hc12 : IsCoprime x₁ y₂ :=
    hab.mono ⟨y₁, by ring⟩ ⟨x₂, by ring⟩
  have hdvd : y₁ ^ 2 ∣ x₁ ^ 2 + y₂ ^ 2 :=
    (hc21.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left (Dvd.intro _ hkey.symm)
  obtain ⟨k, hk⟩ := hdvd
  have hk' : x₁ ^ 2 + 4 * y₂ ^ 2 = x₂ ^ 2 * k := by
    have : y₁ ^ 2 * (x₁ ^ 2 + 4 * y₂ ^ 2) = y₁ ^ 2 * (x₂ ^ 2 * k) := by
      rw [← hkey, hk]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hy₁ne) this
  have hkpos : 0 < k := by
    have h1pos : 0 < x₁ ^ 2 + y₂ ^ 2 := by positivity
    by_contra hneg
    have : y₁ ^ 2 * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp hneg)
    linarith
  have hk3 : k ∣ 3 := by
    obtain ⟨u, v, huv⟩ := hc12.pow (m := 2) (n := 2)
    exact ⟨u * (4 * y₁ ^ 2 - x₂ ^ 2) + v * (x₂ ^ 2 - y₁ ^ 2), by
      linear_combination (-3) * huv + (4 * u - v) * hk + (v - u) * hk'⟩
  have hkle : k ≤ 3 := Int.le_of_dvd (by norm_num) hk3
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · refine ⟨x₁, y₂, hx₁, hy₂ne, hc12, ⟨y₁, by rw [hk]; ring⟩, ⟨x₂, by rw [hk']; ring⟩, ?_⟩
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
    have h2n : (2 : ℤ).natAbs = 2 := rfl
    rw [h2n]
    have hx₂p : 0 < x₂.natAbs := Int.natAbs_pos.mpr hx₂
    have hy₁p : 0 < y₁.natAbs := Int.natAbs_pos.mpr hy₁ne
    have e : x₁.natAbs * x₂.natAbs * (2 * (y₁.natAbs * y₂.natAbs)) =
        x₁.natAbs * y₂.natAbs * 2 * (x₂.natAbs * y₁.natAbs) := by ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hx₂p hy₁p)
  · exact absurd hk3 (by norm_num)
  · exfalso
    have h3 : (3 : ℤ) ∣ x₁ ^ 2 + y₂ ^ 2 := ⟨y₁ ^ 2, by rw [hk]; ring⟩
    obtain ⟨h3a, h3b⟩ := fsap_three_dvd_of_sq_add_sq x₁ y₂ h3
    have hu := hc12.isUnit_of_dvd' h3a h3b
    rw [Int.isUnit_iff] at hu
    omega

set_option maxRecDepth 100000 in
private theorem fsap_concordant_descent_odd (X Y : ℤ) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : IsCoprime X Y) (hXodd : X % 2 = 1)
    (hZ : ∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) (hW : ∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2) :
    ∃ X' Y' : ℤ, X' ≠ 0 ∧ Y' ≠ 0 ∧ IsCoprime X' Y' ∧ (∃ Z, X' ^ 2 + Y' ^ 2 = Z ^ 2) ∧
      (∃ W, X' ^ 2 + 4 * Y' ^ 2 = W ^ 2) ∧ X'.natAbs * Y'.natAbs < X.natAbs * Y.natAbs := by
  obtain ⟨Z, hZ⟩ := hZ
  obtain ⟨W, hW⟩ := hW
  have hX2 : 0 < X ^ 2 := by positivity
  have hZpos : 0 < |Z| := by
    rw [abs_pos]; rintro rfl; nlinarith [sq_nonneg Y]
  have hPT1 : PythagoreanTriple X Y |Z| := by
    show X * X + Y * Y = |Z| * |Z|
    have : |Z| * |Z| = Z ^ 2 := by rw [← sq, sq_abs]
    rw [this, ← hZ]; ring
  obtain ⟨m, n, hXmn, hYmn, hZmn, hmn, hpar, hm0⟩ :=
    PythagoreanTriple.coprime_classification' hPT1 (Int.isCoprime_iff_gcd_eq_one.mp hXY) hXodd hZpos
  have hm : m ≠ 0 := by rintro rfl; simp at hYmn; exact hY hYmn
  have hn : n ≠ 0 := by rintro rfl; simp at hYmn; exact hY hYmn
  have hcmn : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have hWpos : 0 < |W| := by
    rw [abs_pos]; rintro rfl; nlinarith [sq_nonneg Y]
  have hPT2 : PythagoreanTriple (m ^ 2 - n ^ 2) (4 * m * n) |W| := by
    show (m ^ 2 - n ^ 2) * (m ^ 2 - n ^ 2) + (4 * m * n) * (4 * m * n) = |W| * |W|
    have : |W| * |W| = W ^ 2 := by rw [← sq, sq_abs]
    rw [this, ← hW, hXmn, hYmn]; ring
  have hX2' : IsCoprime X 2 := by
    obtain ⟨k, hk⟩ := Int.odd_iff.mpr hXodd
    exact ⟨1, -k, by rw [hk]; ring⟩
  have hcop2 : Int.gcd (m ^ 2 - n ^ 2) (4 * m * n) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    have hc4 : IsCoprime (m ^ 2 - n ^ 2) 4 := by
      rw [← hXmn]
      have := hX2'.pow_right (n := 2)
      norm_num at this
      exact this
    have hc1 : IsCoprime (m ^ 2 - n ^ 2) m := by
      have e : m ^ 2 - n ^ 2 = -n ^ 2 + m * m := by ring
      rw [e]; exact (hcmn.symm.pow_left (m := 2)).neg_left.add_mul_left_left m
    have hc2 : IsCoprime (m ^ 2 - n ^ 2) n := by
      have e : m ^ 2 - n ^ 2 = m ^ 2 + n * (-n) := by ring
      rw [e]; exact (hcmn.pow_left (m := 2)).add_mul_left_left (-n)
    exact (hc4.mul_right hc1).mul_right hc2
  have hpar2 : (m ^ 2 - n ^ 2) % 2 = 1 := by rw [← hXmn]; exact hXodd
  obtain ⟨a, b, hab1, hab2, hWab, hgab, hpar', ha0⟩ :=
    PythagoreanTriple.coprime_classification' hPT2 hcop2 hpar2 hWpos
  have hab : a * b = 2 * (m * n) := by linarith
  have hcab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hgab
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  have hab0 : a * b ≠ 0 := by rw [hab]; exact mul_ne_zero two_ne_zero hmn0
  have ha : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb : b ≠ 0 := right_ne_zero_of_mul hab0
  have hcore : ∃ X' Y' : ℤ, X' ≠ 0 ∧ Y' ≠ 0 ∧ IsCoprime X' Y' ∧ (∃ Z, X' ^ 2 + Y' ^ 2 = Z ^ 2) ∧
      (∃ W, X' ^ 2 + 4 * Y' ^ 2 = W ^ 2) ∧ X'.natAbs * Y'.natAbs * 2 ≤ a.natAbs * b.natAbs := by
    rcases hpar' with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · obtain ⟨X', Y', h1, h2, h3, h4, h5, h6⟩ := fsap_descent_core b a n m hb ha hcab.symm
        hcmn.symm (Int.dvd_of_emod_eq_zero ha2) (by linear_combination hab1)
        (by linear_combination hab)
      exact ⟨X', Y', h1, h2, h3, h4, h5, by rw [mul_comm a.natAbs]; exact h6⟩
    · exact fsap_descent_core a b m n ha hb hcab hcmn (Int.dvd_of_emod_eq_zero hb2) hab1.symm hab
  obtain ⟨X', Y', h1, h2, h3, h4, h5, h6⟩ := hcore
  refine ⟨X', Y', h1, h2, h3, h4, h5, ?_⟩
  have habn : a.natAbs * b.natAbs = 2 * (m.natAbs * n.natAbs) := by
    have := congrArg Int.natAbs hab
    simpa [Int.natAbs_mul] using this
  have hYn : Y.natAbs = 2 * (m.natAbs * n.natAbs) := by
    rw [hYmn, Int.natAbs_mul, Int.natAbs_mul, mul_assoc]; rfl
  have hXpos : 0 < X.natAbs := Int.natAbs_pos.mpr hX
  have hmnpos : 0 < m.natAbs * n.natAbs :=
    Nat.mul_pos (Int.natAbs_pos.mpr hm) (Int.natAbs_pos.mpr hn)
  rw [hYn]
  have : 2 * (m.natAbs * n.natAbs) ≤ X.natAbs * (2 * (m.natAbs * n.natAbs)) :=
    Nat.le_mul_of_pos_left _ hXpos
  omega

set_option maxRecDepth 100000 in
private theorem fsap_concordant_descent (X Y : ℤ) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : IsCoprime X Y)
    (hZ : ∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) (hW : ∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2) :
    ∃ X' Y' : ℤ, X' ≠ 0 ∧ Y' ≠ 0 ∧ IsCoprime X' Y' ∧ (∃ Z, X' ^ 2 + Y' ^ 2 = Z ^ 2) ∧
      (∃ W, X' ^ 2 + 4 * Y' ^ 2 = W ^ 2) ∧ X'.natAbs * Y'.natAbs < X.natAbs * Y.natAbs := by
  rcases Int.even_or_odd X with hXe | hXo
  · obtain ⟨X₀, hX₀⟩ := hXe
    obtain ⟨Z, hZ⟩ := hZ
    obtain ⟨W, hW⟩ := hW
    have hX₀ne : X₀ ≠ 0 := by rintro rfl; simp at hX₀; exact hX hX₀
    have h2X : (2 : ℤ) ∣ X := ⟨X₀, by rw [hX₀]; ring⟩
    have hYo : Y % 2 = 1 := by
      rcases Int.even_or_odd Y with hYe | hYo
      · exfalso
        have hu := hXY.isUnit_of_dvd' h2X hYe.two_dvd
        rw [Int.isUnit_iff] at hu
        omega
      · exact Int.odd_iff.mp hYo
    have hWe : Even W := by
      have : Even (W ^ 2) := ⟨2 * X₀ ^ 2 + 2 * Y ^ 2, by rw [← hW, hX₀]; ring⟩
      exact (Int.even_pow' two_ne_zero).mp this
    obtain ⟨W₀, hW₀⟩ := hWe
    have hcop : IsCoprime Y X₀ := hXY.symm.of_isCoprime_of_dvd_right ⟨2, by rw [hX₀]; ring⟩
    have hZ' : ∃ Z, Y ^ 2 + X₀ ^ 2 = Z ^ 2 := by
      refine ⟨W₀, ?_⟩
      have h4 : 4 * (Y ^ 2 + X₀ ^ 2) = 4 * W₀ ^ 2 := by
        rw [hX₀, hW₀] at hW; linear_combination hW
      exact mul_left_cancel₀ (by norm_num) h4
    have hW' : ∃ W, Y ^ 2 + 4 * X₀ ^ 2 = W ^ 2 := ⟨Z, by rw [hX₀] at hZ; linear_combination hZ⟩
    obtain ⟨X', Y', h1, h2, h3, h4, h5, h6⟩ :=
      fsap_concordant_descent_odd Y X₀ hY hX₀ne hcop hYo hZ' hW'
    refine ⟨X', Y', h1, h2, h3, h4, h5, ?_⟩
    have hXn : X.natAbs = 2 * X₀.natAbs := by rw [hX₀]; omega
    rw [hXn]
    have e : 2 * X₀.natAbs * Y.natAbs = 2 * (Y.natAbs * X₀.natAbs) := by ring
    rw [e]; omega
  · exact fsap_concordant_descent_odd X Y hX hY hXY (Int.odd_iff.mp hXo) hZ hW

set_option maxRecDepth 100000 in
private theorem fsap_no_concordant_pair : ∀ N : ℕ, ∀ X Y : ℤ, X.natAbs * Y.natAbs = N →
    X ≠ 0 → Y ≠ 0 → IsCoprime X Y → (∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) →
    (∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2) → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro X Y hN hX hY hXY hZ hW
    obtain ⟨X', Y', hX', hY', hXY', hZ', hW', hlt⟩ := fsap_concordant_descent X Y hX hY hXY hZ hW
    exact ih _ (hN ▸ hlt) X' Y' rfl hX' hY' hXY' hZ' hW'

set_option maxRecDepth 100000 in
private theorem fsap_four_ap_all_odd (r s t u : ℤ) (h1 : r ^ 2 + t ^ 2 = 2 * s ^ 2)
    (h2 : s ^ 2 + u ^ 2 = 2 * t ^ 2) (hprim : Int.gcd (Int.gcd r s) (Int.gcd t u) = 1) :
    Odd r ∧ Odd s ∧ Odd t ∧ Odd u := by
  have hro : Odd r := by
    by_contra hre
    rw [Int.not_odd_iff_even] at hre
    obtain ⟨k, hk⟩ := hre
    have hr4 : r ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
    have ht2 : t ^ 2 % 2 = 0 := by omega
    have hte : Even t := (Int.even_pow' two_ne_zero).mp (Int.even_iff.mpr ht2)
    obtain ⟨l, hl⟩ := hte
    have ht4 : t ^ 2 = 4 * l ^ 2 := by rw [hl]; ring
    have hs2 : s ^ 2 % 2 = 0 := by omega
    have hse : Even s := (Int.even_pow' two_ne_zero).mp (Int.even_iff.mpr hs2)
    obtain ⟨j, hj⟩ := hse
    have hs4 : s ^ 2 = 4 * j ^ 2 := by rw [hj]; ring
    have hu2 : u ^ 2 % 2 = 0 := by omega
    have hue : Even u := (Int.even_pow' two_ne_zero).mp (Int.even_iff.mpr hu2)
    have h2r : (2 : ℤ) ∣ r := ⟨k, by rw [hk]; ring⟩
    have h2t : (2 : ℤ) ∣ t := ⟨l, by rw [hl]; ring⟩
    have h2s : (2 : ℤ) ∣ s := ⟨j, by rw [hj]; ring⟩
    have h2u : (2 : ℤ) ∣ u := hue.two_dvd
    have hg1 : (2 : ℕ) ∣ Int.gcd r s := Int.dvd_gcd (by exact_mod_cast h2r) (by exact_mod_cast h2s)
    have hg2 : (2 : ℕ) ∣ Int.gcd t u := Int.dvd_gcd (by exact_mod_cast h2t) (by exact_mod_cast h2u)
    have hg : (2 : ℕ) ∣ Int.gcd (Int.gcd r s : ℤ) (Int.gcd t u : ℤ) :=
      Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hg1) (Int.natCast_dvd_natCast.mpr hg2)
    rw [hprim] at hg
    omega
  have hr2 : r ^ 2 % 2 = 1 := Int.odd_iff.mp hro.pow
  have hto : Odd t := by
    have : t ^ 2 % 2 = 1 := by omega
    exact (Int.odd_pow' two_ne_zero).mp (Int.odd_iff.mpr this)
  have hr4 : r ^ 2 % 4 = 1 := odd_sq_mod_four_672 hro
  have ht4 : t ^ 2 % 4 = 1 := odd_sq_mod_four_672 hto
  have hso : Odd s := by
    have : s ^ 2 % 2 = 1 := by omega
    exact (Int.odd_pow' two_ne_zero).mp (Int.odd_iff.mpr this)
  have hs2 : s ^ 2 % 2 = 1 := Int.odd_iff.mp hso.pow
  have huo : Odd u := by
    have : u ^ 2 % 2 = 1 := by omega
    exact (Int.odd_pow' two_ne_zero).mp (Int.odd_iff.mpr this)
  exact ⟨hro, hso, hto, huo⟩

set_option maxRecDepth 100000 in
private theorem fsap_four_ap_coprime (r s t u : ℤ) (hro : Odd r) (h1 : r ^ 2 + t ^ 2 = 2 * s ^ 2)
    (h2 : s ^ 2 + u ^ 2 = 2 * t ^ 2) (hprim : Int.gcd (Int.gcd r s) (Int.gcd t u) = 1) :
    IsCoprime r t := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  set d := Int.gcd r t with hd
  have hdr : (d : ℤ) ∣ r := Int.gcd_dvd_left r t
  have hdt : (d : ℤ) ∣ t := Int.gcd_dvd_right r t
  have hdo : Odd (d : ℤ) := by
    by_contra hde
    rw [Int.not_odd_iff_even] at hde
    have : Even r := even_iff_two_dvd.mpr (hde.two_dvd.trans hdr)
    exact (Int.not_even_iff_odd.mpr hro) this
  have hd2 : IsCoprime ((d : ℤ) ^ 2) 2 := by
    obtain ⟨k, hk⟩ := hdo
    have hd1 : IsCoprime (d : ℤ) 2 := ⟨1, -k, by rw [hk]; ring⟩
    exact hd1.pow_left
  have hd_s : (d : ℤ) ∣ s := by
    have h2s : (d : ℤ) ^ 2 ∣ 2 * s ^ 2 := by
      rw [← h1]; exact dvd_add (pow_dvd_pow_of_dvd hdr 2) (pow_dvd_pow_of_dvd hdt 2)
    have : (d : ℤ) ^ 2 ∣ s ^ 2 := hd2.dvd_of_dvd_mul_left h2s
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp this
  have hd_u : (d : ℤ) ∣ u := by
    have hu2 : u ^ 2 = 2 * t ^ 2 - s ^ 2 := by linarith
    have : (d : ℤ) ^ 2 ∣ u ^ 2 := by
      rw [hu2]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdt 2) 2) (pow_dvd_pow_of_dvd hd_s 2)
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp this
  have hg1 : d ∣ Int.gcd r s := Int.dvd_gcd hdr hd_s
  have hg2 : d ∣ Int.gcd t u := Int.dvd_gcd hdt hd_u
  have hg : d ∣ Int.gcd (Int.gcd r s : ℤ) (Int.gcd t u : ℤ) :=
    Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hg1) (Int.natCast_dvd_natCast.mpr hg2)
  rw [hprim] at hg
  exact Nat.dvd_one.mp hg

set_option maxRecDepth 100000 in
private theorem fsap_four_way_factor (P Q P' Q' : ℤ) (hP : P ≠ 0)
    (hPQ : IsCoprime P Q) (hP'Q' : IsCoprime P' Q') (h : P * Q = P' * Q') :
    ∃ g h p q : ℤ, P = g * p ∧ Q = h * q ∧ P' = g * q ∧ Q' = h * p ∧
      IsCoprime g h ∧ IsCoprime p q ∧ IsCoprime g p ∧ IsCoprime g q ∧
      IsCoprime h p ∧ IsCoprime h q := by
  have hdvd : P ∣ P' * Q' := Dvd.intro Q h
  obtain ⟨g, p, hgP', hpQ', hPgp⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  obtain ⟨q, hq⟩ := hgP'
  obtain ⟨h', hh'⟩ := hpQ'
  have hg : g ≠ 0 := by rintro rfl; simp at hPgp; exact hP hPgp
  have hp : p ≠ 0 := by rintro rfl; simp at hPgp; exact hP hPgp
  have hQ' : Q = h' * q := by
    have : g * p * Q = g * p * (h' * q) := by rw [← hPgp, h, hq, hh', hPgp]; ring
    exact mul_left_cancel₀ (mul_ne_zero hg hp) this
  subst hPgp hq hh' hQ'
  refine ⟨g, h', p, q, rfl, rfl, rfl, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hPQ.of_mul_left_left.of_mul_right_left
  · exact hPQ.of_mul_left_right.of_mul_right_right
  · exact hP'Q'.of_mul_left_left.of_mul_right_left
  · exact hPQ.of_mul_left_left.of_mul_right_right
  · exact hPQ.of_mul_left_right.of_mul_right_left.symm
  · exact hP'Q'.of_mul_left_right.of_mul_right_right.symm

set_option maxRecDepth 100000 in
private theorem fsap_concordant_of_params (X Y p q g h : ℤ) (hXsq : X ^ 2 = (g * h) ^ 2)
    (hYsq : Y ^ 2 = (p * q) ^ 2) (hA : (q ^ 2 - p ^ 2) ^ 2 = X ^ 2)
    (hB : (g ^ 2 - h ^ 2) ^ 2 = 4 * Y ^ 2) (heven : Even (g ^ 2 - h ^ 2)) :
    (∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) ∧ ∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2 := by
  obtain ⟨c, hc⟩ := heven
  have hZ : g ^ 2 + h ^ 2 = 2 * (c + h ^ 2) := by linarith
  refine ⟨⟨c + h ^ 2, ?_⟩, ⟨q ^ 2 + p ^ 2, ?_⟩⟩
  · have h4 : 4 * (X ^ 2 + Y ^ 2) = 4 * (c + h ^ 2) ^ 2 := by
      linear_combination 4 * hXsq - hB + (g ^ 2 + h ^ 2 + 2 * (c + h ^ 2)) * hZ
    exact mul_left_cancel₀ (by norm_num) h4
  · linear_combination -hA + 4 * hYsq

set_option maxRecDepth 100000 in
private theorem fsap_concordant_of_four_params (g h p q : ℤ) (hg : g ≠ 0) (hh : h ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hgh : IsCoprime g h) (hpq : IsCoprime p q) (hgp : IsCoprime g p) (hgq : IsCoprime g q)
    (hhp : IsCoprime h p) (hhq : IsCoprime h q)
    (key : 2 * (g * h * p * q) = (g ^ 2 - h ^ 2) * (q ^ 2 - p ^ 2)) :
    ∃ X Y : ℤ, X ≠ 0 ∧ Y ≠ 0 ∧ IsCoprime X Y ∧ (∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) ∧
      ∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2 := by
  have hc1 : IsCoprime (g * h) (g ^ 2 - h ^ 2) := by
    have e : g ^ 2 - h ^ 2 = -h ^ 2 + g * g := by ring
    have e' : g ^ 2 - h ^ 2 = g ^ 2 + h * (-h) := by ring
    apply IsCoprime.mul_left
    · rw [e]; exact (hgh.pow_right (n := 2)).neg_right.add_mul_left_right g
    · rw [e']; exact (hgh.symm.pow_right (n := 2)).add_mul_left_right (-h)
  have hc2 : IsCoprime (p * q) (q ^ 2 - p ^ 2) := by
    have e : q ^ 2 - p ^ 2 = q ^ 2 + p * (-p) := by ring
    have e' : q ^ 2 - p ^ 2 = -p ^ 2 + q * q := by ring
    apply IsCoprime.mul_left
    · rw [e]; exact (hpq.pow_right (n := 2)).add_mul_left_right (-p)
    · rw [e']; exact (hpq.symm.pow_right (n := 2)).neg_right.add_mul_left_right q
  have hd1 : g * h ∣ q ^ 2 - p ^ 2 :=
    hc1.dvd_of_dvd_mul_left (Dvd.intro (2 * (p * q)) (by linear_combination key))
  have hd2 : p * q ∣ g ^ 2 - h ^ 2 :=
    hc2.dvd_of_dvd_mul_left (Dvd.intro (2 * (g * h)) (by linear_combination key))
  obtain ⟨A, hA⟩ := hd1
  obtain ⟨B, hB⟩ := hd2
  have hne : g * h * p * q ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hg hh) hp) hq
  have hAB : A * B = 2 := by
    have : g * h * p * q * (A * B) = g * h * p * q * 2 := by
      rw [hA, hB] at key; linear_combination -key
    exact mul_left_cancel₀ hne this
  have hABn : A.natAbs * B.natAbs = 2 := by
    have := congrArg Int.natAbs hAB
    rwa [Int.natAbs_mul] at this
  have hAn : A.natAbs = 1 ∨ A.natAbs = 2 := by
    have hdv : A.natAbs ∣ 2 := Dvd.intro _ hABn
    have h2 := Nat.le_of_dvd (by norm_num) hdv
    have h0 : A.natAbs ≠ 0 := by intro h0; rw [h0] at hABn; simp at hABn
    omega
  have hA2 : A ^ 2 = (A.natAbs : ℤ) ^ 2 := (Int.natAbs_sq A).symm
  have hB2 : B ^ 2 = (B.natAbs : ℤ) ^ 2 := (Int.natAbs_sq B).symm
  have hXY : IsCoprime (g * h) (p * q) := (hgp.mul_right hgq).mul_left (hhp.mul_right hhq)
  rcases hAn with hA1 | hA1
  · have hB1 : B.natAbs = 2 := by rw [hA1] at hABn; omega
    have hA2' : A ^ 2 = 1 := by rw [hA2, hA1]; norm_num
    have hB2' : B ^ 2 = 4 := by rw [hB2, hB1]; norm_num
    have hBeven : Even (g ^ 2 - h ^ 2) := by
      have : B = 2 ∨ B = -2 := by omega
      rcases this with rfl | rfl
      · exact ⟨p * q, by rw [hB]; ring⟩
      · exact ⟨-(p * q), by rw [hB]; ring⟩
    refine ⟨g * h, p * q, mul_ne_zero hg hh, mul_ne_zero hp hq, hXY, ?_⟩
    exact fsap_concordant_of_params (g * h) (p * q) p q g h rfl rfl
      (by rw [hA]; linear_combination (g * h) ^ 2 * hA2')
      (by rw [hB]; linear_combination (p * q) ^ 2 * hB2') hBeven
  · have hB1 : B.natAbs = 1 := by rw [hA1] at hABn; omega
    have hA2' : A ^ 2 = 4 := by rw [hA2, hA1]; norm_num
    have hB2' : B ^ 2 = 1 := by rw [hB2, hB1]; norm_num
    have hAeven : Even (q ^ 2 - p ^ 2) := by
      have : A = 2 ∨ A = -2 := by omega
      rcases this with rfl | rfl
      · exact ⟨g * h, by rw [hA]; ring⟩
      · exact ⟨-(g * h), by rw [hA]; ring⟩
    refine ⟨p * q, g * h, mul_ne_zero hp hq, mul_ne_zero hg hh, hXY.symm, ?_⟩
    exact fsap_concordant_of_params (p * q) (g * h) h g q p (by ring) (by ring)
      (by rw [hB]; linear_combination (p * q) ^ 2 * hB2')
      (by rw [hA]; linear_combination (g * h) ^ 2 * hA2') hAeven

set_option maxRecDepth 100000 in
private theorem four_squares_ap_descent_step_primitive (r s t u : ℤ)
    (hr : 0 < r) (hrs : r < s) (hst : s < t) (htu : t < u)
    (h1 : r ^ 2 + t ^ 2 = 2 * s ^ 2) (h2 : s ^ 2 + u ^ 2 = 2 * t ^ 2)
    (hprim : Int.gcd (Int.gcd r s) (Int.gcd t u) = 1) :
    ∃ r' s' t' u' : ℤ, 0 < r' ∧ r' < s' ∧ s' < t' ∧ t' < u' ∧
      r' ^ 2 + t' ^ 2 = 2 * s' ^ 2 ∧ s' ^ 2 + u' ^ 2 = 2 * t' ^ 2 ∧
      u'.natAbs < u.natAbs := by
  exfalso
  obtain ⟨hro, hso, hto, huo⟩ := fsap_four_ap_all_odd r s t u h1 h2 hprim
  have hcrt : IsCoprime r t := fsap_four_ap_coprime r s t u hro h1 h2 hprim
  have hcsu : IsCoprime s u := by
    have hprim' : Int.gcd (Int.gcd u t) (Int.gcd s r) = 1 := by
      rw [Int.gcd_comm u t, Int.gcd_comm s r, Int.gcd_comm]; exact hprim
    exact (fsap_four_ap_coprime u t s r huo (by linear_combination h2) (by linear_combination h1)
      hprim').symm
  obtain ⟨P, hP⟩ : Even (t + r) := hto.add_odd hro
  obtain ⟨Q, hQ⟩ : Even (t - r) := hto.sub_odd hro
  obtain ⟨P', hP'⟩ : Even (u + s) := huo.add_odd hso
  obtain ⟨Q', hQ'⟩ : Even (u - s) := huo.sub_odd hso
  have ht : t = P + Q := by linarith
  have hrPQ : r = P - Q := by linarith
  have hu : u = P' + Q' := by linarith
  have hs : s = P' - Q' := by linarith
  subst ht hrPQ hu hs
  have hPpos : 0 < P := by linarith
  have hQpos : 0 < Q := by linarith
  have hP'pos : 0 < P' := by linarith
  have hQ'pos : 0 < Q' := by linarith
  have hcPQ : IsCoprime P Q := by
    obtain ⟨a, b, hab⟩ := hcrt
    exact ⟨a + b, b - a, by linear_combination hab⟩
  have hcP'Q' : IsCoprime P' Q' := by
    obtain ⟨a, b, hab⟩ := hcsu
    exact ⟨a + b, b - a, by linear_combination hab⟩
  have hprod : P * Q = P' * Q' := by
    have : 4 * (P * Q) = 4 * (P' * Q') := by linear_combination -h1 - h2
    exact mul_left_cancel₀ (by norm_num) this
  obtain ⟨g, h, p, q, hPg, hQh, hP'g, hQ'h, hgh, hpq, hgp, hgq, hhp, hhq⟩ :=
    fsap_four_way_factor P Q P' Q' hPpos.ne' hcPQ hcP'Q' hprod
  have hg : g ≠ 0 := by rintro rfl; simp at hPg; exact hPpos.ne' hPg
  have hp : p ≠ 0 := by rintro rfl; simp at hPg; exact hPpos.ne' hPg
  have hh : h ≠ 0 := by rintro rfl; simp at hQh; exact hQpos.ne' hQh
  have hq : q ≠ 0 := by rintro rfl; simp at hQh; exact hQpos.ne' hQh
  have key : 2 * (g * h * p * q) = (g ^ 2 - h ^ 2) * (q ^ 2 - p ^ 2) := by
    subst hPg hQh hP'g hQ'h
    have : 2 * (2 * (g * h * p * q)) = 2 * ((g ^ 2 - h ^ 2) * (q ^ 2 - p ^ 2)) := by
      linear_combination -h2
    exact mul_left_cancel₀ two_ne_zero this
  obtain ⟨X, Y, hX, hY, hXY, hZ, hW⟩ :=
    fsap_concordant_of_four_params g h p q hg hh hp hq hgh hpq hgp hgq hhp hhq key
  exact fsap_no_concordant_pair _ X Y rfl hX hY hXY hZ hW

set_option maxRecDepth 100000 in
private theorem four_squares_ap_descent_step (r s t u : ℤ)
    (hr : 0 < r) (hrs : r < s) (hst : s < t) (htu : t < u)
    (h1 : r ^ 2 + t ^ 2 = 2 * s ^ 2) (h2 : s ^ 2 + u ^ 2 = 2 * t ^ 2) :
    ∃ r' s' t' u' : ℤ, 0 < r' ∧ r' < s' ∧ s' < t' ∧ t' < u' ∧
      r' ^ 2 + t' ^ 2 = 2 * s' ^ 2 ∧ s' ^ 2 + u' ^ 2 = 2 * t' ^ 2 ∧
      u'.natAbs < u.natAbs := by
  by_cases hprim : Int.gcd (Int.gcd r s) (Int.gcd t u) = 1
  ·
    exact four_squares_ap_descent_step_primitive r s t u hr hrs hst htu h1 h2 hprim
  ·

    have hrs_ne : Int.gcd r s ≠ 0 := by
      intro h; rw [Int.gcd_eq_zero_iff] at h; exact (ne_of_gt hr) h.1
    have hg_ne : Int.gcd (Int.gcd r s) (Int.gcd t u) ≠ 0 := by
      intro h; rw [Int.gcd_eq_zero_iff] at h; exact hrs_ne (by exact_mod_cast h.1)
    have hg_ge2 : 2 ≤ Int.gcd (Int.gcd r s) (Int.gcd t u) := by omega
    have hgz_pos : (0 : ℤ) < (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) := by
      exact_mod_cast (by omega : 0 < Int.gcd (Int.gcd r s) (Int.gcd t u))
    have hgz_ge2 : (2 : ℤ) ≤ (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) := by exact_mod_cast hg_ge2

    have hdvd_r : (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) ∣ r :=
      (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left r s)
    have hdvd_s : (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) ∣ s :=
      (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right r s)
    have hdvd_t : (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) ∣ t :=
      (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left t u)
    have hdvd_u : (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) ∣ u :=
      (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right t u)
    obtain ⟨r0, hr0⟩ := hdvd_r
    obtain ⟨s0, hs0⟩ := hdvd_s
    obtain ⟨t0, ht0⟩ := hdvd_t
    obtain ⟨u0, hu0⟩ := hdvd_u
    set g : ℤ := (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) with hg_def

    have hr0pos : 0 < r0 := by
      rcases mul_pos_iff.mp (hr0 ▸ hr : 0 < g * r0) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (not_lt.mpr (le_of_lt hgz_pos))

    have hr0s0 : r0 < s0 :=
      lt_of_mul_lt_mul_left (by rw [← hr0, ← hs0]; exact hrs) (le_of_lt hgz_pos)
    have hs0t0 : s0 < t0 :=
      lt_of_mul_lt_mul_left (by rw [← hs0, ← ht0]; exact hst) (le_of_lt hgz_pos)
    have ht0u0 : t0 < u0 :=
      lt_of_mul_lt_mul_left (by rw [← ht0, ← hu0]; exact htu) (le_of_lt hgz_pos)

    have hgsq_ne : g ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hgz_pos)
    have h1' : r0 ^ 2 + t0 ^ 2 = 2 * s0 ^ 2 := by
      have hsub : (g * r0) ^ 2 + (g * t0) ^ 2 = 2 * (g * s0) ^ 2 := by
        rw [← hr0, ← ht0, ← hs0]; exact h1
      have hg2 : g ^ 2 * (r0 ^ 2 + t0 ^ 2) = g ^ 2 * (2 * s0 ^ 2) := by linear_combination hsub
      exact mul_left_cancel₀ hgsq_ne hg2
    have h2' : s0 ^ 2 + u0 ^ 2 = 2 * t0 ^ 2 := by
      have hsub : (g * s0) ^ 2 + (g * u0) ^ 2 = 2 * (g * t0) ^ 2 := by
        rw [← hs0, ← hu0, ← ht0]; exact h2
      have hg2 : g ^ 2 * (s0 ^ 2 + u0 ^ 2) = g ^ 2 * (2 * t0 ^ 2) := by linear_combination hsub
      exact mul_left_cancel₀ hgsq_ne hg2

    have hu0pos : 0 < u0 := lt_trans hr0pos (lt_trans hr0s0 (lt_trans hs0t0 ht0u0))
    have hu0_lt_u : u0 < u := by
      rw [hu0]; nlinarith [hgz_ge2, hu0pos, mul_le_mul_of_nonneg_right hgz_ge2 (le_of_lt hu0pos)]
    have hshrink : u0.natAbs < u.natAbs := by
      omega
    exact ⟨r0, s0, t0, u0, hr0pos, hr0s0, hs0t0, ht0u0, h1', h2', hshrink⟩

set_option maxRecDepth 100000 in
theorem four_squares_ap_descent (r s t u : ℤ)
    (hr : 0 < r) (hrs : r < s) (hst : s < t) (htu : t < u)
    (h1 : r ^ 2 + t ^ 2 = 2 * s ^ 2) (h2 : s ^ 2 + u ^ 2 = 2 * t ^ 2) : False := by
  suffices H : ∀ N : ℕ, ∀ r s t u : ℤ, u.natAbs = N →
      0 < r → r < s → s < t → t < u →
      r ^ 2 + t ^ 2 = 2 * s ^ 2 → s ^ 2 + u ^ 2 = 2 * t ^ 2 → False by
    exact H u.natAbs r s t u rfl hr hrs hst htu h1 h2
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro r s t u hN hr hrs hst htu h1 h2
    obtain ⟨r', s', t', u', hr', hrs', hst', htu', h1', h2', hlt⟩ :=
      four_squares_ap_descent_step r s t u hr hrs hst htu h1 h2
    exact ih u'.natAbs (hN ▸ hlt) r' s' t' u' rfl hr' hrs' hst' htu' h1' h2'

set_option maxRecDepth 100000 in
private theorem no_four_squares_in_ap_pos (r s t u D : ℤ) (hD : 0 < D)
    (h1 : s ^ 2 = r ^ 2 + D) (h2 : t ^ 2 = s ^ 2 + D) (h3 : u ^ 2 = t ^ 2 + D) : False := by
  have c1 : r ^ 2 + t ^ 2 = 2 * s ^ 2 := by linarith
  have c2 : s ^ 2 + u ^ 2 = 2 * t ^ 2 := by linarith
  have hsq_rs : r ^ 2 < s ^ 2 := by linarith
  have hsq_st : s ^ 2 < t ^ 2 := by linarith
  have hsq_tu : t ^ 2 < u ^ 2 := by linarith
  set R := (r.natAbs : ℤ) with hRdef
  set S := (s.natAbs : ℤ) with hSdef
  set T := (t.natAbs : ℤ) with hTdef
  set U := (u.natAbs : ℤ) with hUdef
  have hRsq : R ^ 2 = r ^ 2 := by rw [hRdef, Int.natAbs_sq]
  have hSsq : S ^ 2 = s ^ 2 := by rw [hSdef, Int.natAbs_sq]
  have hTsq : T ^ 2 = t ^ 2 := by rw [hTdef, Int.natAbs_sq]
  have hUsq : U ^ 2 = u ^ 2 := by rw [hUdef, Int.natAbs_sq]
  have hRnn : 0 ≤ R := by positivity
  have hSnn : 0 ≤ S := by positivity
  have hTnn : 0 ≤ T := by positivity
  have hUnn : 0 ≤ U := by positivity
  have hRS : R < S := by nlinarith [hRsq, hSsq, hsq_rs, hRnn, hSnn]
  have hST : S < T := by nlinarith [hSsq, hTsq, hsq_st, hSnn, hTnn]
  have hTU : T < U := by nlinarith [hTsq, hUsq, hsq_tu, hTnn, hUnn]
  have hRpos : 0 < R := by
    rcases lt_or_eq_of_le hRnn with h | h
    · exact h
    · exfalso
      have hr0 : r ^ 2 = 0 := by rw [← hRsq, ← h]; ring
      have hs2 : s ^ 2 = D := by linarith
      have ht2 : t ^ 2 = 2 * s ^ 2 := by linarith
      have hs0 := eq_zero_of_sq_eq_two_mul_sq t s ht2
      rw [hs0] at hs2; simp at hs2; omega
  have c1' : R ^ 2 + T ^ 2 = 2 * S ^ 2 := by rw [hRsq, hTsq, hSsq]; exact c1
  have c2' : S ^ 2 + U ^ 2 = 2 * T ^ 2 := by rw [hSsq, hUsq, hTsq]; exact c2
  exact four_squares_ap_descent R S T U hRpos hRS hST hTU c1' c2'

set_option maxRecDepth 100000 in
theorem no_four_squares_in_ap (r s t u D : ℤ) (hD : D ≠ 0)
    (h1 : s ^ 2 = r ^ 2 + D) (h2 : t ^ 2 = s ^ 2 + D) (h3 : u ^ 2 = t ^ 2 + D) : False := by
  rcases lt_trichotomy D 0 with hneg | hzero | hpos
  ·
    exact no_four_squares_in_ap_pos u t s r (-D) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact hD hzero
  · exact no_four_squares_in_ap_pos r s t u D hpos h1 h2 h3

set_option maxRecDepth 100000 in
theorem concordant_forms_gcd3 (e f P Q : ℕ) (_he : 0 < e) (_hf : 0 < f) (hne : e ≠ f)
    (_hcop : Nat.Coprime e f) (_heo : Odd e) (_hfo : Odd f)
    (h1 : e ^ 2 + P ^ 2 = 2 * Q ^ 2) (h2 : f ^ 2 + Q ^ 2 = 2 * P ^ 2) : False := by

  have h1z : (e : ℤ) ^ 2 + (P : ℤ) ^ 2 = 2 * (Q : ℤ) ^ 2 := by exact_mod_cast h1
  have h2z : (f : ℤ) ^ 2 + (Q : ℤ) ^ 2 = 2 * (P : ℤ) ^ 2 := by exact_mod_cast h2

  set D : ℤ := (Q : ℤ) ^ 2 - (e : ℤ) ^ 2 with hD_def

  have hD_ne : D ≠ 0 := by
    intro hD0
    have hQe : (Q : ℤ) ^ 2 = (e : ℤ) ^ 2 := by rw [hD_def] at hD0; linarith
    have hPe : (P : ℤ) ^ 2 = (e : ℤ) ^ 2 := by linarith [h1z, hQe]
    have hfe : (f : ℤ) ^ 2 = (e : ℤ) ^ 2 := by linarith [h2z, hQe, hPe]
    have hfe_nat : f ^ 2 = e ^ 2 := by exact_mod_cast hfe
    exact hne (Nat.pow_left_injective (by norm_num) hfe_nat).symm

  have hs1 : (Q : ℤ) ^ 2 = (e : ℤ) ^ 2 + D := by rw [hD_def]; ring
  have hs2 : (P : ℤ) ^ 2 = (Q : ℤ) ^ 2 + D := by rw [hD_def]; linarith [h1z]
  have hs3 : (f : ℤ) ^ 2 = (P : ℤ) ^ 2 + D := by rw [hD_def]; linarith [h1z, h2z]
  exact no_four_squares_in_ap (e : ℤ) (Q : ℤ) (P : ℤ) (f : ℤ) D hD_ne hs1 hs2 hs3

set_option maxRecDepth 100000 in
theorem concordant_forms_core_odd (e f W : ℕ) (he : 0 < e) (hf : 0 < f) (hne : e ≠ f)
    (hcop : Nat.Coprime e f) (heo : Odd e) (hfo : Odd f) :
    W ^ 2 ≠ (2 * f ^ 2 + e ^ 2) * (f ^ 2 + 2 * e ^ 2) := by
  intro hW
  set A := 2 * f ^ 2 + e ^ 2 with hA_def
  set B := f ^ 2 + 2 * e ^ 2 with hB_def

  have hesq_odd : Odd (e ^ 2) := heo.pow
  have hfsq_odd : Odd (f ^ 2) := hfo.pow
  have hAodd : Odd A := by rw [hA_def]; exact (even_two_mul (f ^ 2)).add_odd hesq_odd

  have hg_dvd_A : Nat.gcd A B ∣ A := Nat.gcd_dvd_left A B
  have hg_dvd_B : Nat.gcd A B ∣ B := Nat.gcd_dvd_right A B
  have hg_dvd_2A : Nat.gcd A B ∣ 2 * A := hg_dvd_A.mul_left 2
  have hg_dvd_2B : Nat.gcd A B ∣ 2 * B := hg_dvd_B.mul_left 2
  have heq3f : 2 * A - B = 3 * f ^ 2 := by rw [hA_def, hB_def]; omega
  have heq3e : 2 * B - A = 3 * e ^ 2 := by rw [hA_def, hB_def]; omega
  have hg_dvd_3f2 : Nat.gcd A B ∣ 3 * f ^ 2 := by
    rw [← heq3f]; exact Nat.dvd_sub hg_dvd_2A hg_dvd_B
  have hg_dvd_3e2 : Nat.gcd A B ∣ 3 * e ^ 2 := by
    rw [← heq3e]; exact Nat.dvd_sub hg_dvd_2B hg_dvd_A
  have hcop_sq' : Nat.gcd (e ^ 2) (f ^ 2) = 1 := hcop.pow 2 2
  have hgcd3ef : Nat.gcd (3 * e ^ 2) (3 * f ^ 2) = 3 := by
    rw [Nat.gcd_mul_left, hcop_sq', mul_one]
  have hg_dvd3 : Nat.gcd A B ∣ 3 := by
    rw [← hgcd3ef]; exact Nat.dvd_gcd hg_dvd_3e2 hg_dvd_3f2
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hg_dvd3 with hg1 | hg3
  ·
    have hunit : IsUnit (gcd A B) := by rw [gcd_eq_nat_gcd, hg1]; exact isUnit_one
    obtain ⟨P, hP⟩ := exists_eq_pow_of_mul_eq_pow hunit hW.symm
    have hPodd : Odd P := by
      rcases Nat.even_or_odd P with hPe | hPo
      · exfalso
        obtain ⟨k, hk⟩ := hPe
        have hAeven : Even A := by rw [hP, hk]; exact ⟨2 * k ^ 2, by ring⟩
        exact (Nat.not_even_iff_odd.mpr hAodd) hAeven
      · exact hPo
    have hPsq8 : P ^ 2 % 8 = 1 := odd_sq_mod_eight P hPodd
    have hA8 : A % 8 = 3 := by
      rw [hA_def]
      have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight e heo
      have hf8 : f ^ 2 % 8 = 1 := odd_sq_mod_eight f hfo
      omega
    rw [hP] at hA8
    omega
  ·
    have h3A : (3 : ℕ) ∣ A := by rw [← hg3]; exact hg_dvd_A
    have h3B : (3 : ℕ) ∣ B := by rw [← hg3]; exact hg_dvd_B
    obtain ⟨A', hA'⟩ := h3A
    obtain ⟨B', hB'⟩ := h3B
    have h3gcd : (3 : ℕ) * Nat.gcd A' B' = 3 := by
      rw [← Nat.gcd_mul_left, ← hA', ← hB']; exact hg3
    have hgcdA'B' : Nat.gcd A' B' = 1 := by omega
    have hWsq9 : W ^ 2 = 9 * (A' * B') := by rw [hW, hA', hB']; ring
    have hp3 : Nat.Prime 3 := by decide
    have h9dvdWsq : (9 : ℕ) ∣ W ^ 2 := ⟨A' * B', hWsq9⟩
    have h3dvdWsq : (3 : ℕ) ∣ W ^ 2 := dvd_trans (by norm_num : (3 : ℕ) ∣ 9) h9dvdWsq
    obtain ⟨W', hW'⟩ := hp3.dvd_of_dvd_pow h3dvdWsq
    have hWsq9' : (3 * W') ^ 2 = 9 * (A' * B') := by rw [← hW']; exact hWsq9
    have hexpand : (3 * W') ^ 2 = 9 * W' ^ 2 := by ring
    rw [hexpand] at hWsq9'
    have hW'sq : W' ^ 2 = A' * B' := by omega
    have hunitA'B' : IsUnit (gcd A' B') := by rw [gcd_eq_nat_gcd, hgcdA'B']; exact isUnit_one
    obtain ⟨P, hP'⟩ := exists_eq_pow_of_mul_eq_pow hunitA'B' hW'sq.symm
    have hgcdB'A' : Nat.gcd B' A' = 1 := by rw [Nat.gcd_comm]; exact hgcdA'B'
    have hunitB'A' : IsUnit (gcd B' A') := by rw [gcd_eq_nat_gcd, hgcdB'A']; exact isUnit_one
    have hW'sq' : B' * A' = W' ^ 2 := by rw [mul_comm]; exact hW'sq.symm
    obtain ⟨Q, hQ'⟩ := exists_eq_pow_of_mul_eq_pow hunitB'A' hW'sq'
    have hAeq : A = 3 * P ^ 2 := by rw [hA', hP']
    have hBeq : B = 3 * Q ^ 2 := by rw [hB', hQ']
    have hf_eq : f ^ 2 + Q ^ 2 = 2 * P ^ 2 := by
      have h1 := heq3f; rw [hAeq, hBeq] at h1; omega
    have he_eq : e ^ 2 + P ^ 2 = 2 * Q ^ 2 := by
      have h2 := heq3e; rw [hAeq, hBeq] at h2; omega
    exact concordant_forms_gcd3 e f P Q he hf hne hcop heo hfo he_eq hf_eq

set_option maxRecDepth 100000 in
theorem concordant_forms_core (e f W : ℕ) (he : 0 < e) (hf : 0 < f) (hne : e ≠ f)
    (hcop : Nat.Coprime e f) :
    W ^ 2 ≠ (2 * f ^ 2 + e ^ 2) * (f ^ 2 + 2 * e ^ 2) := by
  intro hW
  rcases Nat.even_or_odd e with hee | heo
  · rcases Nat.even_or_odd f with hfe | hfo
    ·
      have hg : Nat.gcd e f = 1 := hcop
      have : (2 : ℕ) ∣ 1 := hg ▸ Nat.dvd_gcd hee.two_dvd hfe.two_dvd
      norm_num at this
    ·
      obtain ⟨a, rfl⟩ := hee
      obtain ⟨b, rfl⟩ := hfo
      have hfac : (2 * (2 * b + 1) ^ 2 + (a + a) ^ 2) * ((2 * b + 1) ^ 2 + 2 * (a + a) ^ 2)
          = 16 * ((2 * b ^ 2 + 2 * b + a ^ 2) * (b ^ 2 + b + 2 * a ^ 2))
            + 4 * (2 * b ^ 2 + 2 * b + a ^ 2) + 8 * (b ^ 2 + b + 2 * a ^ 2) + 2 := by ring
      rw [hfac] at hW
      rcases sq_mod_four W with h | h <;> omega
  · rcases Nat.even_or_odd f with hfe | hfo
    ·
      obtain ⟨a, rfl⟩ := heo
      obtain ⟨b, rfl⟩ := hfe
      have hfac : (2 * (b + b) ^ 2 + (2 * a + 1) ^ 2) * ((b + b) ^ 2 + 2 * (2 * a + 1) ^ 2)
          = 16 * ((2 * b ^ 2 + a ^ 2 + a) * (b ^ 2 + 2 * a ^ 2 + 2 * a))
            + 8 * (2 * b ^ 2 + a ^ 2 + a) + 4 * (b ^ 2 + 2 * a ^ 2 + 2 * a) + 2 := by ring
      rw [hfac] at hW
      rcases sq_mod_four W with h | h <;> omega
    ·
      exact concordant_forms_core_odd e f W he hf hne hcop heo hfo hW

set_option maxRecDepth 100000 in
theorem sg7d_descent_core (n d e f q : ℕ) (hn : 0 < n) (hd : 2 ≤ d) (hcop : Nat.Coprime n d)
    (hef : e * f = d) (_h2q : (2 * q : ℤ) = (f : ℤ) ^ 4 - (e : ℤ) ^ 4)
    (hbridge : ((f : ℤ) ^ 2 - (e : ℤ) ^ 2) ^ 2 = 2 * (n : ℤ) * ((n : ℤ) + 3 * d)) : False := by

  have hepos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, zero_mul] at hef; omega
    · exact h
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, mul_zero] at hef; omega
    · exact h

  have hne : e ≠ f := by
    intro hh
    have hzero : ((f : ℤ) ^ 2 - (e : ℤ) ^ 2) = 0 := by rw [hh]; ring
    rw [hzero] at hbridge
    have hnpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    have hd0 : (0 : ℤ) < (d : ℤ) := by
      have : 0 < d := by omega
      exact_mod_cast this
    nlinarith [hbridge, hnpos, hd0,
      mul_pos hnpos (show (0 : ℤ) < (n : ℤ) + 3 * (d : ℤ) by linarith)]

  have hcop_ef : Nat.Coprime e f := by

    have hgd : Nat.gcd e f ∣ d := hef ▸ (Nat.gcd_dvd_left e f).mul_right f
    have hgf2 : Nat.gcd e f ∣ f ^ 2 := (Nat.gcd_dvd_right e f).trans (dvd_pow_self f two_ne_zero)
    have hge2 : Nat.gcd e f ∣ e ^ 2 := (Nat.gcd_dvd_left e f).trans (dvd_pow_self e two_ne_zero)
    have hgD : ((Nat.gcd e f : ℤ)) ∣ ((f : ℤ) ^ 2 - (e : ℤ) ^ 2) := by
      have h1 : ((Nat.gcd e f : ℤ)) ∣ ((f : ℤ) ^ 2) := by exact_mod_cast hgf2
      have h2 : ((Nat.gcd e f : ℤ)) ∣ ((e : ℤ) ^ 2) := by exact_mod_cast hge2
      exact dvd_sub h1 h2
    have hg2D : ((Nat.gcd e f : ℤ)) ^ 2 ∣ ((f : ℤ) ^ 2 - (e : ℤ) ^ 2) ^ 2 :=
      pow_dvd_pow_of_dvd hgD 2
    rw [hbridge] at hg2D
    have hg2N : (Nat.gcd e f) ^ 2 ∣ 2 * n * (n + 3 * d) := by
      have hcast : (((Nat.gcd e f) ^ 2 : ℕ) : ℤ) ∣ ((2 * n * (n + 3 * d) : ℕ) : ℤ) := by
        push_cast; exact hg2D
      exact_mod_cast hcast

    have hcop_gn : Nat.Coprime (Nat.gcd e f) n := (hcop.coprime_dvd_right hgd).symm
    have hcop_gn3d : Nat.Coprime (Nat.gcd e f) (n + 3 * d) := by
      obtain ⟨k, hk⟩ := hgd.mul_left 3
      have hrw : n + 3 * d = n + k * Nat.gcd e f := by rw [mul_comm k, ← hk]
      rw [hrw]
      exact (Nat.coprime_add_mul_right_right (Nat.gcd e f) n k).mpr hcop_gn
    have hcop_g2 : Nat.Coprime ((Nat.gcd e f) ^ 2) (n * (n + 3 * d)) :=
      Nat.Coprime.pow_left 2 (hcop_gn.mul_right hcop_gn3d)

    have hdvd2 : (Nat.gcd e f) ^ 2 ∣ 2 := by
      have h2 : (Nat.gcd e f) ^ 2 ∣ 2 * (n * (n + 3 * d)) := by rw [← mul_assoc]; exact hg2N
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop_g2 h2
    have hgdvd2 : Nat.gcd e f ∣ 2 := (dvd_pow_self (Nat.gcd e f) two_ne_zero).trans hdvd2
    have hle : Nat.gcd e f ≤ 2 := Nat.le_of_dvd (by norm_num) hgdvd2
    have hpos : 0 < Nat.gcd e f := by
      apply Nat.pos_of_ne_zero
      intro h; rw [Nat.gcd_eq_zero_iff] at h; omega
    rcases (by omega : Nat.gcd e f = 1 ∨ Nat.gcd e f = 2) with h | h
    · exact h
    · exfalso; rw [h] at hdvd2; norm_num at hdvd2

  have hefz : (e : ℤ) * (f : ℤ) = (d : ℤ) := by exact_mod_cast hef
  have hWsq : (2 * n + 3 * d) ^ 2 = (2 * f ^ 2 + e ^ 2) * (f ^ 2 + 2 * e ^ 2) := by
    have hZ : ((2 * n + 3 * d : ℕ) : ℤ) ^ 2
        = (((2 * f ^ 2 + e ^ 2) * (f ^ 2 + 2 * e ^ 2) : ℕ) : ℤ) := by
      push_cast
      linear_combination -2 * hbridge - 9 * ((d : ℤ) + (e : ℤ) * (f : ℤ)) * hefz
    exact_mod_cast hZ
  exact concordant_forms_core e f (2 * n + 3 * d) hepos hfpos hne hcop_ef hWsq

set_option maxRecDepth 100000 in
private theorem isUnit_gcd_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    IsUnit (GCDMonoid.gcd a b) := by
  rw [gcd_eq_nat_gcd]
  have hg : Nat.gcd a b = 1 := h
  rw [hg]; exact isUnit_one

set_option maxRecDepth 100000 in
private theorem sq_of_coprime_mul_left {a b c : ℕ} (h : Nat.Coprime a b)
    (habc : a * b = c ^ 2) : ∃ p, a = p ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (isUnit_gcd_of_coprime h) habc

set_option maxRecDepth 100000 in
private theorem sq_of_coprime_mul_right {a b c : ℕ} (h : Nat.Coprime a b)
    (habc : a * b = c ^ 2) : ∃ p, b = p ^ 2 :=
  sq_of_coprime_mul_left h.symm (by rw [mul_comm]; exact habc)

set_option maxRecDepth 100000 in
theorem sg7e_even_branch (n d x q : ℕ) (hn : 0 < n) (hd : 2 ≤ d) (hcop : Nat.Coprime n d)
    (heven : Even d) (hx_def : x = n ^ 2 + 3 * n * d + d ^ 2) (hxq : q ^ 2 + d ^ 4 = x ^ 2)
    (hgcd_xd : Nat.Coprime x d) : False := by

  have hx_odd_mod : x % 2 = 1 := by
    rcases Nat.even_or_odd x with he | ho
    · exfalso
      have hg : Nat.gcd x d = 1 := hgcd_xd
      have : (2 : ℕ) ∣ 1 := hg ▸ Nat.dvd_gcd he.two_dvd heven.two_dvd
      omega
    · exact Nat.odd_iff.mp ho
  have hd2_even_mod : d ^ 2 % 2 = 0 := by
    have : Even (d ^ 2) := by rw [pow_two]; exact heven.mul_right d
    exact Nat.even_iff.mp this

  have hd2_lt_x : d ^ 2 < x := by
    have hn2 : 0 < n ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero 2 (by omega))
    rw [hx_def]; omega
  have hd2_le_x : d ^ 2 ≤ x := le_of_lt hd2_lt_x

  set A := x - d ^ 2 with hA_def
  set B := x + d ^ 2 with hB_def
  have hApd : A + d ^ 2 = x := by omega
  have hAeq : A = n * (n + 3 * d) := by
    have hx2 : x = n * (n + 3 * d) + d ^ 2 := by rw [hx_def]; ring
    omega
  have hBeq : B = (n + d) * (n + 2 * d) := by rw [hB_def, hx_def]; ring

  have hAB : A * B = q ^ 2 := by
    have hP : n * (n + 3 * d) * ((n + d) * (n + 2 * d)) + d ^ 4 = x ^ 2 := by rw [hx_def]; ring
    have hval : A * B = n * (n + 3 * d) * ((n + d) * (n + 2 * d)) := by rw [hAeq, hBeq]
    omega

  have hA_odd_mod : A % 2 = 1 := by omega
  have hB_odd_mod : B % 2 = 1 := by omega

  have hcopAB : Nat.Coprime A B := by
    have hgA : Nat.gcd A B ∣ A := Nat.gcd_dvd_left A B
    have hgB : Nat.gcd A B ∣ B := Nat.gcd_dvd_right A B
    have hsum : A + B = 2 * x := by omega
    have hg2x : Nat.gcd A B ∣ 2 * x := by rw [← hsum]; exact dvd_add hgA hgB
    have hdiff : B - A = 2 * d ^ 2 := by omega
    have hg2d2 : Nat.gcd A B ∣ 2 * d ^ 2 := by rw [← hdiff]; exact Nat.dvd_sub hgB hgA
    have hg_cop2 : Nat.Coprime (Nat.gcd A B) 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h2g
      have : 2 ∣ A := h2g.trans hgA
      omega
    have hgx : Nat.gcd A B ∣ x := hg_cop2.dvd_of_dvd_mul_left hg2x
    have hgd2 : Nat.gcd A B ∣ d ^ 2 := hg_cop2.dvd_of_dvd_mul_left hg2d2
    have hxd2_one : Nat.gcd x (d ^ 2) = 1 := hgcd_xd.pow_right 2
    have hg_dvd : Nat.gcd A B ∣ Nat.gcd x (d ^ 2) := Nat.dvd_gcd hgx hgd2
    rw [hxd2_one] at hg_dvd
    exact Nat.dvd_one.mp hg_dvd

  obtain ⟨P, hP⟩ := sq_of_coprime_mul_left hcopAB hAB
  obtain ⟨R, hR⟩ := sq_of_coprime_mul_right hcopAB hAB

  have hcop_ndd : Nat.Coprime (n + d) (n + 2 * d) := by
    have e1 : n + 2 * d = (n + d) + d := by ring
    rw [e1, Nat.coprime_self_add_right]
    exact Nat.coprime_add_self_left.mpr hcop
  have hBsq_split : (n + d) * (n + 2 * d) = R ^ 2 := by rw [← hBeq]; exact hR
  obtain ⟨T1, hT1⟩ := sq_of_coprime_mul_left hcop_ndd hBsq_split
  obtain ⟨T2, hT2⟩ := sq_of_coprime_mul_right hcop_ndd hBsq_split

  by_cases h3n : 3 ∣ n
  ·
    obtain ⟨n', hn'⟩ := h3n
    have hn'_pos : 0 < n' := by omega
    have hn'_dvd : n' ∣ n := ⟨3, by rw [hn']; ring⟩
    have hcop_n'd : Nat.Coprime n' d := Nat.Coprime.coprime_dvd_left hn'_dvd hcop
    have hcop_n'n'd : Nat.Coprime n' (n' + d) := Nat.coprime_self_add_right.mpr hcop_n'd

    have hA9 : A = 9 * (n' * (n' + d)) := by rw [hAeq, hn']; ring
    have hP9 : P ^ 2 = 9 * (n' * (n' + d)) := by rw [← hP]; exact hA9
    have h3P2 : 3 ∣ P ^ 2 := ⟨3 * (n' * (n' + d)), by rw [hP9]; ring⟩
    obtain ⟨P', hP'⟩ := Nat.prime_three.dvd_of_dvd_pow h3P2
    have hP'sq : n' * (n' + d) = P' ^ 2 := by
      have h := hP9
      rw [hP'] at h
      have h2 : 9 * P' ^ 2 = 9 * (n' * (n' + d)) := by rw [← h]; ring
      omega
    obtain ⟨s1, hs1⟩ := sq_of_coprime_mul_left hcop_n'n'd hP'sq
    obtain ⟨s2, hs2⟩ := sq_of_coprime_mul_right hcop_n'n'd hP'sq

    have hT1eq : T1 ^ 2 = 2 * s1 ^ 2 + s2 ^ 2 := by omega
    have hT2eq : T2 ^ 2 = s1 ^ 2 + 2 * s2 ^ 2 := by omega
    have hs1_pos : 0 < s1 := by
      have h2 : 0 < s1 ^ 2 := hs1 ▸ hn'_pos
      exact Nat.pos_of_ne_zero (fun h => by simp [h] at h2)
    have hs2_pos : 0 < s2 := by
      have h2 : 0 < s2 ^ 2 := by rw [← hs2]; omega
      exact Nat.pos_of_ne_zero (fun h => by simp [h] at h2)
    have hs_ne : s2 ≠ s1 := by
      intro h; rw [h] at hs2; omega
    have hcop_s : Nat.Coprime s2 s1 := by
      have hc : Nat.Coprime (s1 ^ 2) (s2 ^ 2) := by rw [← hs1, ← hs2]; exact hcop_n'n'd
      have h1 : Nat.Coprime s1 (s2 ^ 2) :=
        Nat.Coprime.coprime_dvd_left (dvd_pow_self s1 (by norm_num)) hc
      exact (Nat.Coprime.coprime_dvd_right (dvd_pow_self s2 (by norm_num)) h1).symm
    have hprod_sq : (T1 * T2) ^ 2 = (2 * s1 ^ 2 + s2 ^ 2) * (s1 ^ 2 + 2 * s2 ^ 2) := by
      rw [mul_pow, hT1eq, hT2eq]
    exact absurd hprod_sq (concordant_forms_core s2 s1 (T1 * T2) hs2_pos hs1_pos hs_ne hcop_s)
  ·
    have hcop_n3 : Nat.Coprime n 3 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3n).symm
    have hcop_n3d : Nat.Coprime n (3 * d) := hcop_n3.mul_right hcop
    have hcop_n_n3d : Nat.Coprime n (n + 3 * d) := Nat.coprime_self_add_right.mpr hcop_n3d
    have hAsq : n * (n + 3 * d) = P ^ 2 := by rw [← hAeq]; exact hP
    obtain ⟨u, hu⟩ := sq_of_coprime_mul_left hcop_n_n3d hAsq
    obtain ⟨v, hv⟩ := sq_of_coprime_mul_right hcop_n_n3d hAsq

    have zu : (u : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast hu.symm
    have zT1 : (T1 : ℤ) ^ 2 = (n : ℤ) + (d : ℤ) := by exact_mod_cast hT1.symm
    have zT2 : (T2 : ℤ) ^ 2 = (n : ℤ) + 2 * (d : ℤ) := by exact_mod_cast hT2.symm
    have zv : (v : ℤ) ^ 2 = (n : ℤ) + 3 * (d : ℤ) := by exact_mod_cast hv.symm
    refine no_four_squares_in_ap (u : ℤ) (T1 : ℤ) (T2 : ℤ) (v : ℤ) (d : ℤ) ?_ ?_ ?_ ?_
    · exact Nat.cast_ne_zero.mpr (by omega)
    · linear_combination zT1 - zu
    · linear_combination zT2 - zT1
    · linear_combination zv - zT2

set_option maxRecDepth 100000 in
theorem ap4_prod_ne_sq_d_ge_two (n d q : ℕ) (hn : 0 < n) (hd : 2 ≤ d) (hcop : n.gcd d = 1) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  intro heq
  set x := n ^ 2 + 3 * n * d + d ^ 2 with hx_def
  have hkey : n * (n + d) * (n + 2 * d) * (n + 3 * d) + d ^ 4 = x ^ 2 := by
    rw [hx_def]; ring
  have hxq : q ^ 2 + d ^ 4 = x ^ 2 := by rw [← heq]; exact hkey

  have hx_eq : x = n ^ 2 + (3 * n + d) * d := by rw [hx_def]; ring
  have hcop_n2 : Nat.Coprime (n ^ 2) d := Nat.Coprime.pow_left 2 hcop
  have hgcd_xd : Nat.Coprime x d := by
    rw [hx_eq]
    exact (Nat.coprime_add_mul_right_left (n ^ 2) d (3 * n + d)).mpr hcop_n2

  have hint : (x : ℤ) ^ 2 - (q : ℤ) ^ 2 = (d : ℤ) ^ 4 := by
    have := hxq
    zify at this
    linarith
  have hfactor : ((x : ℤ) - q) * ((x : ℤ) + q) = (d : ℤ) ^ 4 := by nlinarith [hint]

  have hP_pos : 0 < n * (n + d) * (n + 2 * d) * (n + 3 * d) := by positivity
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0] at heq; simp at heq; omega
    · exact h0

  have hd4_ge : (16 : ℕ) ≤ d ^ 4 := by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
    _ ≤ d ^ 4 := Nat.pow_le_pow_left hd 4
  have hqx : q < x := by
    have hq2x2 : q ^ 2 < x ^ 2 := by omega
    by_contra h
    have hle : x ≤ q := by omega
    have : x ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle 2
    omega

  have hd2_lt_x : d ^ 2 < x := by rw [hx_def]; nlinarith

  have hlow : x - d ^ 2 < q := by
    by_contra hcon
    have hle : q + d ^ 2 ≤ x := by omega
    have hsq : (q + d ^ 2) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith [hxq, hsq, hq_pos, hd]

  have hcop_xq : Nat.Coprime x q := coprime_of_sq_sub_sq_eq_pow4 x q d hxq hgcd_xd

  set az : ℤ := (x : ℤ) - (q : ℤ) with haz_def
  set bz : ℤ := (x : ℤ) + (q : ℤ) with hbz_def
  have hab : az * bz = (d : ℤ) ^ 4 := hfactor

  have hcast_hqx : (q : ℤ) < (x : ℤ) := by exact_mod_cast hqx
  have haz_ge1 : 1 ≤ az := by rw [haz_def]; omega
  have hcast_hlow : (x : ℤ) - (d : ℤ) ^ 2 < (q : ℤ) := by
    have hle' : d ^ 2 ≤ x := le_of_lt hd2_lt_x
    zify [hle'] at hlow
    linarith
  have haz_le : az ≤ (d : ℤ) ^ 2 - 1 := by rw [haz_def]; omega

  have hcop_xq_z : Int.gcd (x : ℤ) (q : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hcop_xq
  have hgcd_ab : Int.gcd az bz ∣ 2 := by
    rw [haz_def, hbz_def]
    exact gcd_sub_add_dvd_two_of_coprime (x : ℤ) (q : ℤ) hcop_xq_z

  have haz_pos : 0 < az := by linarith
  have hbz_pos : 0 < bz := by
    have : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
    have hqz_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
    rw [hbz_def]; linarith

  rcases Nat.even_or_odd d with hde | hdo
  · exact sg7e_even_branch n d x q hn hd hcop hde hx_def hxq hgcd_xd
  ·
    have hd4odd : Odd ((d : ℤ) ^ 4) := by
      have : Odd (d : ℤ) := by exact_mod_cast hdo
      exact this.pow
    have habodd : Odd (az * bz) := hab ▸ hd4odd
    have haz_odd : Odd az := (Int.odd_mul.mp habodd).1
    have hgcd_eq_one : Int.gcd az bz = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hgcd_ab with h1 | h2
      · exact h1
      · exfalso
        have hdvd2 : (2 : ℤ) ∣ az := by
          have := Int.gcd_dvd_left az bz
          rw [h2] at this
          exact_mod_cast this
        exact (Int.not_even_iff_odd.mpr haz_odd) (even_iff_two_dvd.mpr hdvd2)

    obtain ⟨e, f, hae, hbf, hefd⟩ := sg7b_odd_branch d az bz hab hgcd_eq_one haz_pos hbz_pos

    have hxc : (x : ℤ) = (n : ℤ) ^ 2 + 3 * n * d + d ^ 2 := by rw [hx_def]; push_cast; ring
    have hsum : (e : ℤ) ^ 4 + (f : ℤ) ^ 4 = 2 * ((n : ℤ) ^ 2 + 3 * n * d + d ^ 2) := by
      have hstep : (e : ℤ) ^ 4 + (f : ℤ) ^ 4 = 2 * (x : ℤ) := by
        rw [← hae, ← hbf, haz_def, hbz_def]; ring
      rw [hstep, hxc]
    have hbridge : ((f : ℤ) ^ 2 - (e : ℤ) ^ 2) ^ 2 = 2 * (n : ℤ) * ((n : ℤ) + 3 * d) :=
      sg7c_bridge n d e f hefd hsum
    have h2q : (2 * (q : ℤ)) = (f : ℤ) ^ 4 - (e : ℤ) ^ 4 := by
      rw [← hbf, ← hae, hbz_def, haz_def]; ring
    exact sg7d_descent_core n d e f q hn hd hcop hefd h2q hbridge

set_option maxRecDepth 100000 in
theorem ap4_prod_ne_sq (n d q : ℕ) (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · have hd1 : d = 1 := by omega
    subst hd1
    simpa using ap4_prod_ne_sq_d_eq_one n q hn
  · exact ap4_prod_ne_sq_d_ge_two n d q hn h2 hcop

end Erdos672

end
