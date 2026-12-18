import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimePowerBlock
import Conjectures.EmberEdisonNumberTheory.OeisErdos291IntervalCounting

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://doi.org/10.5802/crmath.282
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimePowerCounting : (∀ (m X : ℕ) (x : ℕ → ℝ) (p e : ℕ → ℕ) (η : ℝ),
  MonotoneOn x (Set.Iic m) → 0 ≤ x 0 → x m = (X : ℝ) →
  (∀ i < m, (p i).Prime ∧ Odd (p i) ∧ 0 < e i) →
  (∀ i < m, x i = (1 - 1 / (p i : ℝ)) * x (i + 1)) →
  (∀ i < m, |(p i : ℝ) ^ (e i + 1) - x (i + 1)| ≤ η) →
  (X : ℝ) - x 0 ≤ (((Finset.Ico ⌈x 0⌉₊ X).filter (fun n =>
    let L := (Finset.Icc 1 n).lcm (fun j => j)
    let a := ∑ j ∈ Finset.Icc 1 n, L / j
    1 < Nat.gcd a L)).card : ℝ) + 2 * (m : ℝ) * η + (m : ℝ) + 1) := by
  intro m X x p e η hmono hx0 hxend hp hxclose hright
  let c (i : ℕ) : ℕ := (p i - 1) * p i ^ e i
  let d (i : ℕ) : ℕ := p i ^ (e i + 1)
  let L (n : ℕ) := (Finset.Icc 1 n).lcm (fun j => j)
  let a (n : ℕ) := ∑ j ∈ Finset.Icc 1 n, L n / j
  let good (n : ℕ) : Prop := 1 < Nat.gcd (a n) (L n)
  have hgood (i : ℕ) (hi : i < m) (n : ℕ) (hn : n ∈ Finset.Ico (c i) (d i)) : good n := by
    have bounds := Finset.mem_Ico.mp hn
    have hdiv : p i ∣ Nat.gcd (a n) (L n) :=
      Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimePowerBlock (p i) (e i) n (hp i hi).1 (hp i hi).2.1 (hp i hi).2.2 bounds.1 bounds.2
    have hL : 0 < L n := by
      apply Nat.pos_of_ne_zero
      exact Finset.lcm_ne_zero_iff.mpr fun j hj => by
        have := (Finset.mem_Icc.mp hj).1
        omega
    exact lt_of_lt_of_le (hp i hi).1.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hL) hdiv)
  have herror (i : ℕ) (hi : i < m) :
      |(c i : ℝ) - x i| + |x (i + 1) - (d i : ℝ)| ≤ 2 * η := by
    have hp1 : 1 ≤ p i := (hp i hi).1.one_lt.le
    have hpc : (1 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp1
    have hpos : (0 : ℝ) < (p i : ℝ) := lt_of_lt_of_le zero_lt_one hpc
    have hr : 0 ≤ 1 - 1 / (p i : ℝ) :=
      sub_nonneg.mpr ((div_le_iff₀ hpos).2 (by simpa using hpc))
    have hr1 : 1 - 1 / (p i : ℝ) ≤ 1 := sub_le_self _ (by positivity)
    have hc : (c i : ℝ) = (1 - 1 / (p i : ℝ)) * (d i : ℝ) := by
      dsimp only [c, d]
      simp only [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one, Nat.cast_pow, pow_succ]
      field_simp [ne_of_gt hpos]
      <;> ring
    have hd : |(d i : ℝ) - x (i + 1)| ≤ η := by simpa only [d, Nat.cast_pow] using hright i hi
    have hl : |(c i : ℝ) - x i| ≤ η := calc
      |(c i : ℝ) - x i| =
          (1 - 1 / (p i : ℝ)) * |(d i : ℝ) - x (i + 1)| := by
        rw [hc, hxclose i hi, ← mul_sub, abs_mul, abs_of_nonneg hr]
      _ ≤ 1 * |(d i : ℝ) - x (i + 1)| :=
        mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
      _ ≤ η := by simpa using hd
    rw [abs_sub_comm (x (i + 1))]
    linarith
  have hsum :
      (∑ i ∈ Finset.range m, (|(c i : ℝ) - x i| + |x (i + 1) - (d i : ℝ)|)) ≤
        2 * (m : ℝ) * η := calc
    _ ≤ ∑ _i ∈ Finset.range m, (2 * η) := by
      exact Finset.sum_le_sum fun i hi => herror i (Finset.mem_range.mp hi)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm]
  have hcount := Conjectures.EmberEdisonNumberTheory.OeisErdos291IntervalCounting good x c d m hmono hx0 hgood
  rw [hxend] at hcount
  simp only [Nat.ceil_natCast] at hcount
  change (X : ℝ) - x 0 ≤ (((Finset.Ico ⌈x 0⌉₊ X).filter good).card : ℝ) +
    2 * (m : ℝ) * η + (m : ℝ) + 1
  linarith
