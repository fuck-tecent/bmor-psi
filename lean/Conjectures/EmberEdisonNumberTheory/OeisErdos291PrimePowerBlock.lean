import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos291SteinerbergerCriterion
import Conjectures.EmberEdisonNumberTheory.OeisErdos291OddHarmonicNumerator

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://doi.org/10.5802/crmath.282
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimePowerBlock : (∀ p e n : ℕ, p.Prime → Odd p → 0 < e →
  (p - 1) * p ^ e ≤ n → n < p ^ (e + 1) →
  let L := (Finset.Icc 1 n).lcm (fun i => i)
  let a := ∑ i ∈ Finset.Icc 1 n, L / i
  p ∣ Nat.gcd a L) := by
  intro p e n hp hodd he hlow hhigh
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hpow : p ^ e ≤ n := by
    calc
      p ^ e = 1 * p ^ e := (one_mul _).symm
      _ ≤ (p - 1) * p ^ e := Nat.mul_le_mul_right _ hp1
      _ ≤ n := hlow
  have hpn : p ≤ n := by
    have hpe : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    exact (by simpa only [pow_one] using hpe.trans hpow)
  have hlog : Nat.log p n = e := Nat.log_eq_of_pow_le_of_lt_pow hpow hhigh
  have hk : n / p ^ e = p - 1 := by
    apply Nat.div_eq_of_lt_le hlow
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
    simpa only [pow_succ, Nat.mul_comm (p ^ e)] using hhigh
  have hcriterion := Conjectures.EmberEdisonNumberTheory.OeisErdos291SteinerbergerCriterion n p hp hpn
  dsimp only at hcriterion ⊢
  rw [hlog, hk] at hcriterion
  exact hcriterion.mpr (Conjectures.EmberEdisonNumberTheory.OeisErdos291OddHarmonicNumerator p hp hodd)
