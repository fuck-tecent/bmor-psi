import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean
-/

namespace SieveParity

theorem ag_ceiling_hyperelliptic {g : ℕ} (hg : 1 ≤ g) :
    6 * (2 * g ^ 2 + 3 * g) ≤ 5 * (4 * g ^ 2 + 2 * g) := by
  have h1 : 1 ≤ g ^ 2 := by nlinarith only [hg]
  nlinarith only [hg, h1]

/-- Universal algebraic-geometry family-to-conductor ceiling for degree `d ≥ 3`
Artin polynomials: `(d² + d - 2) / (2d² - 2d) ≤ 5/6 < 1` (equality iff `d = 3`). -/
theorem ag_ceiling_artin {d : ℕ} (hd : 3 ≤ d) :
    6 * (d ^ 2 + d - 2) ≤ 5 * (2 * d ^ 2 - 2 * d) := by
  have h1 : 2 ≤ d ^ 2 + d := by nlinarith only [hd]
  have h2 : 2 * d ≤ 2 * d ^ 2 := by nlinarith only [hd]
  zify [h1, h2]
  nlinarith only [hd]

/-- Universal algebraic-geometry family-to-conductor ceiling for smooth projective
hypersurfaces of degree `d ≥ 3` in `ℙᵐ` (`m ≥ 2`):
`C(m + d, m) / ((m + 1)(d - 1)^m) ≤ 5/6 < 1` (equality iff `m = 2, d = 3`). -/
theorem ag_ceiling_hypersurface {m d : ℕ} (hm : 2 ≤ m) (hd : 3 ≤ d) :
    6 * Nat.choose (m + d) m ≤ 5 * ((m + 1) * (d - 1) ^ m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hch : 2 * Nat.choose (2 + d) 2 = (d + 2) * (d + 1) := by
      rw [Nat.choose_two_right]
      have hsub : 2 + d - 1 = d + 1 := by omega
      rw [hsub]
      have hdiv : 2 ∣ (2 + d) * (d + 1) := by
        rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      have := Nat.mul_div_cancel' hdiv
      linarith
    have hsub : 1 ≤ d := by omega
    have hpow : (d - 1) ^ 2 = (d - 1) * (d - 1) := sq (d - 1)
    zify [hsub] at hch hpow ⊢
    nlinarith only [hd, hch, hpow]
  | succ k hk ih =>
    -- Use choose(k + 1 + d, k + 1) * (k + 1) = choose(k + d, k) * (k + 1 + d)
    have hstep : Nat.choose (k + 1 + d) (k + 1) * (k + 1) =
        Nat.choose (k + d) k * (k + 1 + d) := by
      have h2 := Nat.add_one_mul_choose_eq (k + d) k
      have hrew : k + d + 1 = k + 1 + d := by omega
      rw [hrew] at h2
      linarith
    -- Compare (k + 1 + d) ≤ (k + 2) * (d - 1) for k ≥ 2, d ≥ 3
    have hratio : k + 1 + d ≤ (k + 2) * (d - 1) := by
      have hsub : 1 ≤ d := by omega
      zify [hsub]
      nlinarith only [hk, hd]
    have hmul : 6 * Nat.choose (k + 1 + d) (k + 1) * (k + 1) ≤
        5 * ((k + 2) * (d - 1) ^ (k + 1)) * (k + 1) := by
      calc
        6 * Nat.choose (k + 1 + d) (k + 1) * (k + 1)
            = 6 * (Nat.choose (k + 1 + d) (k + 1) * (k + 1)) := by ring
        _ = (6 * Nat.choose (k + d) k) * (k + 1 + d) := by rw [hstep]; ring
        _ ≤ (5 * ((k + 1) * (d - 1) ^ k)) * ((k + 2) * (d - 1)) :=
              Nat.mul_le_mul ih hratio
        _ = 5 * ((k + 2) * (d - 1) ^ (k + 1)) * (k + 1) := by
              rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < k + 1)

end SieveParity
