import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Original contributions by Elliot Glazer and contributors.
https://github.com/elliotglazer/ternary-goldbach
Source GoldbachLean.Saouter1998.Paper (7effd3eb211cae9ad064daa1ce4cdd6d5db11ba9).
Adapted for Goldbach Proofs.
-/

namespace GoldbachLean.Saouter1998.Paper

def N (k : ℕ) : ℕ := 5 * 2 ^ 23 * k + 12582913

def Nprinted (k : ℕ) : ℕ := 5 * 2 ^ 23 * k + 1258213

theorem N_form (k : ℕ) : N k = 2 ^ 22 * (10 * k + 3) + 1 := by
  unfold N; ring

theorem N_R_odd (k : ℕ) : (10 * k + 3) % 2 = 1 := by omega

theorem N_mod_ten (k : ℕ) : N k % 10 = 3 := by
  unfold N; omega

theorem N_three : N 3 = 138412033 ∧ 138412033 = 33 * 2 ^ 22 + 1 := by
  norm_num [N]

theorem printed_three_ne : Nprinted 3 = 127087333 ∧ Nprinted 3 ≠ 138412033 := by
  norm_num [Nprinted]

theorem printed_not_form (k : ℕ) : Nprinted k % 2 ^ 22 ≠ 1 := by
  unfold Nprinted; omega

theorem printed_gap (k : ℕ) : N k = Nprinted k + 11324700 := by
  unfold N Nprinted; omega

theorem last_prime_form :
    N 2384185796007 = 100000000209366024193 ∧
      100000000209366024193 = 2 ^ 22 * 23841857960073 + 1 ∧ 23841857960073 % 2 = 1 ∧
      10 ^ 20 < 100000000209366024193 ∧ 100000000209366024193 < 2 * (2 ^ 22) ^ 3 := by
  norm_num [N]

theorem nominal_step :
    95360 * 2 ^ 22 < 4 * 10 ^ 11 ∧ 4 * 10 ^ 11 ≤ (95360 + 10) * 2 ^ 22 ∧ 95360 % 10 = 0 := by
  norm_num

theorem nominal_step_largest (m : ℕ) (h : 10 * 2 ^ 22 * m < 4 * 10 ^ 11) :
    10 * 2 ^ 22 * m ≤ 95360 * 2 ^ 22 := by
  omega

theorem rung_count : 10 ^ 20 / (4 * 10 ^ 11) = 250 * 10 ^ 6 := by norm_num

theorem cube_bound : (10 : ℕ) ^ 20 < 2 * (2 ^ 22) ^ 3 := by norm_num

theorem lemma2 (p : ℕ) [hp : Fact p.Prime] (h : p % 10 = 3) :
    (5 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have hp2 : p ≠ 2 := by intro h2; subst h2; norm_num at h
  have h5 : (5 : ℕ) ≠ p := by intro h5; subst h5; norm_num at h
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hdiv : (p - 1) / 2 = p / 2 := by omega
  have hne : ((5 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have : (p : ℤ) ∣ 5 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd 5 p).mp h0
      exact this
    have h' : p ∣ 5 := by exact_mod_cast this
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h' with h1 | h1
    · exact hp.out.one_lt.ne' h1
    · exact h5 h1.symm
  have hrec : legendreSym p 5 = legendreSym 5 p := by
    have := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
    exact_mod_cast this
  have hmod : legendreSym 5 (p : ℤ) = legendreSym 5 3 := by
    rw [legendreSym.mod 5 (p : ℤ)]
    congr 1
    omega
  have h53 : legendreSym 5 3 = -1 := by
    norm_num
  have heul := legendreSym.eq_pow p (5 : ℤ)
  rw [hrec, hmod, h53] at heul
  rw [hdiv]
  have : ((5 : ℤ) : ZMod p) = (5 : ZMod p) := by push_cast; rfl
  rw [this] at heul
  rw [← heul]
  push_cast
  rfl

def Theorem2 : Prop :=
  ∀ R : ℕ, R % 2 = 1 → 2 ^ 22 * R + 1 < 10 ^ 20 → (2 ^ 22 * R + 1) % 10 = 3 →
    (5 : ZMod (2 ^ 22 * R + 1)) ^ ((2 ^ 22 * R) / 2) = -1 →
      ((2 ^ 22 * R + 1).Prime ↔
        (R / (2 * 2 ^ 22) = 0 ∨
          ¬ IsSquare ((R % (2 * 2 ^ 22) : ℤ) ^ 2 - 8 * (R / (2 * 2 ^ 22) : ℤ))))

end GoldbachLean.Saouter1998.Paper
