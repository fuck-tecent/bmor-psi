import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Original contributions by Elliot Glazer and contributors.
https://github.com/elliotglazer/ternary-goldbach
Source GoldbachLean.Saouter1998.ModPow (7effd3eb211cae9ad064daa1ce4cdd6d5db11ba9).
Adapted for Goldbach Proofs.
-/

namespace GoldbachLean.Saouter1998.ModPow

def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m else
      let h := pm fuel a (e / 2) m
      if e % 2 = 1 then h * h % m * a % m else h * h % m

theorem pm_cast : ∀ fuel a e m, e < 2 ^ fuel → ((pm fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero => intro a e m he; simp at he; subst he; simp [pm]
  | succ k ih =>
    intro a e m he
    simp only [pm]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hlt : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
      have IH := ih a (e / 2) m hlt
      have he2 : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1]
        simp only [Nat.cast_mul, ZMod.natCast_mod, IH]
        conv_rhs => rw [he2, h1, pow_add, pow_mul, pow_one]
        ring
      · rw [if_neg h1]
        have h1' : e % 2 = 0 := by omega
        simp only [Nat.cast_mul, ZMod.natCast_mod, IH]
        conv_rhs => rw [he2, h1', add_zero, pow_mul]
        ring

theorem castHom_neg_one {N p : ℕ} (h : p ∣ N) : ZMod.castHom h (ZMod p) (-1) = -1 := by
  simp only [map_neg, map_one]

end GoldbachLean.Saouter1998.ModPow
