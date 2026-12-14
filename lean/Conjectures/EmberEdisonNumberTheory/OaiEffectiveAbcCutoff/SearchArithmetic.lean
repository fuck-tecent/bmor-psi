import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.EffectiveStatement
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part099ProbesMain

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Search.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective

variable {p q : ℕ} {t : RawTriple}

 

theorem rat_pos_num_den (δ : ℚ) (hδ : 0 < δ) :
    0 < δ.num.natAbs ∧ 0 < δ.den ∧ (δ : ℝ) = (δ.num.natAbs : ℝ) / δ.den := by
  have h := Rat.num_pos.mpr hδ
  refine ⟨Int.natAbs_pos.mpr h.ne', δ.den_pos, ?_⟩
  rw [Rat.cast_def, ← Int.cast_natCast δ.num.natAbs, Int.natAbs_of_nonneg h.le]

private lemma ceil_div_eq (n : ℕ) (hp : 0 < p) :
    ⌈(n : ℝ) / p⌉₊ = (n + p - 1) / p := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀' (by positivity), ← Nat.cast_mul, Nat.cast_le,
    ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hp]

 
theorem threshold_eq (hp : 0 < p) (hq : 0 < q) :
    threshold p q = cutoff ((p : ℝ) / q) := by
  have h : 64000 / eta ((p : ℝ) / q) = ((64000 * (q + 2 * p) : ℕ) : ℝ) / p := by
    unfold eta
    push_cast
    field_simp
  simp only [cutoff, heightThreshold, digitCount, wittLength, h, ceil_div_eq _ hp, threshold]

 

lemma den_pos (p q : ℕ) (t : RawTriple) : 0 < (powerCode p q t).2 :=
  pow_pos (ABC.Rational.Probes.radical_pos _) _

lemma pow_ratio (p : ℕ) (hq : 0 < q) (t : RawTriple) :
    ratio ((p : ℝ) / q) t ^ q =
      ((powerCode p q t).1 : ℝ) / (powerCode p q t).2 := by
  have h : (1 + (p : ℝ) / q) * q = ((p + q : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    field_simp
    ring
  simp only [ratio, powerCode, div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    h, Real.rpow_natCast, Nat.cast_pow]

private lemma ratio_nonneg (δ : ℝ) (t : RawTriple) : 0 ≤ ratio δ t :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

 
theorem compareLE_iff (p : ℕ) (hq : 0 < q) (t u : RawTriple) :
    compareLE p q t u = true ↔ ratio ((p : ℝ) / q) t ≤ ratio ((p : ℝ) / q) u := by
  have hden (v : RawTriple) : 0 < ((powerCode p q v).2 : ℝ) :=
    Nat.cast_pos.mpr (den_pos p q v)
  rw [← pow_le_pow_iff_left₀ (ratio_nonneg _ _) (ratio_nonneg _ _) hq.ne',
    pow_ratio _ hq, pow_ratio _ hq, div_le_div_iff₀ (hden _) (hden _),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  exact decide_eq_true_iff

end OAI.NumberTheory.ABC.Effective
