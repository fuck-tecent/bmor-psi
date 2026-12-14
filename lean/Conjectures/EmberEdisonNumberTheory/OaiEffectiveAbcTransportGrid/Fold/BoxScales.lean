import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part092ExpansionMain
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Bounds
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part100Reduction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/BoxScales.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC.Transport

structure Plan (p : Params) where
  start : ℝ
  hub : ℝ
  far : ℝ
  pad : ℝ
  grid_hub : ∃ j, hub = Expansion.level p.s start j
  grid_far : ∃ j, far = Expansion.level p.s hub j
  grid_pad : ∃ j, pad = Expansion.level p.s hub j
  bounds :
    start = 512 * (p.s : ℝ) ^ 196 ∧
    (p.s : ℝ) ^ 214 ≤ hub ∧ hub ≤ 2 * (p.s : ℝ) ^ 214 ∧
    10 * p.H / p.k ≤ far ∧ far ≤ 2 * (10 * p.H / p.k) ∧
    p.X ^ 100 ≤ pad ∧ pad ≤ 2 * p.X ^ 100

theorem plan (p : Params) : Nonempty (Plan p) := by
  have hs : (512 : ℝ) ≤ p.s := (by norm_num : (512 : ℝ) ≤ 10 ^ 10).trans p.s_lo
  have hsPower : (p.s : ℝ) ^ 18 ≥ 512 :=
    hs.trans (le_self_pow₀ p.one_le_s (by decide))
  have hStart : 512 * (p.s : ℝ) ^ 196 ≤ (p.s : ℝ) ^ 214 := by
    calc
      512 * (p.s : ℝ) ^ 196 ≤ (p.s : ℝ) ^ 18 * (p.s : ℝ) ^ 196 :=
        mul_le_mul_of_nonneg_right hsPower (by positivity)
      _ = (p.s : ℝ) ^ 214 := by rw [← pow_add]
  obtain ⟨B, gB, Blo, Bhi⟩ := ABC.Assembly.exists_grid_scale
    (u := 512 * (p.s : ℝ) ^ 196) (x := (p.s : ℝ) ^ 214)
    p.one_le_s (by have := p.s_pos; positivity) hStart
  have hB : 0 < B := (pow_pos p.s_pos _).trans_le Blo
  have hsK : (p.s : ℝ) ^ 214 ≤ p.k :=
    (pow_le_pow_right₀ p.one_le_s (by decide : 214 ≤ 300)).trans p.s_pow
  have hKX : (p.k : ℝ) ^ 2 ≤ p.X :=
    (pow_le_pow_right₀ p.one_le_k (by decide : 2 ≤ 10000)).trans p.k_pow_le
  have hBK : B ≤ 2 * (p.k : ℝ) := Bhi.trans (mul_le_mul_of_nonneg_left hsK (by norm_num))
  have hFar : B ≤ 10 * p.H / p.k := by
    apply (le_div_iff₀ p.k_pos).mpr
    calc
      B * (p.k : ℝ) ≤ (2 * (p.k : ℝ)) * (p.k : ℝ) := mul_le_mul_of_nonneg_right hBK p.k_pos.le
      _ = 2 * (p.k : ℝ) ^ 2 := by ring
      _ ≤ 2 * p.H := mul_le_mul_of_nonneg_left (hKX.trans p.X_le_H) (by norm_num)
      _ ≤ 10 * p.H := by linarith [p.H_pos]
  have hk2 : (2 : ℝ) ≤ p.k := ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans p.s_lo).trans p.s_le_k
  have hPad : B ≤ p.X ^ 100 := by
    calc
      B ≤ 2 * (p.k : ℝ) := hBK
      _ ≤ (p.k : ℝ) ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hk2 p.k_pos.le
      _ ≤ p.X := hKX
      _ ≤ p.X ^ 100 := le_self_pow₀ p.one_le_X (by decide)
  obtain ⟨F, gF, Flo, Fhi⟩ := ABC.Assembly.exists_grid_scale (x := 10 * p.H / p.k)
    p.one_le_s hB hFar
  obtain ⟨L, gL, Llo, Lhi⟩ := ABC.Assembly.exists_grid_scale (x := p.X ^ 100)
    p.one_le_s hB hPad
  exact ⟨⟨_, B, F, L, gB, gF, gL, rfl, Blo, Bhi, Flo, Fhi, Llo, Lhi⟩⟩

end OAI.NumberTheory.ABC.Effective.Fold
