import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix.Goldbach.TwistedMangoldtReal

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

open Finset FrontierTwist

theorem Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix :
    (∃ K : ℝ, 0 < K ∧ Goldbach.DSBox.TwistBound K) := by
  let K : ℝ := 72 * primTwistedConst + 1
  have hK : 0 < K := by dsimp [K]; linarith only [primTwistedConst_pos]
  refine ⟨K + 2, by linarith only [hK], ?_⟩
  unfold Goldbach.DSBox.TwistBound
  intro q _ χ τ u hu
  have hcond : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc₀ : (0 : ℝ) < χ.conductor := Nat.cast_pos.mpr (NeZero.pos χ.conductor)
  have hcq : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hu₀ : 0 < u := by linarith only [hu]
  have hτ₀ : 0 < |τ| + 2 := by linarith only [abs_nonneg τ]
  have hL'₀ : 0 ≤ Real.log (2 * χ.conductor * u * (|τ| + 2)) :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_bigLog (N := χ.conductor) (τ := τ) hu)
  have hLL : Real.log (2 * χ.conductor * u * (|τ| + 2)) ≤
      Real.log (2 * q * u * (|τ| + 2)) := by
    apply Real.log_le_log (mul_pos (mul_pos (mul_pos (by norm_num) hc₀) hu₀) hτ₀)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcq (by norm_num)) hu₀.le) hτ₀.le
  have hs : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr (by linarith only [hu])
  have h' := real_primitive χ.primitiveCharacter χ.primitiveCharacter_isPrimitive τ u hu
  have herr := tw_sub_primitive_le χ τ ⌊u⌋₊
  have he := natLog_mul_log_le (q := q) τ hu
  have hone := primitiveCharacter_eq_one_iff χ
  have hbound : ‖(∑ n ∈ Icc 1 ⌊u⌋₊, tw χ τ n) -
        (if χ = 1 then (u : ℂ) ^ (1 - τ * Complex.I) / (1 - τ * Complex.I) else 0)‖ ≤
      (K + 2) * Real.sqrt u * Real.log (2 * q * u * (|τ| + 2)) ^ 2 := by
    by_cases hp : χ = 1
    · rw [if_pos hp]
      rw [if_pos (hone.mpr hp)] at h'
      exact final_combine (K := K) h' herr he hs hK hL'₀ hLL
    · rw [if_neg hp]
      rw [if_neg (fun h => hp (hone.mp h))] at h'
      exact final_combine (K := K) h' herr he hs hK hL'₀ hLL
  simpa only [tw, neg_mul] using hbound
