import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.CubicFirstMoment
noncomputable section
open Filter Topology

def rationalProgressionPrimes (a : ℕ) (X : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊X⌋₊).filter (fun p => p % 3 = a)

def rationalProgressionCount (a : ℕ) (X : ℝ) : ℝ :=
  (rationalProgressionPrimes a X).card

lemma sqrt_log_div_tendsto_zero :
    Tendsto (fun X : ℝ => 2 * Real.sqrt X * Real.log X / X) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero).const_mul 2
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  rw [← Real.sqrt_eq_rpow]
  have hs := ne_of_gt (Real.sqrt_pos.mpr hX)
  calc
    2 * (Real.log X / Real.sqrt X) =
        2 * Real.sqrt X * Real.log X / (Real.sqrt X ^ 2) := by field_simp
    _ = _ := by rw [Real.sq_sqrt hX.le]

theorem rationalProgressionCount_one_limit :
    Tendsto (fun X => rationalProgressionCount 1 X * Real.log X / X)
      atTop (𝓝 (1/2 : ℝ)) := by
  have h := Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := 3) (a := 1) (by decide)
  simp only [show Nat.totient 3 = 2 by decide, Nat.cast_ofNat, inv_eq_one_div] at h
  refine h.congr ?_
  intro X
  have hset : (Finset.Ioc (0 : ℕ) ⌊X⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 3]) =
      rationalProgressionPrimes 1 X := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨hpIoc, hprime, hmod⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp hpIoc).2, hprime⟩, hmod⟩
    · intro hp
      obtain ⟨hpLE, hmod⟩ := Finset.mem_filter.mp hp
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpLE
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hprime.pos, hle⟩, hprime, hmod⟩
  rw [hset] <;> rfl

end
end OAI.CubicFirstMoment
