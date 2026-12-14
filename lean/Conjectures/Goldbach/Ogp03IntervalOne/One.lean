import Conjectures.Goldbach.Ogp03IntervalOne.Funds
import Conjectures.Goldbach.Ogp03IntervalOne.OneFinite
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Double.One.
Both signs are uniform in the smooth weight.
-/

open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace Ogp
open ASingle.TI (Lg masked_hit cutoff epsD)
/-- The estimate only needs one of the required prime pools. -/
theorem typeOneFalse : Ogp.TypeOne false := by
  intro ε B A he he1 hB hA k hk
  unfold Ogp.Test
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Ogp.funded he he1 hB (show 0 < A+B by positivity), eventually_ge_atTop 16,
    ht.eventually_ge_atTop 1] with H hfund hH hl
  intro ρ X h hv F σ hf hc J hJ Avoid hAvoid hd
  obtain ⟨b, hsave, hp⟩ := hfund X h hv
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hJ
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  have hcop : ∀ v, masked ε H F J Avoid v ≠ 0 → v.Coprime h := by
    intro v hne
    apply hc v
    intro hz
    simp [masked, hz] at hne
  have hi := masked_hit he he1 hH hf hsub hAvoid hd hj
  have hsq := Bwd.finite_bound b (poolH ε H j) (hp j (mem_range.mp (hsub hj))) _ σ _ hi hcop
  have hL : 0 < Real.log H := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hr : (0:ℝ) < cutoff (A+B) H := by exact_mod_cast b.r
  have hsave' : 1000 * Lg X ^ 257 * ((Real.log H)^A)^2 ≤ (cutoff (A+B) H : ℝ) := by
    refine le_trans ?_ hsave
    have hLg : 0 ≤ Lg X := by
      have := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast b.x)
      unfold Lg
      positivity
    have hh := Real.rpow_le_rpow_of_exponent_le hl (show A ≤ A+B by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine hsq.trans ?_
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hr (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hsave' (sq_nonneg (X:ℝ)))

/-- The estimate only needs one of the required prime pools. -/
theorem typeOneTrue : Ogp.TypeOne true := by
  intro ε B A he he1 hB hA k hk
  unfold Ogp.Test
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Ogp.funded he he1 hB (show 0 < A+B by positivity), eventually_ge_atTop 16,
    ht.eventually_ge_atTop 1] with H hfund hH hl
  intro ρ X h hv F σ hf hc J hJ Avoid hAvoid hd
  obtain ⟨b, hsave, hp⟩ := hfund X h hv
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hJ
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  have hcop : ∀ v, masked ε H F J Avoid v ≠ 0 → v.Coprime h := by
    intro v hne
    apply hc v
    intro hz
    simp [masked, hz] at hne
  have hi := masked_hit he he1 hH hf hsub hAvoid hd hj
  have hR : h ≤ cutoff (A+B) H := Nat.le_floor
    (hv.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hl (by unfold epsD; linarith)))
  have hsq := ADouble.TI.finite_bound b hR (poolH ε H j) (hp j (mem_range.mp (hsub hj))) _ σ _ hi hcop
  have hL : 0 < Real.log H := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hr : (0:ℝ) < cutoff (A+B) H := by exact_mod_cast b.r
  have hsave' : 1000 * Lg X ^ 257 * ((Real.log H)^A)^2 ≤ (cutoff (A+B) H : ℝ) := by
    refine le_trans ?_ hsave
    have hLg : 0 ≤ Lg X := by
      have := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast b.x)
      unfold Lg
      positivity
    have hh := Real.rpow_le_rpow_of_exponent_le hl (show A ≤ A+B by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine hsq.trans ?_
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hr (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hsave' (sq_nonneg (X:ℝ)))

theorem typeOne (pos : Bool) : TypeOne pos := by
  cases pos
  · exact typeOneFalse
  · exact typeOneTrue
end Ogp
end
