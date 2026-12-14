import Conjectures.Goldbach.Anon03Single.AsIFinite
import Conjectures.Goldbach.Anon03Single.AsIFunded

open Finset Filter ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace ASingle.TI

/-- The estimate only needs one of the required prime pools. -/
theorem typeOne : TypeOne := by
  intro ε B A he he1 hB hA k hk
  unfold Test
  filter_upwards [funded he he1 hB hA, eventually_ge_atTop 16] with H hfund hH
  intro X h hv F σ hf hc J hJ Avoid hAvoid hd
  obtain ⟨b, hsave, hp⟩ := hfund X h hv
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hJ
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  have hcop : ∀ v, masked ε H F J Avoid v ≠ 0 → v.Coprime h := by
    intro v hne
    apply hc v
    intro hz
    simp [masked, hz] at hne
  have hi := masked_hit he he1 hH hf hsub hAvoid hd hj
  have hsq := finite_bound b (poolH ε H j) (hp j (mem_range.mp (hsub hj))) _ σ _ hi hcop
  have hL : 0 < Real.log H := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hr : (0:ℝ) < cutoff A H := by exact_mod_cast b.r
  apply le_of_sq_le_sq _ (by positivity)
  refine hsq.trans ?_
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hr (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hsave (sq_nonneg (X:ℝ)))

end ASingle.TI
