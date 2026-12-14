import Conjectures.Goldbach.Anon03Single.AsIFundQ
import Conjectures.Goldbach.Anon03Single.AsIFundPool
import Conjectures.Goldbach.Anon03Single.AsIRoughD
import Conjectures.Goldbach.Ogp03IntervalOne.Geom
import Conjectures.Goldbach.Ogp03IntervalOne.Rough
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsIFunded.
Raise the cutoff for the smooth part.
-/

/-!
The two analytic estimates are applied with exponents D and 2D.
Passing from the real power to its floor preserves both upper bounds.
The zero location implication is as in CuTypicalCore.lean, Goldbach-Proofs
contributors, Apache-2.0.
-/

open Filter Finset ChowlaPoolTypeI
open scoped Classical
noncomputable section
open ASingle.TI
namespace Ogp

lemma funded {ε B A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hA : 0 < A) :
  ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
    Funds X h (bigZ ε H) (Cut ε H) (Wall X) (cutoff A H) (topQ ε H X) ∧
    1000 * Lg X ^ 257 * ((Real.log H)^A)^2 ≤ (cutoff A H : ℝ) ∧
    ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p.Prime ∧ p.Coprime h ∧ cutoff A H < p ∧ p ≤ bigZ ε H := by
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun Q _ χ z _ hpos hlt hzero =>
    (New.zeros_on_line New.grh Q χ z hpos hlt hzero).le
  have hD : 0 < epsD A := by unfold epsD; positivity
  have h2D : 0 < 2 * epsD A := by positivity
  filter_upwards [big_lower he he1,geom he he1 hB hA, fund_pool he he1 hB hA, smooth_tail he he1 hD,
    roughD_decay hGRH he he1 h2D] with H ⟨_,hl,_⟩ hg hp ht hr X h hv
  obtain ⟨hx,hs,hw,hzq,hsx,hwx,hqx,hsmall,hgrow⟩ := hg X h hv
  obtain ⟨hR,hRz,hhz,hcost,hpool⟩ := hp X h hv
  obtain ⟨hh,_,_,hxlo,hxH⟩ := hv
  have hL : 0 ≤ Real.log (H:ℝ) := Real.log_nonneg (by exact_mod_cast hx.trans hxH)
  have hRpos : 0 < (cutoff A H:ℝ) := Nat.cast_pos.mpr hR
  have hcut : (cutoff A H:ℝ) ≤ (Real.log H)^(epsD A) :=
    Nat.floor_le (Real.rpow_nonneg hL _)
  refine ⟨⟨hx,hh,hR,hRz.trans hl,hzq,hs,hw,hsx,hwx,hqx,le_rfl,hsmall,hgrow,?_,?_⟩,hcost,?_⟩
  · exact (ht X).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg X) hRpos hcut)
  · have hc := hr X h hh (hhz.trans hl) hxlo hxH
    rw [mul_comm (2:ℝ) (epsD A),Real.rpow_mul hL,Real.rpow_two] at hc
    exact hc.trans (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hRpos)
      (pow_le_pow_left₀ hRpos.le hcut 2))

  · intro j hj p hp
    obtain ⟨h1,h2,h3,h4⟩ := hpool j hj p hp
    exact ⟨h1,h2,h3,h4.trans hl⟩

end Ogp
end
