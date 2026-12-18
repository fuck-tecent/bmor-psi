import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.Real.Lemmas
import Conjectures.ArxivProblems.KrzyzCoefficients.Part24

/-
Mira and contributors, Krzyz coefficient conjecture.
https://github.com/Mira-Cult/math/tree/7f4b795ce07c9d5318fa052b767281559d46b321/notes/analysis/krzyz/lean

MIT License

Copyright (c) 2026 Mira and the respective contributors

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the 'Software'), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

/- Original module Krzyz.ReduceGap. -/
section SourceReduceGap

/-! # Reducing interval comparison to a short right side in the model gap

A simultaneous translation or reflection of the interval and evaluation point
preserves the average of symmetric data. We transport a negative minimum of the
comparison function to the first half-period, rule out the edge of the patch by
continuity, and reflect once more if the short side is on the left.
-/

open Set Filter Topology MeasureTheory Real
section
noncomputable section
namespace Krzyz.Average

variable {F ψ : ℝ → ℝ} {l r x c : ℝ}

/-- Translating both the slit and the observation point by a period preserves
the average, including its prescribed values off the slit. -/
theorem H_add_period (hp : Function.Periodic F c) (l r x : ℝ) :
    H (l + c) (r + c) F (x + c) = H l r F x := by
  have hi : x + c ∈ Ioo (l + c) (r + c) ↔ x ∈ Ioo l r := by simp
  have ho : (fun t => t + c) ⁻¹' outside (l + c) (r + c) = outside l r := by
    ext t
    simp [outside]
  simp only [H, hi, hp x]
  split
  · rw [← (measurePreserving_add_right volume c).setIntegral_preimage_emb
        (MeasurableEquiv.addRight c).measurableEmbedding, ho]
    simp only [density, W, S, add_sub_add_right_eq_sub, hp _]
  · rfl

private theorem density_neg (l r x t : ℝ) :
    density (-r) (-l) (-x) (-t) = density l r x t := by
  unfold density W S
  rw [show (-x - -r) * (-l - -x) = (x - l) * (r - x) by ring,
    show (-t - -r) * (-t - -l) = (t - l) * (t - r) by ring,
    show -x - -t = -(x - t) by ring, abs_neg]

/-- Reflection through zero preserves interval averages of even data. -/
theorem H_neg (he : Function.Even F) (l r x : ℝ) :
    H (-r) (-l) F (-x) = H l r F x := by
  have hi : -x ∈ Ioo (-r) (-l) ↔ x ∈ Ioo l r := by simp [and_comm]
  have ho : Neg.neg ⁻¹' outside (-r) (-l) = outside l r := by
    ext t
    simp [outside, or_comm]
  simp only [H, hi, he x]
  split
  · rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding, ho]
    simp only [density_neg, he _]
  · rfl

/-- Simultaneous translation by a common period preserves the full comparison
function, hence also every strict comparison. -/
theorem comparison_add_period (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c)
    (l r x : ℝ) :
    F (x + c) + ψ (x + c) - H (l + c) (r + c) F (x + c) =
      F x + ψ x - H l r F x := by
  rw [H_add_period hpF, hpF x, hp x]

/-- Reflection preserves the full comparison function for even data. -/
theorem comparison_neg (heF : Function.Even F) (he : Function.Even ψ) (l r x : ℝ) :
    F (-x) + ψ (-x) - H (-r) (-l) F (-x) = F x + ψ x - H l r F x := by
  rw [H_neg heF, heF x, he x]

private def NegativeMinimum (F ψ : ℝ → ℝ) (l r x : ℝ) : Prop :=
  x ∈ Ioo l r ∧ F x + ψ x - H l r F x < 0 ∧
    IsLocalMin (fun y => F y + ψ y - H l r F y) x

private theorem NegativeMinimum.translate (hm : NegativeMinimum F ψ l r x)
    (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c) :
    NegativeMinimum F ψ (l + c) (r + c) (x + c) := by
  obtain ⟨hx, hn, hm⟩ := hm
  refine ⟨by simpa using hx, by rwa [comparison_add_period hpF hp], ?_⟩
  have hc : ContinuousAt (fun y => y - c) (x + c) := by fun_prop
  have ha : IsLocalMin (fun y => F y + ψ y - H l r F y) (x + c - c) := by
    simpa using hm
  apply (ha.comp_continuous (g := fun y => y - c) (b := x + c) hc).congr
  apply Eventually.of_forall
  intro y
  simpa only [Function.comp_apply, sub_add_cancel] using
    (comparison_add_period hpF hp l r (y - c)).symm

private theorem NegativeMinimum.reflect (hm : NegativeMinimum F ψ l r x)
    (heF : Function.Even F) (he : Function.Even ψ) :
    NegativeMinimum F ψ (-r) (-l) (-x) := by
  obtain ⟨hx, hn, hm⟩ := hm
  refine ⟨⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩, by rwa [comparison_neg heF he], ?_⟩
  have hc : ContinuousAt (fun y => -y) (-x) := by fun_prop
  have ha : IsLocalMin (fun y => F y + ψ y - H l r F y) (- -x) := by
    simpa using hm
  apply (ha.comp_continuous hc).congr
  apply Eventually.of_forall
  intro y
  simpa only [Function.comp_apply, neg_neg] using (comparison_neg heF he l r (-y)).symm

private theorem NegativeMinimum.reduce (hm : NegativeMinimum F ψ l r x)
    (hpF : Function.Periodic F (2 * π)) (hp : Function.Periodic ψ (2 * π))
    (heF : Function.Even F) (he : Function.Even ψ) :
    ∃ a b z, z ∈ Icc 0 π ∧ NegativeMinimum F ψ a b z := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos x (-π)
  let c := -(k • (2 * π))
  have hz : x + c ∈ Ioc (-π) π := by
    rw [show -π + 2 * π = π by ring, sub_eq_add_neg] at hk
    exact hk
  have hn := hm.translate (hpF.zsmul k).neg (hp.zsmul k).neg
  rcases le_total 0 (x + c) with h | h
  · exact ⟨l + c, r + c, x + c, ⟨h, hz.2⟩, hn⟩
  · exact ⟨-(r + c), -(l + c), -(x + c), ⟨neg_nonneg.mpr h, by linarith [hz.1]⟩,
      hn.reflect heF he⟩

private theorem zero_in_gap (hψ : ∀ y, 0 ≤ ψ y)
    (hs : ∀ y, 0 < ψ y ↔ ∃ k : ℤ,
      y - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (hx : x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2))) : ψ x = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (hψ x)
  intro hpos
  obtain ⟨k, hk⟩ := (hs x).mp hpos
  rcases le_or_gt k 0 with h | h
  · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast h
    linarith [mul_nonpos_of_nonpos_of_nonneg hk0 two_pi_pos.le, hx.1, hk.2]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right hk1 two_pi_pos.le, hx.2, hk.1]

/-- A negative value on the first half-period cannot lie at the patch boundary:
strict negativity would persist to its left, inside the positive patch. -/
private theorem gap_start_lt
    (hK : Continuous (fun y => F y + ψ y - H l r F y))
    (hs : ∀ y, 0 < ψ y ↔ ∃ k : ℤ,
      y - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (hint : ∀ y, y ∈ Ioo l r → 0 < ψ y → 0 ≤ F y + ψ y - H l r F y)
    (hx : x ∈ Ioo l r) (hx0 : 0 ≤ x) (hn : F x + ψ x - H l r F x < 0) :
    1 + π / 2 < x := by
  by_contra! hle
  have hneg : ∀ᶠ y in 𝓝 x, F y + ψ y - H l r F y < 0 :=
    hK.continuousAt.eventually_lt continuousAt_const hn
  have hlo : -(1 + π / 2) < x := by linarith [pi_pos]
  have he : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo l r ∧ y ∈ Ioo (-(1 + π / 2)) (1 + π / 2) ∧
      F y + ψ y - H l r F y < 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlo), hneg.filter_mono nhdsWithin_le_nhds]
      with y hy hi hj hn'
    exact ⟨hi, ⟨hj, lt_of_lt_of_le hy hle⟩, hn'⟩
  obtain ⟨y, hy, hpatch, hny⟩ := he.exists
  have hp : 0 < ψ y := (hs y).mpr ⟨0, by simpa using hpatch⟩
  exact hny.not_ge (hint y hy hp)

/-- Interval comparison follows from the comparison on the positive patches
and in the open gap with right endpoint less than three tenths away. The
hypotheses on the density, the profile and these two comparisons are explicit. -/
theorem comparison_of_short_right
    (hm : ∀ l r : ℝ, ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : ∀ x, F x = ψ x - cos x) (hc : Continuous ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (he : Function.Even ψ) (hp : Function.Periodic ψ (2 * π))
    (hs : ∀ x, 0 < ψ x ↔ ∃ k : ℤ,
      x - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (h1 : ∀ x, F x ≤ 1)
    (hint : ∀ l r x, x ∈ Ioo l r → 0 < ψ x → 0 ≤ F x + ψ x - H l r F x)
    (hshort : ∀ l r x, x ∈ Ioo l r →
      x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) →
      r < x + 3 / 10 → 0 ≤ F x + ψ x - H l r F x) :
    ∀ l r x, x ∈ Ioo l r → 0 ≤ F x + ψ x - H l r F x := by
  have hFc : Continuous F := by
    rw [show F = fun t => ψ t - cos t from funext hF]
    exact hc.sub continuous_cos
  have hB (t : ℝ) : |F t| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [hF t, hψ t, cos_le_one t], h1 t⟩
  have heF : Function.Even F := by
    intro t
    rw [hF, hF, he t, cos_neg]
  have hpF : Function.Periodic F (2 * π) := by
    intro t
    rw [hF, hF, hp t, cos_add_two_pi]
  intro a b y _
  by_contra! hneg
  obtain ⟨z, hz, hzn, hzm⟩ := exists_negative_min (hm a b) hFc hB hc hψ hneg
  have hmin : NegativeMinimum F ψ a b z := ⟨hz, hzn, hzm⟩
  obtain ⟨l, r, x, hxπ, hx, hn, hmin'⟩ := hmin.reduce hpF hp heF he
  have hK : Continuous (fun t => F t + ψ t - H l r F t) :=
    (hFc.add hc).sub (H_continuous_of_mass (hm l r) hFc hB)
  have hR := gap_start_lt hK hs (hint l r) hx hxπ.1 hn
  have hg : x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) :=
    ⟨hR, by linarith [hxπ.2]⟩
  have hzero : ∀ᶠ t in 𝓝 x, ψ t = 0 := by
    filter_upwards [Ioo_mem_nhds hg.1 hg.2] with t ht
    exact zero_in_gap hψ hs ht
  have hcos : ∀ᶠ t in 𝓝 x, F t = -cos t := by
    filter_upwards [hzero] with t ht
    rw [hF, ht, zero_sub]
  have hd := short_side_of_gap_min (hm l r) hFc hB h1 hx ⟨hR, hxπ.2⟩ hzero hcos hn hmin'
  rcases min_lt_iff.mp hd with hleft | hright
  · -- Reflection about π carries a short left side to a short right side.
    have hi : -x + 2 * π ∈ Ioo (-r + 2 * π) (-l + 2 * π) :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hj : -x + 2 * π ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) :=
      ⟨by linarith [hg.2], by linarith [hg.1]⟩
    have h := hshort _ _ _ hi hj (by linarith)
    rw [comparison_add_period hpF hp, comparison_neg heF he] at h
    exact hn.not_ge h
  · exact hn.not_ge (hshort _ _ _ hx hg (by linarith))

end Krzyz.Average
end
end

end SourceReduceGap

/- Original module Krzyz.StrictGap. -/
section SourceStrictGap

/-! # Equality in the comparison on a periodic family of intervals

Normalize the left endpoint into the half-open period beginning at the left
edge of the model interval. A translated interval either meets the model
interval or lies in the closed gap before the next one.
-/

open Set Real
section
noncomputable section
namespace Krzyz.Average

variable {F ψ : ℝ → ℝ} {l r c R T : ℝ}

/-- Translating by a common period preserves equality throughout an interval. -/
theorem tight_add_period_iff (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c)
    (l r : ℝ) :
    (∀ x ∈ Ioo (l + c) (r + c), F x + ψ x - H (l + c) (r + c) F x = 0) ↔
      ∀ x ∈ Ioo l r, F x + ψ x - H l r F x = 0 := by
  constructor
  · intro h x hx
    have heq := h (x + c) (by simpa using hx)
    rwa [comparison_add_period hpF hp] at heq
  · intro h x hx
    have hy : x - c ∈ Ioo l r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa only [sub_add_cancel] using
      (comparison_add_period hpF hp l r (x - c)).trans (h (x - c) hy)

/-- One translate meets the open central patch or lies in the closed gap.
The endpoints of the gap can coincide with endpoints of the interval. -/
theorem exists_sub_period_patch_or_gap (hT : 0 < T) (hR : 0 < R) (hlr : l < r) :
    ∃ k : ℤ,
      (Ioo (l - (k : ℝ) * T) (r - (k : ℝ) * T) ∩ Ioo (-R) R).Nonempty ∨
        Ioo (l - (k : ℝ) * T) (r - (k : ℝ) * T) ⊆ Icc R (T - R) := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico hT l (-R)
  rw [zsmul_eq_mul] at hk
  rcases lt_or_ge (l - (k : ℝ) * T) R with hleft | hleft
  · refine ⟨k, Or.inl ?_⟩
    rw [Ioo_inter_Ioo, nonempty_Ioo, max_eq_left hk.1]
    exact lt_min (sub_lt_sub_right hlr _) hleft
  rcases le_or_gt (r - (k : ℝ) * T) (T - R) with hright | hright
  · exact ⟨k, Or.inr fun _ hx => ⟨hleft.trans hx.1.le, hx.2.le.trans hright⟩⟩
  -- Crossing the next patch's left edge requires one extra translation.
  refine ⟨k + 1, Or.inl ?_⟩
  rw [Ioo_inter_Ioo, nonempty_Ioo, Int.cast_add, Int.cast_one, add_mul, one_mul]
  rw [max_eq_right (by linarith [hk.2])]
  exact lt_min (by linarith) (by linarith)

/-- The two strict local cases force any interval with equality everywhere
to be an integer translate of the model interval. -/
theorem match_of_tight
    (hpF : Function.Periodic F (2 * π)) (hp : Function.Periodic ψ (2 * π))
    (hint : ∀ a b : ℝ, a < b → (Ioo a b ∩ Ioo (-(1 + π / 2)) (1 + π / 2)).Nonempty →
      (a ≠ -(1 + π / 2) ∨ b ≠ 1 + π / 2) →
      ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x)
    (hgap : ∀ a b : ℝ, a < b → Ioo a b ⊆ Icc (1 + π / 2) (2 * π - (1 + π / 2)) →
      ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x)
    (hlr : l < r) (heq : ∀ x ∈ Ioo l r, F x + ψ x - H l r F x = 0) :
    ∃ k : ℤ, l = -(1 + π / 2) + (k : ℝ) * (2 * π) ∧
      r = 1 + π / 2 + (k : ℝ) * (2 * π) := by
  obtain ⟨k, hk⟩ := exists_sub_period_patch_or_gap two_pi_pos
    (show 0 < 1 + π / 2 by positivity) hlr
  let a := l - (k : ℝ) * (2 * π)
  let b := r - (k : ℝ) * (2 * π)
  have hab : a < b := sub_lt_sub_right hlr _
  have ht : ∀ x ∈ Ioo a b, F x + ψ x - H a b F x = 0 :=
    (tight_add_period_iff (hpF.int_mul k) (hp.int_mul k) a b).mp (by simpa [a, b] using heq)
  have hno : ¬ ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x := by
    rintro ⟨x, hx, hpos⟩
    exact hpos.ne (ht x hx).symm
  rcases hk with hi | hg
  · have he : a = -(1 + π / 2) ∧ b = 1 + π / 2 := by
      by_contra! hne
      apply hno
      apply hint a b hab hi
      tauto
    exact ⟨k, sub_eq_iff_eq_add.mp he.1, sub_eq_iff_eq_add.mp he.2⟩
  · exact (hno (hgap a b hab hg)).elim

end Krzyz.Average
end
end

end SourceStrictGap

/- Original module Krzyz.Comparison. -/
section SourceComparison

/-! # Interval comparison and its equality case

The primitive formula and the tail inequality enter through `Test`. Combining
the signs on the model patch and gap with the reduction of a hypothetical
negative minimum gives (B) on every interval. The strict local signs determine
the intervals with equality everywhere.
-/

open MeasureTheory Real Set
open Krzyz.Profile (R)

section
noncomputable section
namespace Krzyz.Average.Test

variable {F ψ L : ℝ → ℝ} (h : Test F ψ L) {l r x : ℝ}
include h

private theorem of_diff_nonneg (hx : x ∈ Ioo l r)
    (hd : 0 ≤ ∫ t in Ioo l r, diff L l r x t) :
    0 ≤ correction F ψ l r x := by
  rw [h.correction_eq hx]
  exact add_nonneg (add_nonneg (h.psi_sub_central_nonneg x) (h.H_central_nonneg hx))
    (mul_nonneg (div_pos (Regularity.weight_pos hx) pi_pos).le hd)

private theorem of_diff_pos (hx : x ∈ Ioo l r)
    (hd : 0 < ∫ t in Ioo l r, diff L l r x t) :
    0 < correction F ψ l r x := by
  rw [h.correction_eq hx]
  exact add_pos_of_nonneg_of_pos (add_nonneg (h.psi_sub_central_nonneg x) (h.H_central_nonneg hx))
    (mul_pos (div_pos (Regularity.weight_pos hx) pi_pos) hd)

private theorem lower_on_patch (hx : x ∈ Ioo l r) (ha : 0 < ψ x) :
    0 ≤ correction F ψ l r x := by
  obtain ⟨k, hk⟩ := (h.active x).mp ha
  let c := (k : ℝ) * (2 * π)
  have ht : x - c ∈ Ioo (l - c) (r - c) := by simpa using hx
  have ht' := h.of_diff_nonneg ht (h.patch_nonneg ht hk)
  rw [correction, ← comparison_add_period (h.period_F.int_mul k).neg (h.period.int_mul k).neg]
  exact ht'

/-- Comparison (B) at every interior point of every real interval. -/
theorem lower (l r x : ℝ) (hx : x ∈ Ioo l r) : 0 ≤ correction F ψ l r x := by
  refine comparison_of_short_right (fun _ _ _ ht => (primitive_mass ht).2)
    h.eq h.cont h.nonneg h.even h.period h.active h.F_le_one
    (fun _ _ _ ht ha => h.lower_on_patch ht ha) ?_ l r x hx
  intro a b y hy hy' hs
  exact h.of_diff_nonneg hy (h.gap_nonneg (@Test.left _ _ _ h) hy hy' hs)

private theorem strict_on_patch (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R)
    (hne : l ≠ -R ∨ r ≠ R) : 0 < correction F ψ l r x := by
  by_cases ho : l > -R ∨ r < R
  · rw [h.correction_eq hx]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (h.psi_sub_central_nonneg x) (h.H_central_pos hx ho))
      (mul_nonneg (div_pos (Regularity.weight_pos hx) pi_pos).le (h.patch_nonneg hx hx'))
  · have ht : l < -R ∨ R < r := by
      rcases hne with hl | hr
      · exact Or.inl (lt_of_le_of_ne (le_of_not_gt (not_or.mp ho).1) hl)
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt (not_or.mp ho).2) hr.symm)
    exact h.of_diff_pos hx (h.patch_pos hx hx' ht)

/-- If comparison is an equality throughout a nonempty interval, this
interval must be an integer translate of the model interval. -/
theorem tight (hlr : l < r) (he : ∀ x ∈ Ioo l r, correction F ψ l r x = 0) :
    ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π) := by
  refine match_of_tight h.period_F h.period ?_ ?_ hlr he
  · rintro a b _ ⟨y, hy, hy'⟩ hne
    exact ⟨y, hy, h.strict_on_patch hy hy' hne⟩
  · intro a b hab hg
    obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hab
    exact ⟨y, hy, h.of_diff_pos hy (h.gap_pos hy hg)⟩

/-- All translates realize equality, so the interval classification is exact. -/
theorem tight_iff (hlr : l < r) :
    (∀ x ∈ Ioo l r, correction F ψ l r x = 0) ↔
      ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π) := by
  refine ⟨h.tight hlr, ?_⟩
  rintro ⟨k, rfl, rfl⟩
  exact (tight_add_period_iff (h.period_F.int_mul k) (h.period.int_mul k) (-R) R).mpr
    (fun _ hx => h.correction_model hx)

/-- Strictness somewhere on every other nonempty interval. -/
theorem strict_somewhere (hlr : l < r)
    (hne : ¬ ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π)) :
    ∃ x ∈ Ioo l r, 0 < correction F ψ l r x := by
  by_contra! hn
  exact hne (h.tight hlr fun x hx => le_antisymm (hn x hx) (h.lower l r x hx))

end Krzyz.Average.Test
end
end

end SourceComparison

/- Original module Krzyz.Critical. -/
section SourceCritical

/-!
# Exceptional points of the primary boundary derivative

Local isolation, compactness and a common exponent are sufficient
for passage to the boundary on an arbitrary finite interval. No
separation between adjacent intervals is required.
-/

open Set Filter Topology Complex Asymptotics MeasureTheory
open Krzyz.Slit (upper upper_open)
section
noncomputable section
namespace Krzyz.Phase.Graph

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} (g : Graph a n)
    {t : ℝ}

theorem critical_real (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    g.X₀ t = (g.χ.symm t : ℂ) :=
  g.X₀_real (of_not_not fun h => nonreal_deriv_ne_zero a g.hn g.circle h hzero)

theorem critical_order (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    iteratedDeriv 3 (Q a n) (g.X₀ t) ≠ 0 := by
  have h := g.X₀_regular t
  rw [g.critical_real hzero] at h ⊢
  exact iteratedDeriv_three_Q_ne_zero a g.hn g.hN h

theorem isolated (t : ℝ) :
    ∀ᶠ s in 𝓝 t, deriv (Q a n) (g.X₀ s) = 0 → s = t := by
  have ha := (analytic_Q a (g.X₀_regular t)).deriv
  have h := ha.eventually_eq_zero_or_eventually_ne_zero
  rcases h with h | h
  · have hne := g.critical_order h.self_of_nhds
    have he : deriv (Q a n) =ᶠ[𝓝 (g.X₀ t)] fun _ => (0 : ℂ) := h
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq] at hne
    simp at hne
  have he : ∀ᶠ z in 𝓝 (g.X₀ t), z ≠ g.X₀ t → deriv (Q a n) z ≠ 0 :=
    eventually_nhdsWithin_iff.mp h
  filter_upwards [(g.X₀_continuous.tendsto t).eventually he] with s hs
  intro hz
  exact g.X₀_inj (of_not_not fun hn => hs hn hz)

theorem finite_critical (c d : ℝ) :
    {t ∈ uIcc c d | deriv (Q a n) (g.X₀ t) = 0}.Finite := by
  let U (x : ℝ) := {t | deriv (Q a n) (g.X₀ t) = 0 → t = x}
  obtain ⟨s, -, hs⟩ := isCompact_uIcc.elim_nhds_subcover (s := uIcc c d)
    U (fun x _ => g.isolated x)
  refine s.finite_toSet.subset ?_
  intro t ht
  obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp (hs ht.1)
  exact (show t = x from htx ht.2).symm ▸ hx

theorem countable_critical : {t | deriv (Q a n) (g.X₀ t) = 0}.Countable := by
  refine (countable_iUnion fun m : ℕ => (g.finite_critical (-m) m).countable).mono ?_
  intro t ht
  obtain ⟨m, hm⟩ := exists_nat_gt |t|
  exact mem_iUnion.mpr ⟨m, Icc_subset_uIcc (abs_le.mp hm.le), ht⟩

theorem critical_bound {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    deriv X =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖ ^ (-2/3 : ℝ)) := by
  have hb : Endpoint.Branch (Q a n) X (g.X₀ t) (𝓝[upper] (t : ℂ)) := by
    refine ⟨g.X₀_approach hX t, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨(hX.1 z hz).differentiableAt, ?_⟩
    filter_upwards [upper_open.mem_nhds hz] with w hw using (hX.2 w hw).2.1
  have ht : Tendsto id (𝓝[upper] (t : ℂ)) (𝓝[≠] (Q a n (g.X₀ t))) := by
    rw [g.X₀_value]
    apply tendsto_id.mono_right (nhdsWithin_mono _ ?_)
    intro z hz he
    change z = (t : ℂ) at he
    subst z
    simp [upper] at hz
  have hd := (Endpoint.estimates hb ht (analytic_Q a (g.X₀_regular t)) hzero
    (Or.inr (g.critical_order hzero))).2
  rw [g.X₀_value] at hd
  exact hd

theorem integrable_D (c d : ℝ) : IntervalIntegrable g.D volume c d := by
  obtain ⟨X, hX⟩ := primary a g.hn
  have hc : ContinuousOn (deriv X) upper :=
    fun _ hz => (hX.1 _ hz).deriv.continuousAt.continuousWithinAt
  classical
  let S := (g.finite_critical c d).toFinset
  refine (Slit.line_limit_interval (f := g.D) hc S c d ?_ ?_).1
  · intro t ht hn
    exact g.derivative_limit hX fun he =>
      hn ((g.finite_critical c d).mem_toFinset.mpr ⟨ht, he⟩)
  intro t _ h
  exact ⟨-2/3, by norm_num, g.critical_bound hX
    (((g.finite_critical c d).mem_toFinset.mp h).2)⟩

theorem integrable_ρ (c d : ℝ) : IntegrableOn g.ρ (Ioo c d) := by
  have hi := intervalIntegrable_iff.mp (g.integrable_D c d)
  exact hi.re.mono_set (Ioo_subset_Ioc_self.trans Ioc_subset_uIoc)

end Krzyz.Phase.Graph
end
end

end SourceCritical

/- Original module Krzyz.Fold. -/
section SourceFold

/-!
# Integrating translates in the inverse phase argument

In the integration step the real boundary trace attached to
an interval and all its integer translates are paired with one periodic
test function. Absolute integrability on the line suffices for folding the
series onto a period. The period may include either, both or neither endpoint.
The last step uses (3) and (5) as hypotheses.
-/

open Set MeasureTheory
open scoped BigOperators ENNReal

section
noncomputable section
namespace Krzyz.Period

section Translates

variable {T c : ℝ} {s : Set ℝ}

/-- The integral of all absolute translates on one period is exactly
the whole-line integral. The cells are disjoint up to their endpoints. -/
theorem tsum_lintegral_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (f : ℝ → ℝ≥0∞) :
    (∑' k : ℤ, ∫⁻ x in s, f (x - k • T)) = ∫⁻ x, f x := by
  let e : ℤ ≃ AddSubgroup.zmultiples T :=
    Equiv.ofInjective (fun k : ℤ => k • T) (zsmul_left_strictMono hT).injective
  rw [Measure.restrict_congr_set hs, (isAddFundamentalDomain_Ioc hT c volume).lintegral_eq_tsum' f,
    ← e.tsum_eq]
  apply tsum_congr
  intro k
  change (∫⁻ x in Ioc c (c + T), f (x - k • T)) =
    ∫⁻ x in Ioc c (c + T), f (-(k • T) + x)
  simp_rw [sub_eq_add_neg, add_comm _ (-(k • T))]

variable {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}

/-- Unfold a sum of integrals of translates to the whole line. -/
theorem tsum_integral_translates [NormedSpace ℝ E] (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    (∑' k : ℤ, ∫ x in s, h (x - k • T)) = ∫ x, h x := by
  let e : ℤ ≃ AddSubgroup.zmultiples T :=
    Equiv.ofInjective (fun k : ℤ => k • T) (zsmul_left_strictMono hT).injective
  rw [Measure.restrict_congr_set hs, (isAddFundamentalDomain_Ioc hT c volume).integral_eq_tsum' h hh,
    ← e.tsum_eq]
  apply tsum_congr
  intro k
  change (∫ x in Ioc c (c + T), h (x - k • T)) =
    ∫ x in Ioc c (c + T), h (-(k • T) + x)
  simp_rw [sub_eq_add_neg, add_comm _ (-(k • T))]

private lemma measurable_translate (hh : Integrable h) (k : ℤ) :
    AEStronglyMeasurable (fun x => h (x - k • T)) (volume.restrict s) :=
  ((measurePreserving_sub_right volume (k • T)).integrable_comp_of_integrable hh
    |>.integrableOn (s := s)).aestronglyMeasurable

/-- Tonelli's identity for the absolute series, with no condition
on the values of the traces at particular exceptional points. -/
theorem lintegral_tsum_enorm_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) = ∫⁻ x, ‖h x‖ₑ := by
  rw [lintegral_tsum (fun k : ℤ => (measurable_translate (s := s) (T := T) hh k).enorm)]
  exact tsum_lintegral_translates hT hs (fun x => ‖h x‖ₑ)

/-- The folded series converges absolutely almost everywhere. -/
theorem ae_summable_norm_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    ∀ᵐ x ∂volume.restrict s, Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
  have hi : (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) < ∞ := by
    rw [lintegral_tsum_enorm_translates hT hs hh]
    exact hh.2
  have hm : AEMeasurable (fun x => ∑' k : ℤ, ‖h (x - k • T)‖ₑ) (volume.restrict s) :=
    AEMeasurable.tsum (fun k : ℤ =>
      (measurable_translate (s := s) (T := T) hh k).enorm)
  exact (ae_lt_top' hm hi.ne).mono fun _ hx => tsum_enorm_ne_top_iff_summable_norm.mp hx.ne

/-- The periodization of any integrable trace is integrable on a period. -/
theorem integrableOn_tsum_translates [CompleteSpace E] (hT : 0 < T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hh : Integrable h) :
    IntegrableOn (fun x => ∑' k : ℤ, h (x - k • T)) s := by
  refine ⟨AEStronglyMeasurable.tsum (fun k : ℤ =>
    measurable_translate (s := s) (T := T) hh k), ?_⟩
  calc
    (∫⁻ x in s, ‖∑' k : ℤ, h (x - k • T)‖ₑ) ≤
        (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) :=
      lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∫⁻ x, ‖h x‖ₑ := lintegral_tsum_enorm_translates hT hs hh
    _ < ∞ := hh.2

/-- Integration over a period unfolds the series of translates. -/
theorem integral_tsum_translates [NormedSpace ℝ E] [CompleteSpace E] (hT : 0 < T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hh : Integrable h) :
    (∫ x in s, ∑' k : ℤ, h (x - k • T)) = ∫ x, h x := by
  rw [integral_tsum (fun k : ℤ => measurable_translate (s := s) (T := T) hh k)]
  · exact tsum_integral_translates hT hs hh
  · rw [tsum_lintegral_translates hT hs (fun x => ‖h x‖ₑ)]
    exact (show (∫⁻ x, ‖h x‖ₑ) < ∞ from hh.2).ne

/-- Absolute convergence holds almost everywhere on the whole line
by applying the preceding result on a countable cover. -/
theorem ae_summable_norm_translates_line (hT : 0 < T) (hh : Integrable h) :
    ∀ᵐ x, Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
  have hall : ∀ᵐ x, ∀ m : ℤ, x ∈ Ioc (m • T) (m • T + T) →
      Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
    refine ae_all_iff.mpr fun m => (ae_restrict_iff' measurableSet_Ioc).mp ?_
    have hsame : Ioc (m • T) (m • T + T) =ᵐ[volume] Ioc (m • T) (m • T + T) :=
      Filter.Eventually.of_forall (fun _ => Iff.rfl)
    exact ae_summable_norm_translates (c := m • T) hT hsame hh
  refine hall.mono fun x hx => ?_
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ioc hT x 0
  rw [mem_Ioc, zero_add, sub_pos, sub_le_iff_le_add, add_comm T] at hm
  exact hx m hm

/-- Group the sum over all intervals into a sum over representatives
and an inner series over their translates. -/
theorem ae_tsum_all_translates [CompleteSpace E] {ι : Type*} [Fintype ι]
    {g : ι → ℝ → E} (hT : 0 < T) (hi : ∀ i, Integrable (g i)) :
    ∀ᵐ x, (∑' b : ι × ℤ, g b.1 (x - b.2 • T)) = ∑ i, ∑' k : ℤ, g i (x - k • T) := by
  have hall : ∀ᵐ x, ∀ i, Summable (fun k : ℤ => ‖g i (x - k • T)‖) :=
    ae_all_iff.mpr fun i => ae_summable_norm_translates_line hT (hi i)
  refine hall.mono fun x hx => ?_
  have hsum : Summable (fun b : ι × ℤ => g b.1 (x - b.2 • T)) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨hx, (hasSum_fintype _).summable⟩
  rw [hsum.tsum_prod, tsum_fintype]

/-- The ungrouped form of (3) off any countable set supplies the
almost-everywhere grouped identity needed on the line. -/
theorem ae_density_of_ungrouped {ι : Type*} [Fintype ι] {ρ : ℝ → ℝ}
    {g : ι → ℝ → ℝ} {bad : Set ℝ} (hT : 0 < T) (hi : ∀ i, Integrable (g i))
    (hb : bad.Countable)
    (hd : ∀ x ∉ bad, ρ x + ∑' b : ι × ℤ, g b.1 (x - b.2 • T) = 1) :
    ∀ᵐ x, ρ x + ∑ i, ∑' k : ℤ, g i (x - k • T) = 1 := by
  refine ((ae_tsum_all_translates hT hi).and (hb.ae_notMem volume)).mono fun x hx => ?_
  rw [← hx.1]
  exact hd x hx.2

end Translates

section PeriodicTest

variable {T c : ℝ} {s : Set ℝ} {f h : ℝ → ℝ}

/-- Continuous periodic factors preserve integrability, including on restrictions. -/
theorem integrable_periodic_mul {μ : Measure ℝ} (hT : 0 < T) (hc : Continuous f)
    (hp : Function.Periodic f T) (hh : Integrable h μ) :
    Integrable (fun x => f x * h x) μ := by
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hT.ne' hc).exists_norm_le
  exact hh.bdd_mul hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC _ (mem_range_self x))

/-- A periodic test function can be moved through the sum of translates. -/
theorem integral_mul_tsum_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hc : Continuous f) (hp : Function.Periodic f T) (hh : Integrable h) :
    (∫ x in s, f x * ∑' k : ℤ, h (x - k • T)) = ∫ x, f x * h x := by
  rw [← integral_tsum_translates hT hs (integrable_periodic_mul hT hc hp hh)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by rw [(hp.zsmul k).sub_eq x]

end PeriodicTest

section Density

variable {N : ℕ} (p : Period N) {T c : ℝ} {h : Fin N → ℝ → ℝ}

/-- Equation (3) with traces indexed by one representative per orbit.
The exceptional null set may contain all translated endpoints. -/
def DensityIdentity (T : ℝ) (h : Fin N → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict p.domain, p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1

theorem densityIdentity_of_countable {bad : Set ℝ} (hb : bad.Countable)
    (hd : ∀ x ∈ p.domain, x ∉ bad → p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1) :
    p.DensityIdentity T h :=
  (ae_restrict_iff' p.measurable).2
    ((hb.ae_notMem volume).mono fun x hx hdom => hd x hdom hx)

/-- Integrability of the density follows from (3) and integrable traces. -/
theorem integrableOn_density_of_translates (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) : IntegrableOn p.ρ p.domain := by
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) p.domain := by
    rw [IntegrableOn, Measure.restrict_congr_set hs]
    exact integrable_const _
  have hsum := integrable_finsetSum Finset.univ
    (fun i _ => integrableOn_tsum_translates hT hs (hi i))
  exact (hone.sub hsum).congr (hd.mono fun _ hx => (eq_sub_iff_add_eq.mpr hx).symm)

/-- In particular the integral of ρ F appearing in the balance is genuine. -/
theorem integrableOn_density_mul_F (hT : 0 < T) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hr : IntegrableOn p.ρ p.domain) :
    IntegrableOn (fun x => p.ρ x * p.F x) p.domain := by
  simp_rw [mul_comm (p.ρ _)]
  exact integrable_periodic_mul hT hc hp hr

/-- Integrate the density identity against F and unfold each orbit.
This step is independent of the exterior kernel formula. -/
theorem integral_eq_sum_of_translates (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) :
    (∫ x in p.domain, p.F x) = (∫ x in p.domain, p.ρ x * p.F x) +
      ∑ i, ∫ x, p.F x * h i x := by
  let g : Fin N → ℝ → ℝ := fun i x => p.F x * ∑' k : ℤ, h i (x - k • T)
  have hg (i : Fin N) : IntegrableOn (g i) p.domain :=
    integrable_periodic_mul hT hc hp (integrableOn_tsum_translates hT hs (hi i))
  have hr := p.integrableOn_density_mul_F hT hc hp
    (p.integrableOn_density_of_translates hT hs hi hd)
  calc
    _ = ∫ x in p.domain, p.ρ x * p.F x + ∑ i, g i x := by
      apply integral_congr_ae
      refine hd.mono fun x hx => ?_
      dsimp only [g]
      rw [← Finset.mul_sum, mul_comm (p.ρ x), ← mul_add, hx, mul_one]
    _ = _ := by
      rw [integral_add hr (integrable_finsetSum Finset.univ fun i _ => hg i),
        integral_finsetSum Finset.univ fun i _ => hg i]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
        integral_mul_tsum_translates hT hs hc hp (hi i))

/-- Equation (5) on each representative interval. -/
def TracePairing (h : Fin N → ℝ → ℝ) : Prop :=
  ∀ i, (∫ x, p.F x * h i x) = ∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x)

/-- Equations (3) and (5) imply the balance field of `Moments`. -/
theorem balance_of_translates (hT : 0 < T) (hs : p.domain =ᵐ[volume] Ioc c (c + T))
    (hc : Continuous p.F) (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) (hj : p.TracePairing h) :
    (∫ x in p.domain, p.F x) = (∫ x in p.domain, p.ρ x * p.F x) +
      ∑ i, ∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x) := by
  rw [p.integral_eq_sum_of_translates hT hs hc hp hi hd]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => hj i)

/-- Testing (3) away from every integer translate of a countable set
suffices. In particular the exceptional set in one period can be finite. -/
theorem densityIdentity_of_translated_exceptions {bad : Set ℝ} (hb : bad.Countable)
    (hd : ∀ x ∈ p.domain, (∀ k : ℤ, x - k • T ∉ bad) →
      p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1) : p.DensityIdentity T h := by
  apply p.densityIdentity_of_countable (bad := ⋃ k : ℤ, (fun x => x + k • T) '' bad)
    (countable_iUnion fun _ => hb.image _)
  intro x hx hx'
  apply hd x hx
  intro k hbad
  exact hx' (mem_iUnion.mpr ⟨k, x - k • T, hbad, sub_add_cancel _ _⟩)

/-- If the correction H is continuous and bounded on its open interval,
then its contribution is integrable. No endpoint extension is needed. -/
theorem integrableOn_correction (hr : IntegrableOn p.ρ p.domain)
    (hf : IntegrableOn (fun x => p.ρ x * p.F x) p.domain) (i : Fin N)
    (hc : ContinuousOn (p.H i) (p.pieces i))
    (hb : ∃ C, ∀ x ∈ p.pieces i, ‖p.H i x‖ ≤ C) :
    IntegrableOn (fun x => p.ρ x * (p.F x - p.H i x)) (p.pieces i) := by
  obtain ⟨C, hC⟩ := hb
  have hm := (p.isOpen i).measurableSet
  have hH : IntegrableOn (fun x => p.ρ x * p.H i x) (p.pieces i) :=
    (hr.mono_set (p.inside i)).mul_bdd (hc.aestronglyMeasurable hm)
      ((ae_restrict_mem hm).mono hC)
  simp_rw [mul_sub]
  exact (hf.mono_set (p.inside i)).sub hH

/-- After the coefficient and model mean computations, (3) and (5)
give all of `Moments`. The correction integrability hypothesis can also
be supplied by `integrableOn_correction`. -/
theorem moments_of_translates {n : ℕ} {M : ℝ} (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) (hj : p.TracePairing h)
    (hcor : ∀ i, IntegrableOn (fun x => p.ρ x * (p.F x - p.H i x)) (p.pieces i))
    (hmean : (∫ x in p.domain, p.F x) = 2 * Real.pi * (n : ℝ) / Real.exp 1)
    (hcoeff : (∫ x in p.domain, p.ρ x * Real.cos x) = -(Real.pi * (n : ℝ) * M)) :
    p.Moments n M := by
  have hr := p.integrableOn_density_of_translates hT hs hi hd
  have hf := p.integrableOn_density_mul_F hT hc hp hr
  have hcos : IntegrableOn (fun x => p.ρ x * Real.cos x) p.domain :=
    hr.mul_bdd Real.continuous_cos.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one x)
  refine ⟨?_, hcos, hcor, hmean, hcoeff, p.balance_of_translates hT hs hc hp hi hd hj⟩
  have e : (fun x => p.ρ x * p.ψ x) = fun x => p.ρ x * p.F x + p.ρ x * Real.cos x := by
    funext x
    rw [← mul_add, F, sub_add_cancel]
  rw [e]
  exact hf.add hcos

end Density

section Shift

variable {T c : ℝ} {s : Set ℝ}

/-- The periodized trace has the asserted period even if the values
at exceptional points are defined using the default value of `tsum`. -/
theorem periodic_tsum_translates {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (T : ℝ) (h : ℝ → E) : Function.Periodic (fun x => ∑' k : ℤ, h (x - k • T)) T := by
  intro x
  refine Eq.trans ?_ ((Equiv.subRight (1 : ℤ)).tsum_eq (fun k : ℤ => h (x - k • T)))
  apply tsum_congr
  intro k
  change h (x + T - k • T) = h (x - (k - 1) • T)
  rw [sub_smul, one_smul, sub_sub_eq_add_sub]

/-- Shift the period cut of a function which agrees almost everywhere
with a periodic function. -/
theorem setIntegral_eq_of_periodic_ae {f g : ℝ → ℝ} (hT : 0 ≤ T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hfg : f =ᵐ[volume] g)
    (hg : Function.Periodic g T) :
    (∫ x in s, f x) = ∫ x in (0 : ℝ)..T, f x := by
  rw [Measure.restrict_congr_set hs, ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hT),
    intervalIntegral.integral_congr_ae_restrict (hfg.restrict), hg.intervalIntegral_add_eq c 0,
    zero_add]
  exact intervalIntegral.integral_congr_ae_restrict hfg.symm.restrict

/-- If (3) holds on the line off a null set, then the integral in (1)
can be shifted to the chosen cut. The values assigned to ρ at endpoints
need not respect periodicity. -/
theorem integral_density_mul_of_periodic {N : ℕ} {h : Fin N → ℝ → ℝ} {ρ g : ℝ → ℝ}
    (hT : 0 ≤ T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hd : ∀ᵐ x, ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1)
    (hg : Function.Periodic g T) :
    (∫ x in s, ρ x * g x) = ∫ x in (0 : ℝ)..T, ρ x * g x := by
  let r := fun x => 1 - ∑ i, ∑' k : ℤ, h i (x - k • T)
  have hr : Function.Periodic r T := by
    intro x
    exact congrArg (1 - ·) (Finset.sum_congr rfl fun i _ => periodic_tsum_translates T (h i) x)
  apply setIntegral_eq_of_periodic_ae hT hs _ (hr.mul hg)
  exact hd.mono fun x hx => congrArg (· * g x) (eq_sub_iff_add_eq.mpr hx)

/-- The model computation on a single short period supplies the integral
on every interval of length 2πn. -/
theorem mean_of_short_period {n : ℕ} {f : ℝ → ℝ}
    (hs : s =ᵐ[volume] Ioc c (c + 2 * Real.pi * n)) (hc : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi))
    (hm : (∫ x in (0 : ℝ)..2 * Real.pi, f x) = 2 * Real.pi / Real.exp 1) :
    (∫ x in s, f x) = 2 * Real.pi * (n : ℝ) / Real.exp 1 := by
  have e : (n : ℤ) • (2 * Real.pi) = 2 * Real.pi * n := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm]
  have hp' := hp.zsmul n
  rw [e] at hp'
  rw [setIntegral_eq_of_periodic_ae (by positivity) hs (Filter.EventuallyEq.refl _ _) hp']
  have h := hp.intervalIntegral_add_zsmul_eq n 0 (fun a b => hc.intervalIntegrable a b)
  rw [e, zero_add, zero_add, hm, zsmul_eq_mul, Int.cast_natCast] at h
  rw [h]
  ring

end Shift

/-- Assemble all the moments using the original integration limits in (1)
and the model mean in §4. The density equation (3) is used almost everywhere
on the line, so the cut can be placed at any zero of the boundary height.
The hypotheses (1), (3), (5), the short-period mean and the analytic bounds
on traces and corrections remain separate obligations. -/
theorem moments_of_short_period {N n : ℕ} (p : Period N) {c M : ℝ}
    {h : Fin N → ℝ → ℝ} (hn : 1 ≤ n)
    (hs : p.domain =ᵐ[volume] Ioc c (c + 2 * Real.pi * n))
    (hc : Continuous p.F) (hp : Function.Periodic p.F (2 * Real.pi))
    (hi : ∀ i, Integrable (h i))
    (hd : ∀ᵐ x, p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • (2 * Real.pi * n)) = 1)
    (hj : p.TracePairing h)
    (hH : ∀ i, ContinuousOn (p.H i) (p.pieces i))
    (hb : ∀ i, ∃ C, ∀ x ∈ p.pieces i, ‖p.H i x‖ ≤ C)
    (hmean : (∫ x in (0 : ℝ)..2 * Real.pi, p.F x) = 2 * Real.pi / Real.exp 1)
    (hcoeff : (∫ x in (0 : ℝ)..2 * Real.pi * n, p.ρ x * Real.cos x) =
      -(Real.pi * (n : ℝ) * M)) : p.Moments n M := by
  have hT : 0 < 2 * Real.pi * n := by positivity
  have hper : Function.Periodic p.F (2 * Real.pi * n) := by
    simpa only [nsmul_eq_mul, mul_comm (n : ℝ)] using hp.nsmul n
  have hcos : Function.Periodic Real.cos (2 * Real.pi * n) := by
    simpa only [nsmul_eq_mul, mul_comm (n : ℝ)] using Real.cos_periodic.nsmul n
  have hd' : p.DensityIdentity (2 * Real.pi * n) h := ae_restrict_of_ae hd
  have hr := p.integrableOn_density_of_translates hT hs hi hd'
  have hf := p.integrableOn_density_mul_F hT hc hper hr
  exact p.moments_of_translates hT hs hc hper hi hd' hj
    (fun i => p.integrableOn_correction hr hf i (hH i) (hb i))
    (mean_of_short_period hs hc hp hmean)
    ((integral_density_mul_of_periodic hT.le hs hd hcos).trans hcoeff)

end Krzyz.Period
end
end

end SourceFold
