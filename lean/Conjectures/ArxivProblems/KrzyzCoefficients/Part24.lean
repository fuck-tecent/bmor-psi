import Conjectures.ArxivProblems.KrzyzCoefficients.Part23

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

/- Original module Krzyz.AverageRegularity. -/
section SourceAverageRegularity

/-! # Global continuity and interior differentiation for the averages of §5 -/

open Set MeasureTheory
section
noncomputable section
namespace Krzyz.Average

variable {l r x M : ℝ} {F : ℝ → ℝ}

/-- The average of any bounded continuous function is continuous on the full line. -/
theorem H_continuous (l r : ℝ) (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) :
    Continuous (H l r F) :=
  H_continuous_of_mass (fun _ hy => (primitive_mass hy).2) hF hB

/-- Bounded continuous data give an interior differentiable average. -/
theorem H_differentiableAt (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) (hx : x ∈ Ioo l r) :
    DifferentiableAt ℝ (H l r F) x :=
  H_differentiableAt_of_mass (fun _ hy => (primitive_mass hy).2) hF hB hx

/-- Averaging preserves a constant upper bound. -/
theorem H_le (l r : ℝ) (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    {c : ℝ} (hc : ∀ t, F t ≤ c) (x : ℝ) : H l r F x ≤ c :=
  H_le_of_mass (fun _ hy => (primitive_mass hy).2) hF hB hc x

/-- The sharp interior bound used at a negative minimum in a model gap. -/
theorem abs_deriv_H_le (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (h1 : ∀ t, F t ≤ 1) (hx : x ∈ Ioo l r) :
    |deriv (H l r F) x| ≤ (1 / (x - l) + 1 / (r - x)) / 2 * (1 - H l r F x) :=
  abs_deriv_H_le_of_mass (fun _ hy => (primitive_mass hy).2) hF hB h1 hx

variable {ψ : ℝ → ℝ}

/-- Existence of an interior local minimum witnessing any failure of the comparison. -/
theorem exists_negative_min_of_failure (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (hψ : Continuous ψ) (hp : ∀ y, 0 ≤ ψ y) (hneg : F x + ψ x - H l r F x < 0) :
    ∃ z ∈ Ioo l r, F z + ψ z - H l r F z < 0 ∧
      IsLocalMin (fun y => F y + ψ y - H l r F y) z :=
  exists_negative_min (fun _ hy => (primitive_mass hy).2) hF hB hψ hp hneg

open Filter Topology Real in
/-- The short-side obstruction following a negative minimum in the reduced gap. -/
theorem short_side_of_gap_failure (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (h1 : ∀ t, F t ≤ 1) (hx : x ∈ Ioo l r) (hgap : x ∈ Ioc (1 + π / 2) π)
    (hψ : ∀ᶠ y in 𝓝 x, ψ y = 0) (hcos : ∀ᶠ y in 𝓝 x, F y = -cos y)
    (hneg : F x + ψ x - H l r F x < 0)
    (hmin : IsLocalMin (fun y => F y + ψ y - H l r F y) x) :
    min (x - l) (r - x) < 3 / 10 :=
  short_side_of_gap_min (fun _ hy => (primitive_mass hy).2) hF hB h1 hx hgap hψ hcos hneg hmin

end Krzyz.Average
end
end

end SourceAverageRegularity

/- Original module Krzyz.CompareData. -/
section SourceCompareData

/-!
# The real-variable inputs for the comparison

After the model calculation the only functions needed are the model
height ψ, its correction F, and the real primitive L. The quantities
below use the real variable on the whole line.
-/

open MeasureTheory Real Set
open Krzyz.Profile (R)
section
noncomputable section
namespace Krzyz.Average

def central (ψ : ℝ → ℝ) : ℝ → ℝ := (Ioo (-R) R).indicator ψ

def diff (L : ℝ → ℝ) (l r x t : ℝ) : ℝ :=
  (L t - L x) / ((t - x) * W l r t)

def correction (F ψ : ℝ → ℝ) (l r x : ℝ) : ℝ :=
  F x + ψ x - H l r F x

/-- The output of the complex analytic calculation, (C). -/
def Formula (F ψ L : ℝ → ℝ) : Prop :=
  ∀ ⦃l r x : ℝ⦄, x ∈ Ioo l r →
    IntegrableOn (diff L l r x) (Ioo l r) ∧
    (F x + central ψ x) - H l r (fun t => F t + central ψ t) x =
      W l r x / π * (∫ t in Ioo l r, diff L l r x t)

/-- The sign of a nonempty right-hand tail of the divided difference. -/
def RightTail (L : ℝ → ℝ) : Prop :=
  ∀ ⦃l r x : ℝ⦄, l < x → -4 ≤ x → x < R → R < r →
    0 < ∫ t in Ioo R r, L t / ((t - x) * W l r t)

structure Test (F ψ L : ℝ → ℝ) : Prop where
  eq : ∀ x, F x = ψ x - Real.cos x
  cont : Continuous ψ
  even : Function.Even ψ
  period : Function.Periodic ψ (2 * π)
  nonneg : ∀ t, 0 ≤ ψ t
  active : ∀ t, 0 < ψ t ↔ ∃ k : ℤ, t - (k : ℝ) * (2 * π) ∈ Ioo (-R) R
  odd : Function.Odd L
  flat : ∀ t ∈ Icc (-R) R, L t = 0
  increasing : StrictMonoOn L (Icc R (2 * π - R + 3 / 10))
  formula : Formula F ψ L
  tail : RightTail L

end Krzyz.Average
end
end

end SourceCompareData

/- Original module Krzyz.AverageCorrection. -/
section SourceAverageCorrection

/-! # The correction obtained from the primitive formula

The mass identity gives integrability of the average of the central patch.
The primitive formula then separates the correction into three terms. On
the model interval the correction is zero, which bounds the periodic
function `F` by one via its maximum.
-/

open Set MeasureTheory Real Filter
open Krzyz.Profile (R R_pos)
section
noncomputable section
namespace Krzyz.Average.Test

variable {F ψ L : ℝ → ℝ} {l r x : ℝ}

private theorem periodic_bound {f : ℝ → ℝ} (hp : Function.Periodic f (2 * π))
    (hc : Continuous f) : ∃ M : ℝ, ∀ t, |f t| ≤ M := by
  obtain ⟨v, _, hv⟩ := (hp.compact_of_continuous two_pi_pos.ne' hc).exists_isMaxOn
    (range_nonempty f) continuous_abs.continuousOn
  exact ⟨|v|, fun t => hv (mem_range_self t)⟩

variable (h : Test F ψ L)
include h

theorem cont_F : Continuous F := by
  rw [show F = fun x => ψ x - cos x from funext h.eq]
  exact h.cont.sub continuous_cos

theorem period_F : Function.Periodic F (2 * π) := by
  intro t
  rw [h.eq, h.eq, h.period t, cos_add_two_pi]

theorem even_F : Function.Even F := by
  intro t
  rw [h.eq, h.eq, h.even t, cos_neg]

theorem central_pos (hx : x ∈ Ioo (-R) R) : 0 < ψ x :=
  (h.active x).mpr ⟨0, by simpa using hx⟩

theorem psi_sub_central_nonneg (x : ℝ) : 0 ≤ ψ x - central ψ x := by
  by_cases hx : x ∈ Ioo (-R) R
  · simp [central, hx]
  · simpa [central, hx] using h.nonneg x

private theorem integrable_central (hx : x ∈ Ioo l r) :
    IntegrableOn (fun t => density l r x t * central ψ t) (outside l r) := by
  obtain ⟨M, hM⟩ := periodic_bound h.period h.cont
  have hi := Regularity.integrable_mul (primitive_mass hx).2 h.cont hM
  have heq : (fun t => density l r x t * central ψ t) =
      (Ioo (-R) R).indicator (fun t => density l r x t * ψ t) := by
    funext t
    exact (indicator_mul_right _ (density l r x) ψ).symm
  rw [heq]
  exact hi.indicator measurableSet_Ioo

/-- Split the average of `F + central ψ` in the primitive formula. -/
theorem correction_eq (hx : x ∈ Ioo l r) :
    correction F ψ l r x = ψ x - central ψ x + H l r (central ψ) x +
      W l r x / π * ∫ t in Ioo l r, diff L l r x t := by
  obtain ⟨M, hM⟩ := periodic_bound h.period_F h.cont_F
  have hi := Regularity.integrable_mul (primitive_mass hx).2 h.cont_F hM
  have hs : H l r (fun t => F t + central ψ t) x = H l r F x + H l r (central ψ) x := by
    simp only [H, ite_eq_left hx, mul_add]
    exact integral_add hi (h.integrable_central hx)
  rw [← (h.formula hx).2, hs, correction]
  ring

private theorem ae_central_nonneg (hx : x ∈ Ioo l r) :
    0 ≤ᵐ[volume.restrict (outside l r)] (fun t => density l r x t * central ψ t) := by
  filter_upwards [Regularity.ae_exterior] with t ht
  apply mul_nonneg (Regularity.positive hx ht).le
  by_cases ht' : t ∈ Ioo (-R) R
  · simpa [central, ht'] using h.nonneg t
  · simp [central, ht']

theorem H_central_nonneg (hx : x ∈ Ioo l r) : 0 ≤ H l r (central ψ) x := by
  rw [H, ite_eq_left hx]
  exact integral_nonneg_of_ae (h.ae_central_nonneg hx)

/-- The average is strictly positive when the interval omits any open
portion of the central patch. -/
theorem H_central_pos (hx : x ∈ Ioo l r) (ho : l > -R ∨ r < R) :
    0 < H l r (central ψ) x := by
  have hne : (Ioo (-R) R ∩ outside l r).Nonempty := by
    have hR : -R < R := neg_lt_self R_pos
    rcases ho with hl | hr
    · obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hR hl)
      exact ⟨t, ⟨ht, (lt_min_iff.mp ht').1⟩, Or.inl (lt_min_iff.mp ht').2⟩
    · obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hR hr)
      exact ⟨t, ⟨(max_lt_iff.mp ht).1, ht'⟩, Or.inr (max_lt_iff.mp ht).2⟩
  have hop : IsOpen (Ioo (-R) R ∩ outside l r) :=
    isOpen_Ioo.inter (isOpen_Iio.union isOpen_Ioi)
  rw [H, ite_eq_left hx, setIntegral_pos_iff_support_of_nonneg_ae
    (h.ae_central_nonneg hx) (h.integrable_central hx)]
  refine (hop.measure_pos volume hne).trans_le (measure_mono ?_)
  rintro t ⟨ht, ht'⟩
  refine ⟨Function.mem_support.mpr ?_, ht'⟩
  exact (mul_pos (Regularity.positive hx ht')
    (show 0 < central ψ t by simpa [central, ht] using h.central_pos ht)).ne'

/-- The model interval has no exterior contribution from the central patch
and no interior contribution from the primitive. -/
theorem correction_model (hx : x ∈ Ioo (-R) R) : correction F ψ (-R) R x = 0 := by
  have hz : H (-R) R (central ψ) x = 0 := by
    rw [H, ite_eq_left hx]
    have he : (fun t => density (-R) R x t * central ψ t) =ᵐ[volume.restrict (outside (-R) R)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [Regularity.ae_exterior] with t ht
      have ht' : t ∉ Ioo (-R) R := by
        intro hi
        rcases ht with hl | hr
        · exact hi.1.not_ge (le_of_lt hl)
        · exact hi.2.not_ge (le_of_lt hr)
      simp [central, ht']
    rw [integral_congr_ae he, integral_zero]
  have hD : (∫ t in Ioo (-R) R, diff L (-R) R x t) = 0 := by
    have he : EqOn (diff L (-R) R x) (fun _ => (0 : ℝ)) (Ioo (-R) R) := by
      intro t ht
      simp [diff, h.flat t (Ioo_subset_Icc_self ht), h.flat x (Ioo_subset_Icc_self hx)]
    rw [setIntegral_congr_fun measurableSet_Ioo he, integral_zero]
  rw [h.correction_eq hx, hz, hD]
  simp [central, hx]

/-- A maximum exceeding one would have to lie in a positive patch.
After translation the model identity would make the average exceed
that maximum. -/
theorem F_le_one (x : ℝ) : F x ≤ 1 := by
  obtain ⟨v, ⟨y, rfl⟩, hmax⟩ :=
    (h.period_F.compact_of_continuous two_pi_pos.ne' h.cont_F).exists_isMaxOn
      (range_nonempty F) continuous_id.continuousOn
  have hle (t : ℝ) : F t ≤ F y := hmax (mem_range_self t)
  refine (hle x).trans ?_
  by_contra! hy
  have hpos : 0 < ψ y := by linarith [h.eq y, neg_one_le_cos y]
  obtain ⟨k, hk⟩ := (h.active y).mp hpos
  have he := h.correction_model hk
  rw [correction, (h.period_F.int_mul k).sub_eq, (h.period.int_mul k).sub_eq] at he
  obtain ⟨M, hM⟩ := periodic_bound h.period_F h.cont_F
  have hH := H_le (-R) R h.cont_F hM hle (y - (k : ℝ) * (2 * π))
  linarith

end Krzyz.Average.Test
end
end

end SourceAverageCorrection

/- Original module Krzyz.PatchSign. -/
section SourcePatchSign

/-!
# The divided difference on the central interval

Reflection gives the left tail from the right tail. When the evaluation
point belongs to the central interval, flatness removes the entire central
part of the integral, including both endpoints.
-/

open MeasureTheory Set
open Krzyz.Profile (R)

section
noncomputable section
namespace Krzyz.Average.Test

variable {F ψ L : ℝ → ℝ} (h : Test F ψ L) {l r x : ℝ}
include h

/-- Left-tail positivity by reflecting the interval and the evaluation point. -/
theorem left (hxr : x < r) (h4 : x ≤ 4) (hR : -R < x) (hl : l < -R) :
    0 < ∫ t in Ioo l (-R), L t / ((t - x) * W l r t) := by
  have hp := h.tail (l := -r) (r := -l) (x := -x) (neg_lt_neg hxr)
    (neg_le_neg h4) (neg_lt.mp hR) (lt_neg.mp hl)
  rw [← integral_indicator measurableSet_Ioo] at hp ⊢
  rw [← integral_neg_eq_self]
  refine hp.trans_eq ?_
  congr 1
  funext t
  have hm : -t ∈ Ioo l (-R) ↔ t ∈ Ioo R (-l) := by
    rw [mem_Ioo, mem_Ioo, neg_lt_neg_iff, lt_neg, and_comm]
  have hw : W l r (-t) = W (-r) (-l) t := by
    unfold W
    congr 1
    ring
  simp only [indicator, hm, hw, h.odd t, show -t - x = -(t - -x) by ring, neg_mul,
    neg_div_neg_eq]

private theorem patch_split (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    (∫ t in Ioo l r, diff L l r x t) =
      (∫ t in Ioo l (-R), L t / ((t - x) * W l r t)) +
      ∫ t in Ioo R r, L t / ((t - x) * W l r t) := by
  have hL : Ioo l (-R) ⊆ Ioo l r :=
    fun _ ht => ⟨ht.1, ht.2.trans (hx'.1.trans hx.2)⟩
  have hR : Ioo R r ⊆ Ioo l r :=
    fun _ ht => ⟨(hx.1.trans hx'.2).trans ht.1, ht.2⟩
  have hd : Disjoint (Ioo l (-R)) (Ioo R r) := by
    refine disjoint_left.mpr fun t ht hm => ?_
    exact (ht.2.trans (hx'.1.trans hx'.2)).not_ge hm.1.le
  have hzero : L x = 0 := h.flat x (Ioo_subset_Icc_self hx')
  have hz : ∀ t ∈ Ioo l r \ (Ioo l (-R) ∪ Ioo R r), diff L l r x t = 0 := by
    intro t ht
    have hm : t ∈ Icc (-R) R :=
      ⟨le_of_not_gt fun hlt => ht.2 (Or.inl ⟨ht.1.1, hlt⟩),
       le_of_not_gt fun hrt => ht.2 (Or.inr ⟨hrt, ht.1.2⟩)⟩
    simp [diff, hzero, h.flat t hm]
  have hi := (h.formula hx).1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (union_subset hL hR) hz,
    setIntegral_union hd measurableSet_Ioo (hi.mono_set hL) (hi.mono_set hR)]
  simp only [diff, hzero, sub_zero]

private theorem patch_sign (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    0 ≤ (∫ t in Ioo l r, diff L l r x t) ∧
    (l < -R ∨ R < r → 0 < ∫ t in Ioo l r, diff L l r x t) := by
  have h4 := Profile.R_lt_pi.trans Real.pi_lt_four
  have hleft := h.left (l := l) hx.2 (hx'.2.trans h4).le hx'.1
  have hright := h.tail (r := r) hx.1 ((neg_lt_neg h4).trans hx'.1).le hx'.2
  rw [h.patch_split hx hx']
  by_cases hl : l < -R
  · by_cases hr : R < r
    · have hp := add_pos (hleft hl) (hright hr)
      exact ⟨hp.le, fun _ => hp⟩
    · rw [Ioo_eq_empty hr, setIntegral_empty, add_zero]
      exact ⟨(hleft hl).le, fun _ => hleft hl⟩
  · rw [Ioo_eq_empty hl, setIntegral_empty, zero_add]
    by_cases hr : R < r
    · exact ⟨(hright hr).le, fun _ => hright hr⟩
    · rw [Ioo_eq_empty hr, setIntegral_empty]
      exact ⟨le_rfl, fun he => False.elim (he.elim hl hr)⟩

/-- On the central patch, the divided-difference integral is nonnegative. -/
theorem patch_nonneg (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    0 ≤ ∫ t in Ioo l r, diff L l r x t :=
  (h.patch_sign hx hx').1

/-- A nonempty exterior tail makes the integral strictly positive. -/
theorem patch_pos (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) (he : l < -R ∨ R < r) :
    0 < ∫ t in Ioo l r, diff L l r x t :=
  (h.patch_sign hx hx').2 he

end Krzyz.Average.Test
end
end

end SourcePatchSign

/- Original module Krzyz.GapSign. -/
section SourceGapSign

/-!
# Sign of the divided-difference integral in a model gap

Monotonicity gives the pointwise sign from −R to the right endpoint
in the short-side case of §5. On the left tail, subtracting the positive
value at x can only increase the quotient since the denominator is
negative. The integral on an interval contained in a closed gap is
strictly positive, as witnessed by the open subinterval to the right of x.
-/

open MeasureTheory Real Set
open Krzyz.Profile (R)

section
noncomputable section
namespace Krzyz.Average.Test

variable {F ψ L : ℝ → ℝ} {l r x t : ℝ}

private lemma diff_nonneg_of_mono {A : Set ℝ} (hm : MonotoneOn L A)
    (hx : x ∈ A) (ht : t ∈ A) (hi : t ∈ Ioo l r) :
    0 ≤ diff L l r x t := by
  have hw := (Regularity.weight_pos hi).le
  rcases le_total x t with h | h
  · exact div_nonneg (sub_nonneg.mpr (hm hx ht h)) (mul_nonneg (sub_nonneg.mpr h) hw)
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm ht hx h))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw)

variable (h : Test F ψ L)
include h

/-- The sign needed after reducing a negative minimum to a point in
the gap with the right endpoint less than 3/10 away. -/
theorem gap_nonneg
    (hleft : ∀ ⦃l r x : ℝ⦄, x < r → x ≤ 4 → -R < x → l < -R →
      0 < ∫ t in Ioo l (-R), L t / ((t - x) * W l r t))
    (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo R (2 * π - R)) (hs : r < x + 3 / 10) :
    0 ≤ ∫ t in Ioo l r, diff L l r x t := by
  have hxn : -R < x := by linarith [hx'.1, Profile.R_pos]
  have hxr : x ≤ 2 * π - R + 3 / 10 := by linarith [hx'.2]
  have hm := Gap.monotoneOn_of_flat h.flat h.increasing
  have hrest (t : ℝ) (ht : t ∈ Ioo l r) (hn : -R ≤ t) : 0 ≤ diff L l r x t :=
    diff_nonneg_of_mono hm ⟨hxn.le, hxr⟩ ⟨hn, by linarith [ht.2, hx'.2]⟩ ht
  by_cases hl : l < -R
  · have hx4 : x ≤ 4 := by
      have hh := hx'.2
      unfold R at hh
      linarith [pi_lt_d2]
    have hp : 0 < L x := Gap.positive_in_gap
      (h.flat R ⟨by linarith [Profile.R_pos], le_rfl⟩) h.increasing ⟨hx'.1, hx'.2.le⟩
    let g (t : ℝ) := L t / ((t - x) * W l r t)
    have htail : 0 < ∫ t in Ioo l (-R), g t := hleft hx.2 hx4 hxn hl
    have hg : IntegrableOn g (Ioo l (-R)) := by
      by_contra hbad
      rw [integral_undef hbad] at htail
      exact (lt_irrefl _) htail
    have hi : IntegrableOn ((Ioo l (-R)).indicator g) (Ioo l r) :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr hg).integrableOn
    have hsub : Ioo l (-R) ⊆ Ioo l r := Ioo_subset_Ioo_right (hxn.trans hx.2).le
    have hc : ∀ t ∈ Ioo l r, (Ioo l (-R)).indicator g t ≤ diff L l r x t := by
      intro t ht
      by_cases hlt : t < -R
      · rw [indicator_of_mem (show t ∈ Ioo l (-R) from ⟨ht.1, hlt⟩)]
        exact div_le_div_of_nonpos_of_le
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlt.trans hxn).le)
            (Regularity.weight_pos ht).le) (sub_le_self _ hp.le)
      · rw [indicator_of_notMem (show t ∉ Ioo l (-R) from fun h => hlt h.2)]
        exact hrest t ht (le_of_not_gt hlt)
    have hle := setIntegral_mono_on hi (h.formula hx).1 measurableSet_Ioo hc
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub] at hle
    exact htail.le.trans hle
  · exact setIntegral_nonneg measurableSet_Ioo
      fun t ht => hrest t ht ((le_of_not_gt hl).trans ht.1.le)

/-- Strictness if the entire interval lies in the closed gap. -/
theorem gap_pos (hx : x ∈ Ioo l r) (hsub : Ioo l r ⊆ Icc R (2 * π - R)) :
    0 < ∫ t in Ioo l r, diff L l r x t := by
  have hi : StrictMonoOn L (Ioo l r) :=
    h.increasing.mono (hsub.trans (Icc_subset_Icc_right (by linarith)))
  have ha : 0 ≤ᵐ[volume.restrict (Ioo l r)] diff L l r x :=
    ae_restrict_of_forall_mem measurableSet_Ioo
      fun _ ht => diff_nonneg_of_mono hi.monotoneOn hx ht ht
  apply (setIntegral_pos_iff_support_of_nonneg_ae ha (h.formula hx).1).mpr
  refine lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hx.2)) (measure_mono ?_)
  intro t ht
  have ht' : t ∈ Ioo l r := ⟨hx.1.trans ht.1, ht.2⟩
  have hp : 0 < diff L l r x t := div_pos (sub_pos.mpr (hi hx ht' ht.1))
    (mul_pos (sub_pos.mpr ht.1) (Regularity.weight_pos ht'))
  exact ⟨Function.mem_support.mpr hp.ne', ht'⟩

end Krzyz.Average.Test
end
end

end SourceGapSign
