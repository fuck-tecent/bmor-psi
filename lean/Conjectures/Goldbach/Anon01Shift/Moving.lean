import Conjectures.Goldbach.Anon01Shift.Two
import Conjectures.Goldbach.Ogp03IntervalOne.Lift

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
open ASingle Ogp
namespace DeltaShift

def CoreEstimate (ε A : ℝ) (k H : ℕ) : Prop :=
  ∀ X h, Moves H X h →
    ∀ G, Ogp.Coeff (bigZ ε H) G → ∀ F σ, Good ε H F σ →
    ‖∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (step false h n)),
        G n * F (step false h n)‖ ≤ (X:ℝ)/(Real.log H)^A

end DeltaShift
end

/- SPDX-License-Identifier: Apache-2.0
Adapted from Ogp03IntervalOne.Trim, Combine and Lift by Goldbach-Proofs contributors.
Apply the length estimates independently of the shift, and combine the two signs of the complex projection. -/

open Finset Filter ArithmeticFunction ASingle ChowlaPoolTypeI Ogp
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
open ASingle.TI (Cut Wall)
open ADouble.TI (Weight skipSet)
open private ASingle.TI.trim_scales from Conjectures.Goldbach.Anon03Single.AsInnerTrim
open private Ogp.trim_loss from Conjectures.Goldbach.Ogp03IntervalOne.Trim
open private Ogp.count_patterns from Conjectures.Goldbach.Ogp03IntervalOne.Combine
open private Ogp.combine_budget from Conjectures.Goldbach.Ogp03IntervalOne.Combine
open private Ogp.rotation from Conjectures.Goldbach.Ogp03IntervalOne.Lift
open private Ogp.restrictWeight from Conjectures.Goldbach.Ogp03IntervalOne.Lift
open private Ogp.restrict_good from Conjectures.Goldbach.Ogp03IntervalOne.Lift
open private Ogp.restrict_cop from Conjectures.Goldbach.Ogp03IntervalOne.Lift
open private Ogp.restrict_eq from Conjectures.Goldbach.Ogp03IntervalOne.Lift
namespace DeltaShift

lemma move_trim {ε A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Moves H X h →
      1 ≤ X ∧ h ≤ X ∧ 1 ≤ Wall X ∧ ∀ [ρ : Weight], Compatible (bigZ ε H) Weight.val → ∀ k : ℕ, ∀ F : ℕ → ℂ, (∀ v, ‖F v‖ ≤ 1) →
        |realSum false ε H k X h F - trimmed false ε H k X h (bigZ ε H) (Cut ε H) (Wall X) F| ≤
          3 * ((X : ℝ) / (Real.log H) ^ A) := by
  filter_upwards [ASingle.TI.trim_scales he he1 zero_lt_one hA, smooth_tail he he1 hA, big_lower he he1,
    Ogp.log_up.eventually_ge_atTop 1]
    with H hscale hs ⟨_,hl,_⟩ hL X h hv
  obtain ⟨hX, _, hW, hz, hw, hq⟩ := hscale X 1 (hv.scales hL)
  refine ⟨hX,hv.2.2.1,hW,?_⟩
  intro ρ hc k F hF
  apply Ogp.trim_loss false hF (hz.trans hl) hc (hs X) hw
  exact (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (by omega))
    (Nat.cast_le.mpr hl)).trans hq

theorem move_combine {ε A : ℝ} (he : 0 < ε) (he1 : ε < 1)
    (hA : 0 < A) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ X h, Moves H X h →
      ∀ [ρ : Weight], Compatible (bigZ ε H) Weight.val →
      ∀ F σ, Good ε H F σ → (∀ v, F v ≠ 0 → v.Coprime h) →
        |realSum false ε H k X h F| ≤ (X:ℝ)/(Real.log H)^A := by
  have hA' : 0 < A + 10 := by linarith
  obtain ⟨k, hk, htwo⟩ := type_two he he1 hA'
  have hone := type_one he he1 hA' k hk
  refine ⟨k, hk, ?_⟩
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  unfold MoveTest at hone htwo
  filter_upwards [hone, htwo, move_trim he he1 hA', ht.eventually_ge_atTop 5]
    with H hfirst hsecond htr hL
  intro X h hv ρ hw F σ hF hcop
  obtain ⟨hX, hle, hW, herror⟩ := htr X h hv
  have hmain := @herror ρ hw k F hF.bd
  have h1 := @hfirst ρ X h hv F σ hF hcop
  have h2 := @hsecond ρ X h hv F σ hF hcop
  let U := (X:ℝ) / (Real.log H)^(A+10)
  have hl : 1 ≤ Real.log (H:ℝ) := le_trans (by norm_num) hL
  have hp : 0 < Real.log (H:ℝ) := zero_lt_one.trans_le hl
  have hu : 0 ≤ U := by unfold U; positivity
  have hsmall : |trimmed false ε H k X h (bigZ ε H) (Cut ε H) (Wall X) F| ≤ Real.log H * (U+U) := by
    rw [inner_split false hk hX hv.1 hle hW F]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ((range (poolB ε H)).powersetCard (3*k)).card • (U+U) := by
        refine sum_le_card_nsmul _ _ _ fun J hJ => ?_
        have hsup : J.sup id ≤ poolB ε H := Finset.sup_le fun j hj =>
          (mem_range.mp ((mem_powersetCard.mp hJ).1 hj)).le
        have hs : skipSet J ⊆ range (poolB ε H) := fun i hi =>
          mem_range.mpr ((mem_range.mp (mem_sdiff.mp hi).1).trans_le hsup)
        have hd : Disjoint J (skipSet J) := disjoint_sdiff
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        exact add_le_add (h1 J hJ _ hs hd) (h2 J hJ _ hs hd)
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Ogp.count_patterns he he1 hl k) (add_nonneg hu hu)
  have htriangle := abs_sub_le (realSum false ε H k X h F)
    (trimmed false ε H k X h (bigZ ε H) (Cut ε H) (Wall X) F) 0
  simp only [sub_zero] at htriangle
  exact htriangle.trans ((add_le_add hmain hsmall).trans (Ogp.combine_budget hL (Nat.cast_nonneg X)))

theorem move_core {ε A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hA : 0 < A) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, CoreEstimate ε A k H := by
  obtain ⟨k,hk,hr⟩ := move_combine he he1 (show 0 < A+1 by linarith)
  refine ⟨k,hk,?_⟩
  filter_upwards [hr,log_up.eventually_ge_atTop 2] with H hr hl X h hv G g F σ hF
  let S := (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (step false h n))
  obtain ⟨c,hc,eq⟩ := Ogp.rotation (∑ n ∈ S, G n * F (step false h n))
  have hc' : ‖Complex.I * c‖ ≤ 1 := by rw [norm_mul, Complex.norm_I,one_mul]; exact hc
  have h₁ := @hr X h hv g.real g.real_c _ _ (Ogp.restrict_good h hF hc) (Ogp.restrict_cop h c F)
  have h₂ := @hr X h hv g.imag g.imag_c _ _ (Ogp.restrict_good h hF hc') (Ogp.restrict_cop h _ F)
  have hw : (c * ∑ n ∈ S, G n * F (step false h n)).re =
      @realSum g.real false ε H k X h (Ogp.restrictWeight h c F) +
      @realSum g.imag false ε H k X h (Ogp.restrictWeight h (Complex.I*c) F) := by
    unfold realSum
    rw [mul_sum,Complex.re_sum,← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn' := (mem_filter.mp hn).2.1
    rw [Ogp.restrict_eq hF false c hn',Ogp.restrict_eq hF false _ hn']
    change _ = (G n).re * (c * F (step false h n)).re +
      (G n).im * (Complex.I * c * F (step false h n)).re
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  rw [← eq,hw]
  apply (add_le_add ((le_abs_self _).trans h₁) ((le_abs_self _).trans h₂)).trans
  have hp : 0 < Real.log (H:ℝ) := by linarith
  rw [← two_mul, Real.rpow_add hp,Real.rpow_one,← div_div,← mul_div_assoc,
    div_le_iff₀ hp, mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end DeltaShift
