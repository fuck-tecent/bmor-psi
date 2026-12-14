import Conjectures.Tfc.Tf081.UpperGround
import Conjectures.Tfc.Tf081.BudgetDen
/- SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Tfc.Tf082SmoothTests.Estimates to the variable
kernel exponent k e², uniformly for 1/2 ≤ k ≤ 2. -/
open MeasureTheory Filter Set Topology Real TF082 TF082.Seq
open TF082Q (profile)
open TfcTf000.AlphaZero
open TF086transfer (μ)
noncomputable section
namespace TF081
lemma profile_caps {a b : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b k e s u y) (j : ℕ) :
    caps (e j) (s j) (profile e u y j) := by
  obtain ⟨_,_,he,h1,hs,_⟩ := hd j
  obtain ⟨_,_,hn,hp⟩ := profile_regular ha hd j
  exact caps_of_powers he (by linarith) (ha.trans_le hs) hn hp


lemma jet_limit {k e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hk : ∀ n, 1/2 ≤ k n) (hk' : ∀ n, k n ≤ 2) (hp : ∀ n, 0 < e n) :
    Tendsto (fun n => (kernelMassFactor 3 (k n*e n^2) - 1)/(k n*e n^2)) atTop (𝓝 TF082Q.κ) := by
  have hα : Tendsto (fun n => k n*e n ^ 2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨order_limit he hk hk',.of_forall fun n =>
      mul_pos (by linarith [hk n]) (pow_pos (hp n) 2)⟩
  rw [← TF082Q.first_eq]
  exact (kernelMassFactor_first_order (by decide : 1 ≤ 3)).comp hα

lemma massfactor_pos {α : ℝ} (hα : 0 < α) (hα' : α<1) : 0 < kernelMassFactor 3 α := by
  rw [kernelMassFactor_eq_rieszConstant (by decide) hα]
  have hs := sphereCoefficient_pos (by decide : 1 ≤ 3)
  have hr := TfcTf000.rieszConstant_pos (N := 3) hα (by norm_num; linarith)
  positivity

variable {a b t r : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
lemma profile_log (ha : 0 < a) (hd : data a b k e s u y) (j : ℕ) :
    let f := profile e u y j
    0 < 1 + (k j*e j^2)/σ * ((∫ z, hiFar (k j*e j^2) f z ∂μ) - (∫ z, hiNear (k j*e j^2) f z ∂μ)/2) ∧
    scaled k e s u y j * (k j*e j^2) + log (den (k j) (e j) (s j) f) =
      log (kernelMassFactor 3 ((k j*e j^2))) +
        log (1 + (k j*e j^2)/σ * ((∫ z, hiFar (k j*e j^2) f z ∂μ) - (∫ z, hiNear (k j*e j^2) f z ∂μ)/2)) := by
  let f := profile e u y j
  obtain ⟨hk0,hk1,he,h1,hs,_⟩ := hd j
  have hf : valid f := (profile_regular ha hd j).1
  have hp : caps (e j) (s j) f := profile_caps ha hd j
  have hA := zero_lt_one.trans_le (bump_int hf hp.1).2.2
  have hB := zero_lt_one.trans_le (bump_int hf hp.2).2.2
  have hD : 0 < den (k j) (e j) (s j) f := by unfold den; positivity
  obtain ⟨hα,hα'⟩ := order_small hk0 hk1 he h1
  have hK := massfactor_pos hα hα'
  have hi : quotient (k j) (e j) (s j) f =
      kernelMassFactor 3 ((k j*e j^2)) *
        (1 + (k j*e j^2)/σ * ((∫ z, hiFar (k j*e j^2) f z ∂μ) - (∫ z, hiNear (k j*e j^2) f z ∂μ)/2)) / den (k j) (e j) (s j) f := by
    rw [quotient_den (k j) he (by linarith) (ha.trans_le hs), (profile_identity ha hd j).2.2]
  have hq : 0 < quotient (k j) (e j) (s j) f := profile_positive ha hd j
  rw [hi] at hq
  have hpos := (div_pos_iff_of_pos_right hD).mp hq
  have hp' := pos_of_mul_pos_right hpos hK.le
  refine ⟨hp',?_⟩
  change log (quotient (k j) (e j) (s j) f) / (k j*e j^2) * (k j*e j^2) + _ = _
  rw [div_mul_cancel₀ _ hα.ne',hi,Real.log_div hpos.ne' hD.ne',
    Real.log_mul hK.ne' hp'.ne',sub_add_cancel]

lemma sharp_upper (ha : 0 < a) (hd : data a b k e s u y) (j : ℕ) :
    let f := profile e u y j
    scaled k e s u y j + log (den (k j) (e j) (s j) f) / (k j*e j^2) ≤
      ((kernelMassFactor 3 (k j*e j^2) - 1)/(k j*e j^2)) + ((∫ z, hiFar (k j*e j^2) f z ∂μ) - (∫ z, hiNear (k j*e j^2) f z ∂μ)/2) / σ := by
  let f := profile e u y j
  obtain ⟨hk0,hk1,he,h1,_⟩ := hd j
  obtain ⟨hα,hα'⟩ := order_small hk0 hk1 he h1
  have hK := massfactor_pos hα hα'
  obtain ⟨hp,hl⟩ := profile_log ha hd j
  have h0 := log_le_sub_one_of_pos hp
  have h1 := log_le_sub_one_of_pos hK
  have h2 := add_le_add h1 h0
  rw [← hl] at h2
  have h3 := div_le_div_of_nonneg_right h2 hα.le
  apply (le_trans (le_of_eq _) h3).trans_eq
  · have := sigma_pos
    field_simp
    ring
  · field_simp

end TF081
end
