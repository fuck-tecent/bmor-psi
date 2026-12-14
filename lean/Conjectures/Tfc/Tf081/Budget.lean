import Conjectures.Tfc.Tf081.BudgetSharp
import Conjectures.Tfc.Tf081.BudgetTan
import Conjectures.Tfc.Tf081.Trial
/- SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Tfc.Tf082SmoothTests.Estimates to the variable
kernel exponent k e², uniformly for 1/2 ≤ k ≤ 2. -/
open MeasureTheory Filter Set Topology Real TF082 TF082.Seq
open TF082Q (profile)
open TfcTf000.AlphaZero
open TF086transfer (μ)
noncomputable section
namespace TF081
variable {a b t r : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
set_option maxHeartbeats 800000 in
lemma log_upper (ha : 0 < a) (hd : data a b k e s u y) (j : ℕ)
    {c d L U : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hca : c ≤ a)
    (hd0 : 0 < d) (hd1 : d ≤ c/(3*(1+b)))
    (hsm : 12*e j ≤ c) (hl : L ≤ scaled k e s u y j) (hu : ((kernelMassFactor 3 (k j*e j^2) - 1)/(k j*e j^2)) ≤ U) :
    let f := profile e u y j
    d * log (excess (e j) (s j) f) ≤
      (U + 1/σ + 2 - L)*(k j*e j^2) + (12*e j/c) * log (spread (e j) (s j) c f) := by
  let f := profile e u y j
  obtain ⟨hk0,hk1,he,h1,hs,hb,_⟩ := hd j
  have hf := (profile_regular ha hd j).1
  have hp := profile_caps ha hd j
  obtain ⟨hα,hα'⟩ := order_small hk0 hk1 he h1
  have hkpos : 0 < k j := by linarith
  have hK := massfactor_pos hα hα'
  have hσ := sigma_pos
  obtain ⟨hpos,heq⟩ := profile_log ha hd j
  obtain ⟨hw1,hw2⟩ := weight_floor hk0 hk1 he h1 hc hc1 (hca.trans hs) hb
  have hfloor := den_log_floor hf hp hd0 (hd1.trans hw1) (hd1.trans hw2)
  have htan := far_tangent hf hp he hc hc1 (hca.trans hs) hk0 hk1 hsm (profile_identity ha hd j).2.1
  have hraw : 1 + (k j*e j^2) / σ * ((∫ z, hiFar (k j*e j^2) f z ∂μ) - (∫ z, hiNear (k j*e j^2) f z ∂μ) / 2) ≤
      (1 + (k j*e j^2)/σ + 2*(k j*e j^2)) * exp (12*e j/c * log (spread (e j) (s j) c f)) := by
    apply le_trans _ htan
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_self _ (div_nonneg (show 0 ≤ (∫ z, hiNear (k j*e j^2) f z ∂μ) from
        integral_nonneg (fun z => mul_nonneg (by positivity) (TF086transfer.near_nn f z))) zero_le_two)) (by positivity))
  have hlog := Real.log_le_log hpos hraw
  rw [Real.log_mul (by positivity) (exp_pos _).ne',Real.log_exp] at hlog
  have hbase := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (k j*e j^2)/σ + 2*(k j*e j^2))
  have hjet := (div_le_iff₀ hα).mp hu
  have kl := (Real.log_le_sub_one_of_pos hK).trans hjet
  have hbase' : log (1 + (k j*e j^2)/σ + 2*(k j*e j^2)) ≤ (1/σ+2)*(k j*e j^2) := by
    apply hbase.trans_eq
    ring
  dsimp only
  unfold f at hlog
  linarith only [heq,kl,hbase',hlog,hfloor,mul_le_mul_of_nonneg_right hl hα.le]

lemma excess_budget (ha : 0 < a) (hk : Tendsto k atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y) :
    ∃ C : ℝ, ∀ᶠ j in atTop, excess (e j) (s j) (profile e u y j) - 1 ≤ C * (e j)^2 := by
  let c := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a := min_le_right _ _
  have hb := ha.trans_le ((hd 0).2.2.2.2.1.trans (hd 0).2.2.2.2.2.1)
  let d := c / (3*(1+b))
  have hd0 : 0 < d := by unfold d; positivity
  let L := TF082Q.S (t/r) - 1
  let U := TF082Q.κ + 1
  let B := U + 1/σ + 2 - L
  have hlow := lower_sup ha hk he hs hd L (by dsimp [L]; linarith)
  have hup := (jet_limit he (fun j => (hd j).1) (fun j => (hd j).2.1) (fun j => (hd j).2.2.1)).eventually_lt_const
    (show TF082Q.κ < U by dsimp [U]; linarith)
  have hsm := he.eventually_lt_const (show 0 < c / 12 by positivity)
  have hsm' := he.eventually_lt_const (show 0 < c*(d/2)/24 by positivity)
  let m := fun j => excess (e j) (s j) (profile e u y j)
  have hm (j : ℕ) : 1 ≤ m j := (error_int (profile_regular ha hd j).1 (profile_caps ha hd j)).2.2
  have hlog : ∀ᶠ j in atTop, log (m j) ≤ (2/(d/2))*(|B| + 288/(c^2*(d/2)))*(e j)^2 := by
    filter_upwards [hlow,hup,hsm,hsm'] with j hl hu h1 h2
    have hf := (profile_regular ha hd j).1
    have hp := profile_caps ha hd j
    have ht : 0 ≤ absent (profile e u y j) := integral_nonneg (fun _ => abs_nonneg _)
    refine log_cap (hd j).2.2.1 hc (half_pos hd0) (hm j) ht
      (M_bound hf hp (hd j).2.2.1 hc hc1 (hca.trans (hd j).2.2.2.2.1))
      (fun δ hδ => abs_bound hf hδ) (by linarith only [h2])
      ?_
    have hx := log_upper ha hd j hc hc1 hca hd0 le_rfl (by linarith only [h1]) hl.le hu.le
    have hkB : B*k j ≤ |B| * 2 := mul_le_mul (le_abs_self _) (hd j).2.1
      (by linarith [(hd j).1]) (abs_nonneg _)
    change d * log (m j) ≤ B*(k j*e j^2) + (12*e j/c)*log (m j+c*e j*absent (profile e u y j)) at hx
    simp only [div_eq_mul_inv] at hx ⊢
    linarith only [hx,mul_le_mul_of_nonneg_right hkB (sq_nonneg (e j))]
  exact ⟨_,m_sub_one_eventually he (.of_forall hm) hlog⟩

lemma excess_limit (ha : 0 < a) (hk : Tendsto k atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y) :
    Tendsto (fun j => excess (e j) (s j) (profile e u y j)) atTop (𝓝 1) := by
  obtain ⟨C,hC⟩ := excess_budget ha hk he hs hd
  have ht : Tendsto (fun j => 1 + C*(e j)^2) atTop (𝓝 1) := by
    simpa using ((he.pow 2).const_mul C).const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact .of_forall fun j => (error_int (profile_regular ha hd j).1 (profile_caps ha hd j)).2.2
  · filter_upwards [hC] with j hj
    linarith only [hj]

lemma profile_M_budget (ha : 0 < a) (hk : Tendsto k atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 t)) (hd : data a b k e s u y) :
    ∃ C : ℝ, ∀ j, M (profile e u y j) ≤ C := by
  let c := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a := min_le_right _ _
  obtain ⟨C,hC⟩ := excess_budget ha hk he hs hd
  apply always_cap (C := 2*C/c^2)
  filter_upwards [hC] with j hj
  have hp := (hd j).2.2.1
  have hm := (M_bound (profile_regular ha hd j).1 (profile_caps ha hd j) hp hc hc1
    (hca.trans (hd j).2.2.2.2.1)).trans hj
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < c^2 * (e j)^2 / 2)).mp
  apply hm.trans_eq
  field_simp


end TF081
end
