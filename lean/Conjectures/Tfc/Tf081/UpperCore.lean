import Conjectures.Tfc.Tf081.UpperDen
import Conjectures.Tfc.Tf081.UpperFar

/- Adapted from Tf082SmoothTests.GroundProfile and Estimates.
   The interaction order is k*e^2, while the perturbed exponents still use e. -/
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF081
open TF082 TF082.Seq TfcTf000.AlphaZero
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open TF082Q (profile)

private lemma combine_raw {K N R W T E G δ r : ℝ} (hδ : 0 < δ)
    (hr : r = K + (R-N/2)/σ + 4*δ)
    (hT : T < K+δ) (hN : N-2*σ*δ < E) (hR : G < R+σ*δ)
    (hw : W ≤ T+(G-E/2)/σ) : W < r := by
  have hσ := sigma_pos
  have hh : (G-E/2)/σ < (R-N/2)/σ + 2*δ := by
    rw [div_lt_iff₀ hσ,add_mul,div_mul_cancel₀ _ hσ.ne']
    linarith only [hN,hR]
  linarith only [hδ,hr,hT,hw,hh]

lemma upperCore {f : X → ℝ} (hf : valid f) {W T E G B : ℕ → ℝ} {m : ℝ}
    (ht : Tendsto T atTop (𝓝 TF082Q.κ))
    (hn : ∀ x : ℝ, x < (H f).toReal → ∀ᶠ n in atTop, x < E n)
    (hr : ∀ x : ℝ, (∫ z, fr 1 f z) < x → ∀ᶠ n in atTop, G n < x)
    (hden : ∀ x : ℝ, x < m*M f/2 → ∀ᶠ n in atTop, x < B n)
    (hw : ∀ n, W n+B n ≤ T n + (G n - E n/2)/σ) :
    (∀ z : ℝ, TF082Q.F m f < z → ∀ᶠ n in atTop, W n < z) ∧
    (∀ z : ℝ, TF082Q.J f < z → ∀ᶠ n in atTop, W n+B n < z) := by
  have hv := value_eq hf 0
  simp only [TF082Q.F,zero_mul,zero_div,sub_zero] at hv
  have hraw (z : ℝ) (hz : TF082Q.J f < z) : ∀ᶠ n in atTop, W n+B n < z := by
    let δ := (z-TF082Q.J f)/4
    have hδ : 0 < δ := div_pos (sub_pos.mpr hz) (by norm_num)
    have hσ := sigma_pos
    have h1 := ht.eventually_lt_const (lt_add_of_pos_right _ hδ)
    have h2 := hn _ (sub_lt_self _ (show 0 < 2*σ*δ by positivity))
    have h3 := hr _ (lt_add_of_pos_right _ (show 0 < σ*δ by positivity))
    filter_upwards [h1,h2,h3] with n h₁ h₂ h₃
    exact combine_raw hδ (by unfold δ; linarith only [hv]) h₁ h₂ h₃ (hw n)
  refine ⟨?_,hraw⟩
  intro z hz
  change TF082Q.J f - m*M f/2 < z at hz
  obtain ⟨b,hb,hb'⟩ := exists_between (show TF082Q.J f-z < m*M f/2 by linarith)
  filter_upwards [hden b hb',hraw (z+b) (by linarith)] with n h₁ h₂
  linarith
end TF081
