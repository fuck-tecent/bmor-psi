import Conjectures.Tfc.Tf081.Budget
import Conjectures.Tfc.Tf081.BudgetPrice
import Conjectures.Tfc.Tf081.BudgetSharp
import Conjectures.Tfc.Tf081.Trial

/- Adapted from Tf082SmoothTests.GroundProfile and Estimates.
   The interaction order is k*e^2, while the perturbed exponents still use e. -/
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF081
open TF082 TfcTf000.AlphaZero
open TF082.Seq (sigma_pos always_cap hiFar hiNear price_base abs_bound hiFar_upper)
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open TF082Q (profile)

variable {a b t r : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}

lemma fringe_budget (ha : 0 < a) (hk : Tendsto k atTop (𝓝 r)) (hs : Tendsto s atTop (𝓝 t)) (he : Tendsto e atTop (𝓝 0)) (hd : data a b k e s u y) :
    ∃ D : ℝ, ∀ j, (∫ z, hiFar (k j*e j^2) (profile e u y j) z ∂μ) ≤ D := by
  let c := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a := min_le_right _ _
  have hσ := sigma_pos
  obtain ⟨C,hC⟩ := profile_M_budget ha hk he hs hd
  have hsm := he.eventually_lt_const (show 0 < c/8 by positivity)
  have hlim := (excess_limit ha hk he hs hd).eventually_lt_const (by norm_num : (1:ℝ) < 2)
  apply always_cap (C := 1 + 2*(σ*(2*(1+C)+1) + (σ*(12*exp 2) + σ*(96/c^2))))
  filter_upwards [hsm,hlim] with j hj hj'
  have hf := (profile_regular ha hd j).1
  have hp := profile_caps ha hd j
  obtain ⟨hk0,hk1,h0,h1,hs',_⟩ := hd j
  have he' : (e j)^2 ≤ 1 := by nlinarith only [h0,h1]
  obtain ⟨hi,hk⟩ := price_int hf hp h0 hc hc1 (hca.trans hs') hk0 hk1 (by linarith only [hj])
  obtain ⟨ha₀,ha₁⟩ := order_small hk0 hk1 h0 h1
  have ht := hiFar_upper ha₀.le ha₁.le hf hi (profile_identity ha hd j).2.1
  apply ht.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply hk.trans
  rw [price_base hf]
  apply add_le_add
  · have ha' := abs_bound hf zero_lt_one
    rw [div_one,one_mul] at ha'
    have hh := ha'.trans (add_le_add (le_refl 1) (hC j))
    gcongr
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) he') hσ.le
    · apply mul_le_of_le_one_right (by positivity)
      linarith only [hj']

lemma profile_den_ge (ha : 0 < a) (hd : data a b k e s u y) (j : ℕ) :
    1 ≤ den (k j) (e j) (s j) (profile e u y j) := by
  let c := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a := min_le_right _ _
  obtain ⟨hk0,hk1,he,h1,hs,hb,_⟩ := hd j
  have hbp := ha.trans_le (hs.trans hb)
  obtain ⟨hL,hR⟩ := weight_floor hk0 hk1 he h1 hc hc1 (hca.trans hs) hb
  exact den_ge (profile_regular ha hd j).1 (profile_caps ha hd j)
    (le_trans (by positivity) hL) (le_trans (by positivity) hR)

lemma edge_budget (ha : 0 < a) (hk : Tendsto k atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 t)) (hd : data a b k e s u y) :
    ∃ D : ℝ, ∀ j, (∫ z, hiNear (k j*e j^2) (profile e u y j) z ∂μ) ≤ D := by
  let L := TF082Q.S (t/r) - 1
  let U := TF082Q.κ + 1
  have hlow := lower_sup ha hk he hs hd L (by dsimp [L]; linarith)
  have hup := (jet_limit he (fun j => (hd j).1) (fun j => (hd j).2.1) (fun j => (hd j).2.2.1)).eventually_lt_const
    (show TF082Q.κ < U by dsimp [U]; linarith)
  obtain ⟨D,hD⟩ := fringe_budget ha hk hs he hd
  apply always_cap (C := 2*(D - (L-U)*σ))
  filter_upwards [hlow,hup] with j hj hj'
  have hp := sharp_upper ha hd j
  have h0 := div_nonneg (Real.log_nonneg (profile_den_ge ha hd j)) (mul_nonneg (show 0 ≤ k j by linarith [(hd j).1]) (sq_nonneg (e j)))
  have hq : L-U ≤ ((∫ z, hiFar (k j*e j^2) (profile e u y j) z ∂μ) - (∫ z, hiNear (k j*e j^2) (profile e u y j) z ∂μ)/2)/σ := by
    linarith only [hj,hj',hp,h0]
  linarith only [(le_div_iff₀ sigma_pos).mp hq,hD j]
end TF081
