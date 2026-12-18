import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ProjectDefs
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Band
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.CosBound

open MeasureTheory Set Real

noncomputable section
namespace Shift18

private theorem model_coeff (G : ℂ → ℂ) (K : ℕ) (c y L B : ℝ) (hL : 100 ≤ L)
    (hB : 0 < B) (hB' : B = Real.log K-b y) :
    trCoeff (model G K c y) L (fun _ => 0) =
      e (-4*P G c y)*((B:ℂ)*(2*wave (fun _ => 1) 0 (L-4*B))) := by
  unfold trCoeff
  rw [← CosGrid.flat (P G c y) B L hB]
  apply setIntegral_congr_fun measurableSet_Icc
  intro σ hσ
  change e (4*σ) * T L 0 (cosPart (P G c y) (Real.log K-b y) σ) = _
  rw [← hB',CosGrid.trace_eq _ _ _ _ hσ hB (by linarith only [hL]) (by norm_num)]

theorem model_lower (G : ℂ → ℂ) (u : ℝ) (hw : wave (fun _ => 1) 0 (-2*u) ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ K : ℕ, ∀ c y L : ℝ, 100 ≤ L →
      Real.log K/3 ≤ Real.log K-b y → 100 ≤ Real.log K →
      |L-4*(Real.log K-b y)+2*u| ≤ d →
      d*Real.log K ≤ ‖trCoeff (model G K c y) L (fun _ => 0)‖ := by
  let F₀ := wave (fun _ => 1) 0
  have hf : Continuous F₀ := wave_cont _ _ continuous_const
  have hp : 0 < ‖F₀ (-2*u)‖ := norm_pos_iff.mpr hw
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hf.norm.continuousAt (x := -2*u))
    _ (half_pos hp)
  let d := min (δ/2) (‖F₀ (-2*u)‖/3)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro K c y L hL hb hK hω
  let B := Real.log K-b y
  have hb' : 0 < B := by unfold B; linarith only [hK,hb]
  rw [model_coeff G K c y L B hL hb' rfl,norm_mul,e_norm,one_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hb',norm_mul]
  have hh := h (x := L-4*B) (by
    rw [Real.dist_eq]
    have he : L-4*B - (-2*u) = L-4*(Real.log K-b y)+2*u := by dsimp [B]; ring
    rw [he]
    exact lt_of_le_of_lt (hω.trans (min_le_left _ _)) (by linarith only [hδ]))
  rw [Real.dist_eq,abs_lt] at hh
  have hle : 3*d ≤ 2*‖F₀ (L-4*B)‖ := by
    linarith only [hh.1,show d ≤ ‖F₀ (-2*u)‖/3 from min_le_right _ _]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hb'.le)
  have hb'' : Real.log K/3 ≤ B := hb
  nlinarith only [mul_le_mul_of_nonneg_left hb'' hd.le]

end Shift18
