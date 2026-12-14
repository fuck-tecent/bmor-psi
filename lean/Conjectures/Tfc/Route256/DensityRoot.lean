import Conjectures.Tfc.Route256.ExistenceBounds
namespace GroundTilt
open TfcRoute251 MeasureTheory TfcTf000
noncomputable def rootProfile (f : X3 → ℝ) (x : X3) := (f x)^(2/3:ℝ)
theorem density_root {f : X3 → ℝ} (hf : ∀ x, 0 ≤ f x) : density (rootProfile f) = f := by
  funext x
  simp only [density,rootProfile,abs_of_nonneg (Real.rpow_nonneg (hf x) _),← Real.rpow_mul (hf x)]
  norm_num
theorem root_moment {f : X3 → ℝ} (hf : ∀ x, 0 ≤ f x) (r : ℝ) :
    localLq r (rootProfile f) = localLq ((2/3)*r) f := by
  unfold localLq
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by simp only [absPow,rootProfile,abs_of_nonneg (hf x),abs_of_nonneg (Real.rpow_nonneg (hf x) _),←Real.rpow_mul (hf x)])
theorem root_cost {f : X3 → ℝ} (hf : ∀ x, 0 ≤ f x) :
    TfcRoute251.CFun (rootProfile f) = (localLq (4/3) f)/2 + (localLq (8/3) f)/4 := by
  have h1 := root_moment hf 2
  have h2 := root_moment hf 4
  norm_num at h1 h2
  unfold TfcRoute251.CFun
  change (∫ x : X3, |rootProfile f x|^2)/2 + localLq 4 (rootProfile f)/4 = _
  rw [h2,←h1]
  simp [localLq,absPow,lebesgue]
theorem density_moment (u : X3 → ℝ) (r : ℝ) : localLq r (density u) = localLq ((3/2)*r) u := by
  unfold localLq
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by simp only [absPow,density,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),←Real.rpow_mul (abs_nonneg _)])
end GroundTilt
