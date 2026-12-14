import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeArithmetic
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SplineOuter
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RoughProjection

noncomputable section

namespace AquilaSpline
namespace NodeCert

open Fit KernelCert

def nodeField (s v : ℤ) (mode : ℕ) (u : RealL2) :=
  if mode=1 then diffL (position v) u else if mode=2 then diffL (position v) (diffL (position s) u) else u

theorem nodeField_slope (s v : ℤ) (m : ℕ) {f g : RealL2} (hs : orbitSlope f g) :
    orbitSlope (nodeField s v m f) (nodeField s v m g) := by
  by_cases h1 : m=1
  · simp only [nodeField,ite_eq_left h1]
    exact orbitSlope_diff hs _
  by_cases h2 : m=2
  · simp only [nodeField,ite_eq_right h1,ite_eq_left h2]
    exact orbitSlope_diff (orbitSlope_diff hs _) _
  simpa only [nodeField,ite_eq_right h1,ite_eq_right h2] using hs

theorem smoothTick_spectral {l s v : ℤ} (hl : 0 < l) (m : ℕ) (raw curv proj : ℕ)
    (hmiss : 1-retained ≤ 26834/1000000) (hraw : ‖nodeField s v m Bvec‖ ≤ tickValue raw)
    (hcurv : ‖nodeField s v m B2vec‖ ≤ tickValue curv)
    (hproj : ‖projected (position l) (nodeField s v m Bvec)‖ ≤ tickValue proj) :
    ‖spectralMap (position l) (nodeField s v m Bvec)‖ ≤ tickValue (smoothTick l raw curv proj) := by
  have ht := smooth_projection (position_pos hl) (nodeField_slope s v m Bvec_slope) (nodeField_slope s v m B1vec_slope)
  have H := smoothTick_bound l hl.le raw curv proj
  apply ht.trans (le_trans _ H)
  apply add_le_add (add_le_add hproj (mul_le_mul hmiss hraw (norm_nonneg _) (by norm_num)))
  norm_num only [Nat.reducePow,show (8*16^2:ℝ)=2048 by norm_num]
  exact mul_le_mul_of_nonneg_left hcurv (by positivity)

theorem curvatureTick_spectral {l : ℤ} (hl : 0 < l) (p : ℕ)
    (hmiss : 1-retained ≤ 26834/1000000) (hp : ‖projected (position l) B2vec‖ ≤ tickValue p) :
    ‖spectralMap (position l) B2vec‖ ≤ tickValue (curvatureTick l p) := by
  apply (curvature_projection (position_pos hl)).trans
  apply le_trans _ (curvatureTick_bound hl.le p)
  exact add_le_add (add_le_add hp (mul_le_mul hmiss B2_tick (norm_nonneg _) (by norm_num))) le_rfl

theorem sizeTick_bound {l h s v : ℤ} (hl : 0 < l) (hh : 0 ≤ h) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (m raw curv proj cap : ℕ) (hmiss : 1-retained ≤ 26834/1000000)
    (hraw : ‖nodeField s v m Bvec‖ ≤ tickValue raw) (hcurv : ‖nodeField s v m B2vec‖ ≤ tickValue curv)
    (hproj : ‖projected (position l) (nodeField s v m Bvec)‖ ≤ tickValue proj)
    (hcap : m=2 → ‖spectralMap (position l) B2vec‖ ≤ tickValue cap) :
    nodeSize (position l) (position h) (nodeField s v m Bvec) ≤ tickValue (sizeTick l h s v m raw curv proj cap) := by
  let U := nodeField s v m Bvec
  let T := smoothTick l raw curv proj
  have hv' := position_nonneg hv
  have hs' := position_nonneg hs
  have hδ := delta_tick_bound hh
  have ht : ‖spectralMap (position l) U‖ ≤ tickValue T := smoothTick_spectral hl m raw curv proj hmiss hraw hcurv hproj
  by_cases hzero : (m=1 ∨ m=2) ∧ v=0
  · obtain ⟨hm,rfl⟩ := hzero
    rcases hm with rfl|rfl <;> simp [nodeField,position,diffL,translateL_zero,nodeSize_zero,sizeTick,tickValue_zero]
  rw [sizeTick,ite_eq_right hzero]
  by_cases hm : m=2
  · have heq : U = diffL (position v) (diffL (position s) Bvec) := by simp [U,nodeField,hm]
    have h₁ := orbit_double_difference Bvec_slope B1vec_slope (position v) (position s)
    have h₂ := orbit_double_difference (orbitSlope_spectral Bvec_slope (position l))
      (orbitSlope_spectral B1vec_slope (position l)) (position v) (position s)
    simp only [abs_of_nonneg hv',abs_of_nonneg hs'] at h₁ h₂
    have hT : ‖spectralMap (position l) U‖ ≤ tickValue (doubleCap s v cap) := by
      rw [heq,spectral_diff,spectral_diff]
      apply h₂.trans (le_trans (mul_le_mul_of_nonneg_left (hcap hm) (mul_nonneg hv' hs')) _)
      rw [mul_comm (position v) (position s)]
      exact doubleCap_bound hs hv _
    have hE : ‖U‖ ≤ tickValue (doubleCap s v curvatureBoundTick) := by
      rw [heq]
      apply h₁.trans (le_trans (mul_le_mul_of_nonneg_left B2_tick (mul_nonneg hv' hs')) _)
      rw [mul_comm (position v) (position s)]
      exact doubleCap_bound hs hv _
    simp only [ite_eq_left hm]
    exact gauge_tick_bound (norm_nonneg _) (norm_nonneg _) (nodeError_nonneg (position_nonneg hh))
      (by rw [tickValue_min]; exact le_min ht hT) (by rw [tickValue_min]; exact le_min hraw hE) hδ
  · simp only [ite_eq_right hm]
    exact gauge_tick_bound (norm_nonneg _) (norm_nonneg _) (nodeError_nonneg (position_nonneg hh)) ht hraw hδ

theorem shortTickCalc_bound {l h : ℤ} (hl : 0 < l) (hh : 0 ≤ h) (p : ℕ)
    (hmiss : 1-retained ≤ 26834/1000000) (hp : ‖projected (position l) B2vec‖ ≤ tickValue p) :
    nodeSize (position l) (position h) B2vec ≤ rowValue (shortTickCalc l h p) :=
  (gauge_tick_bound (norm_nonneg _) (norm_nonneg _) (nodeError_nonneg (position_nonneg hh))
    (curvatureTick_spectral hl p hmiss hp) B2_tick (delta_tick_bound hh)).trans (displayTick_bound _)

end NodeCert
end AquilaSpline
