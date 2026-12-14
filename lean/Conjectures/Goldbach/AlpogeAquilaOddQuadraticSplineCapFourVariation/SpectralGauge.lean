import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NormChord

noncomputable section

open Set

namespace AquilaSpline

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def energyGauge (A : E →L[ℝ] E) (d : ℝ) (f : E) :=
  Real.sqrt (‖A f‖^2+d*‖f‖^2)

theorem energyGauge_sq (A : E →L[ℝ] E) {d : ℝ} (hd : 0 ≤ d) (f : E) :
    (energyGauge A d f)^2 = ‖A f‖^2 + d*‖f‖^2 :=
  Real.sq_sqrt (by positivity)

theorem energyGauge_nonneg (A : E →L[ℝ] E) (d : ℝ) (f : E) : 0 ≤ energyGauge A d f :=
  Real.sqrt_nonneg _

theorem energyGauge_hom (A : E →L[ℝ] E) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (f : E) :
    energyGauge A d (c • f) = c*energyGauge A d f := by
  have h₁ := energyGauge_sq A hd (c • f)
  have h₂ := energyGauge_sq A hd f
  simp only [map_smul,norm_smul,Real.norm_of_nonneg hc] at h₁
  exact (sq_eq_sq₀ (energyGauge_nonneg _ _ _) (mul_nonneg hc (energyGauge_nonneg _ _ _))).mp
    (by rw [h₁,mul_pow c (energyGauge A d f),h₂]; ring)

theorem energyGauge_triangle (A : E →L[ℝ] E) {d : ℝ} (hd : 0 ≤ d) (f g : E) :
    energyGauge A d (f+g) ≤ energyGauge A d f + energyGauge A d g := by
  let u := energyGauge A d f
  let v := energyGauge A d g
  have hu : 0 ≤ u := energyGauge_nonneg A d f
  have hv : 0 ≤ v := energyGauge_nonneg A d g
  have hFu : u^2 = ‖A f‖^2 + d*‖f‖^2 := energyGauge_sq A hd f
  have hGv : v^2 = ‖A g‖^2 + d*‖g‖^2 := energyGauge_sq A hd g
  have hcross : ‖A f‖*‖A g‖+d*‖f‖*‖g‖ ≤ u*v := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg hu hv)).mp
    rw [mul_pow,hFu,hGv]
    nlinarith only [mul_nonneg hd (sq_nonneg (‖A f‖*‖g‖-‖A g‖*‖f‖))]
  change energyGauge A d (f+g) ≤ u+v
  apply (sq_le_sq₀ (energyGauge_nonneg _ _ _) (add_nonneg hu hv)).mp
  rw [energyGauge_sq A hd,map_add,add_sq,hFu,hGv]
  have hf := (sq_le_sq₀ (norm_nonneg (A f+A g)) (by positivity)).mpr (norm_add_le (A f) (A g))
  have hg := (sq_le_sq₀ (norm_nonneg (f+g)) (by positivity)).mpr (norm_add_le f g)
  nlinarith only [hcross,hf,mul_le_mul_of_nonneg_left hg hd]

theorem energyGauge_le (A : E →L[ℝ] E) {C d : ℝ} (hd : 0 ≤ d)
    (hA : ∀ f, ‖A f‖ ≤ C*‖f‖) (f : E) : energyGauge A d f ≤ Real.sqrt (C^2+d)*‖f‖ := by
  apply (sq_le_sq₀ (energyGauge_nonneg _ _ _) (by positivity)).mp
  rw [energyGauge_sq A hd,mul_pow,Real.sq_sqrt (by positivity)]
  have h := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hA f))).mpr (hA f)
  nlinarith only [h]

theorem energyGauge_chord [CompleteSpace E] (A : E →L[ℝ] E) {C d K a b x : ℝ} (hd : 0 ≤ d)
    (hA : ∀ f, ‖A f‖ ≤ C*‖f‖) {f p : ℝ → E} (hq : quadError f p K)
    (hab : a < b) (hx : x ∈ Icc a b) :
    energyGauge A d (f x) ≤ (b-x)/(b-a)*energyGauge A d (f a)+
      (x-a)/(b-a)*energyGauge A d (f b)+Real.sqrt (C^2+d)*(K*(x-a)*(b-x)/2) := by
  let U := chord a b x (f a) (f b)
  have hu := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
  have hv := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  calc
    _ = energyGauge A d (U+(f x-U)) := by rw [add_sub_cancel]
    _ ≤ energyGauge A d U + energyGauge A d (f x-U) := energyGauge_triangle A hd _ _
    _ ≤ _ := by
      apply add_le_add
      · change energyGauge A d (((b-x)/(b-a)) • f a + ((x-a)/(b-a)) • f b) ≤ _
        calc
          _ ≤ _ := energyGauge_triangle A hd _ _
          _ = _ := by rw [energyGauge_hom A hd hu,energyGauge_hom A hd hv]
      · exact (energyGauge_le A hd hA _).trans
          (mul_le_mul_of_nonneg_left (chord_error hq hab hx) (Real.sqrt_nonneg _))

end AquilaSpline
