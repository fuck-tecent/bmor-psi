import Conjectures.Tfc.Route256.CenteredUnique
namespace GroundTilt
open TfcRoute251 MeasureTheory Set Route256Part02Helpers
def canCenter := ∀ u : X3 → ℝ, groundFun u → ∃ v : X3 → ℝ, groundFun v ∧ decFun 0 v ∧
    ∃ a : X3, ∀ᵐ x ∂volume, u x = v (x-a)
theorem ae_shift {p : X3 → Prop} (a : X3) (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, p (x-a) := by
  simpa [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure X3) (-a)).quasiMeasurePreserving.ae hp
theorem width_implies_unique (can : canCenter)
    (h : ∀ i, sSup ((fun x : Fin 5 → ℝ => x i) '' minSet) = sInf ((fun x : Fin 5 → ℝ => x i) '' minSet))
    {u v : X3 → ℝ} (hu : groundFun u) (hv : groundFun v) : ∃ a : X3, ∀ᵐ x ∂volume, u x = v (x-a) := by
  obtain ⟨w,hw,hd,a,ha⟩ := can u hu
  obtain ⟨z,hz,he,b,hb⟩ := can v hv
  have eq := width_implies_centered_unique h hw hd hz he
  refine ⟨a-b,?_⟩
  filter_upwards [ha,ae_shift a eq,ae_shift (a-b) hb] with x hx ex bx
  rw [hx,ex,bx]
  congr 1
  abel
theorem argmin_centered (can : canCenter) {j : X3 → ℝ} (hj : groundFun j) (hd : decFun 0 j)
    {c : Fin 5 → ℝ} (hc : c ∈ minSet) :
    ∃ u : X3 → ℝ, groundFun u ∧ decFun 0 u ∧ embedFun u (field 5 c) := by
  obtain ⟨hu,eu⟩ := argmin_ground hj hd hc.1 hc.2
  obtain ⟨w,hw,dw,a,ha⟩ := can _ hu
  obtain ⟨b,hb,_,eb⟩ := centered_to_argmin hw dw
  have ex := ground_eq_reconstruction hw b eb
  have hh : (fun x => amplitude c x ^ 2) =ᵐ[volume] (fun x => amplitude b (x-a)^2) := by
    filter_upwards [ha,ae_shift a ex] with x h1 h2 using h1.trans h2
  have hz := translate_center hc.1.1 hb.1 hh
  subst a
  simp only [sub_zero] at ha
  obtain ⟨f,hf,hf'⟩ := dw
  exact ⟨_,hu,⟨f,hf,by filter_upwards [ha,hf'] with x h1 h2 using h1.trans h2⟩,eu⟩
end GroundTilt
